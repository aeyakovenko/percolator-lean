import Percolator.Verify.TypedToken2022Guard
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedTradeAndLiqSpecs
import Percolator.Layout
import LeanSVM.Verify
import LeanSVM.Verify.Token2022Specs
import LeanSVM.Verify.Token2022Cpi
import Percolator.Core.VaultOps

namespace Percolator.Verify.TypedToken2022Vault

open LeanSVM.Math (mulDiv64Ceil)
open LeanSVM.Verify.MathAuto (checkedAdd64_lift)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open TypedArrayAuto WireAuto.CpiBufAuto Percolator.Core.VaultOps
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.TypedToken2022Guard

/-- The sum is in `Nat`, so conservation cannot hold by wrapping a bucket total. -/
def Conserves (d : Dex) : Prop := d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat = d.vaultBalance.toNat

abbrev Slots (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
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

/-- Scope of LeanSVM's balance readback for SPL Token v1 transfers. -/
structure StandardTransfer (b : Slots c metas signers ix pid) (src dst mint : Fin 7) : Prop where
  source : (b.acct src).isInitSplTokenV1
  destination : (b.acct dst).isInitSplTokenV1
  noDelegate : (b.acct src).splDelegateOpt = 0
  nonNative : (b.acct src).splIsNative = 0
  mintSize : 82 ≤ (b.acct mint).data.size

/-- Common authority and account bindings recovered from a successful handler. -/
structure Authorization (b : Slots c metas signers ix pid) (slots : TransferSlots) : Prop where
  signer : b.key 2 ∈ signers
  tokenProgram : b.key 6 = splTokenProgId ∨ b.key 6 = splToken2022ProgId
  quoteMint : b.key slots.mint = (Dex.read b.sPre (b.dataPtr 0)).quoteMint
  vault : b.key slots.vault = (Dex.read b.sPre (b.dataPtr 0)).vaultPda
  mintOwner : (b.acct slots.mint).owner = b.key 6
  vaultOwner : (b.acct slots.vault).owner = b.key 6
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

structure StateSlot (b : Slots c metas signers ix pid) (i : Fin 7) (sz : UInt64) : Prop where
  present : c.accts (b.key i) = some (b.acct i)
  fits : sz.toNat ≤ (b.acct i).data.size
  span : SpanValid (b.dataPtr i.val) sz
  writable : metaIsWritable metas (b.key i) = true

private theorem StateSlot.toAuto {α_b : Slots c metas signers ix pid} {i : Fin 7} {sz : UInt64}
    (slot : StateSlot α_b i sz) : SlotFrameAuto.StateSlot α_b i sz :=
  ⟨slot.present, slot.fits, slot.span, slot.writable⟩

theorem StateSlot.readPre {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} {i : Fin 7} (slot : StateSlot b i codec.size) (nd : b.nonDup i = true) :
    codec.readBytes (b.acct i).data = codec.read b.sPre (b.dataPtr i.val) :=
  slot.toAuto.readPre codec nd

theorem StateSlot.keep {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} {i j : Fin 7} (slot : StateSlot b i codec.size) (nd : b.nonDup i = true)
    {s t : SvmState} (hf : MemStackOr s t (TxCommitFrame.dirtyData b [j])) (hne : i ≠ j := by decide) :
    codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) :=
  slot.toAuto.keep codec nd hf hne

theorem readCpi {α : Type} (read : SvmState → Ptr → α) (b : Slots c metas signers ix pid) (p : Ptr)
    (same : ∀ (s : SvmState) h p, read {s with cpiHandler := h} p = read s p := by
      intros
      rfl) : read (b.sPreCpi hCpi) p = read b.sPre p :=
  SlotFrameAuto.readCpi read b p same

theorem keyAt (b : Slots c metas signers ix pid) (i : Fin 7) (nd : b.nonDup i = true) :
    readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr i.val)) = b.key i :=
  SlotFrameAuto.keyAt b i nd

theorem linkKey {α : Type} (read : SvmState → Ptr → α) (fld : α → Pubkey)
    {b : Slots c metas signers ix pid} {i j : Fin 7} (nd : b.nonDup i = true)
    (eq : readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr i.val)) =
      fld (read (b.sPreCpi hCpi) (b.dataPtr j.val)))
    (same : ∀ (s : SvmState) h p, read {s with cpiHandler := h} p = read s p := by
      intros
      rfl) : fld (read b.sPre (b.dataPtr j.val)) = b.key i :=
  SlotFrameAuto.linkKey read fld nd eq same

theorem writes_join {b : Slots c metas signers ix pid} {s t u : SvmState}
    {xs ys : List (Fin 7)} (h : MemStackOr s t (TxCommitFrame.dirtyData b xs))
    (g : MemStackOr t u (TxCommitFrame.dirtyData b ys)) : MemStackOr s u (TxCommitFrame.dirtyData b (xs ++ ys)) :=
  SlotFrameAuto.writes_join h g

theorem slotPrefix {b : Slots c metas signers ix pid} {i : Fin 7} {w : UInt64}
    (fits : w.toNat ≤ 88 + ABI.maxPermittedDataIncrease.toNat := by decide) :
    FrameAuto.WithinSlot b i (b.slotPtr i.val) w :=
  FrameAuto.slot_base_span (by
    unfold FrameAuto.slotSize
    omega)

theorem callerFlags (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true) (i : Fin 7)
    {s : SvmState} (priv : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges) :
    (accCallerSigner s (b.slotPtr i.val) = true ↔ b.key i ∈ signers) ∧
    (accCallerWritable s (b.slotPtr i.val) = true ↔ metaIsWritable metas (b.key i) = true) :=
  SlotFrameAuto.callerFlags b i (nd i) priv

/-- Canonical Token-2022 runtime guard: Token-2022 CPIs never grow account `data_len` past entry
    `info.dataLen` and never assign or reassign an account's `owner` to `progId`. -/
abbrev Token2022RuntimeGuard := Token2022NoOwnerEscalation

/-- A positive data length rules out the empty-account fallback at this key. -/
theorem present_of_data_size_pos {c : Chain} {k : Pubkey} (pos : 0 < (c.acctOrEmpty k).data.size) :
    c.accts k = some (c.acctOrEmpty k) :=
  SlotFrameAuto.present_of_data_size_pos pos

theorem token_slot_present {b : Slots c metas signers ix pid} {i : Fin 7}
    (h : (b.acct i).data.size = 165) : c.accts (b.key i) = some (b.acct i) :=
  SlotFrameAuto.token_slot_present h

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

/-- SPL Token v1 specific pre/post account facts when `b.key 6 = splTokenProgId`. -/
structure SplPostGen (b : Slots c metas signers ix pid) (src dst mint : Fin 7) (amount : UInt64)
    (post : SvmState) : Prop where
  frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1] x ∨ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    post.mem x = b.sPre.mem x
  srcSize : (b.acct src).data.size = 165
  dstSize : (b.acct dst).data.size = 165
  srcOwner : (b.acct src).owner = splTokenProgId
  dstOwner : (b.acct dst).owner = splTokenProgId
  srcMintPre : (b.acct src).splMint = b.key mint
  dstMintPre : (b.acct dst).splMint = b.key mint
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

/-- Token-2022 changes balances and the ordinary delegate allowance/option, never lamports. -/
def Token2022TransferFootprint (source dest : AccountView) (x : Ptr) : Prop :=
  inSpan (source.dataPtr + 64) 8 x ∨ inSpan (dest.dataPtr + 64) 8 x ∨
  inSpan (source.dataPtr + 72) 36 x ∨ inSpan (source.dataPtr + 121) 8 x

def CollateralTransferFootprint (tokenProg : Pubkey) (source dest : AccountView) (x : Ptr) : Prop :=
  if tokenProg = splToken2022ProgId then Token2022TransferFootprint source dest x
  else SplTransferFootprintGen source dest x

structure CollateralPostGen (tokenProg : Pubkey) (b : Slots c metas signers ix pid)
    (src dst mint : Fin 7) (amount : UInt64) (post : SvmState) : Prop where
  frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1] x ∨ CollateralTransferFootprint tokenProg (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    post.mem x = b.sPre.mem x
  srcSize : (b.acct src).data.size = 165
  dstSize : (b.acct dst).data.size = 165
  srcOwner : (b.acct src).owner = tokenProg
  dstOwner : (b.acct dst).owner = tokenProg
  srcMintPre : (b.acct src).splMint = b.key mint
  dstMintPre : (b.acct dst).splMint = b.key mint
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

/-- The classic exact transfer theorem embeds without changing its public interface. -/
theorem SplPostGen.toCollateralPostGen
    {b : Slots c metas signers ix pid} {src dst mint : Fin 7} {amount : UInt64} {post : SvmState}
    (h : SplPostGen b src dst mint amount post) :
    CollateralPostGen splTokenProgId b src dst mint amount post :=
by
  have frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (b.inDirtyDataSlots [0, 1] x ∨
        CollateralTransferFootprint splTokenProgId (b.slotPtr src.val) (b.slotPtr dst.val) x) →
      post.mem x = b.sPre.mem x := by
    simpa only [CollateralTransferFootprint, ite_eq_right (by decide : splTokenProgId ≠ splToken2022ProgId)]
      using h.frame
  exact ⟨frame, h.srcSize, h.dstSize, h.srcOwner, h.dstOwner,
    h.srcMintPre, h.dstMintPre, h.srcCommit, h.dstCommit⟩

/-- Caller readback for a token account. The balance is read from the callee snapshot,
    without assuming a debit or credit equation. -/
structure Token2022AccountReadback (b : Slots c metas signers ix pid) (i mint : Fin 7)
    (mem mem' : UInt64 → UInt8) (info : CpiAccountInfo) (post : SvmState) : Prop where
  size : (b.acct i).data.size = 165
  owner : (b.acct i).owner = splToken2022ProgId
  mintPre : (b.acct i).splMint = b.key mint
  amountPre : memReadU64 mem (info.dataPtr + 64) = (b.acct i).splAmount
  committed : ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧
    a'.owner = (b.acct i).owner ∧ a'.data.size = 165 ∧ a'.splMint = b.key mint ∧
    a'.splOwner = (b.acct i).splOwner ∧ a'.splState = 1 ∧
    ((b.acct i).splDelegateOpt = 0 → a'.splDelegateOpt = 0) ∧
    a'.splAmount = memReadU64 mem' (info.dataPtr + 64) ∧
    byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct i).data 0

/-- An actual CPI syscall and its decoded Token-2022 call, together with the outer caller frame.
    Unsigned and PDA-signed calls share this interface through the decoded seed fields. -/
structure Token2022TransferRun (b : Slots c metas signers ix pid) (src dst mint : Fin 7)
    (amount : UInt64) (h : VerifyCpiHandler) (post : SvmState) where
  before : SvmState
  after : SvmState
  ixPtr : UInt64
  infosPtr : UInt64
  infosLen : UInt64
  seedsPtr : UInt64
  seedsLen : UInt64
  inv : CpiInvocation
  propMem : UInt64 → UInt8
  srcInfo : CpiAccountInfo
  mintInfo : CpiAccountInfo
  dstInfo : CpiAccountInfo
  authInfo : CpiAccountInfo
  handler : before.cpiHandler = h
  decode : inv = decodeCpiInvocation before.mem ixPtr infosPtr infosLen seedsPtr seedsLen
    before.callerProgramId before.txDataAllocated before.callerSlotPrivileges
    before.slot before.epochStartTimestamp before.epoch before.leaderScheduleEpoch
    before.unixTimestamp before.rent before.callerSlotOrigDataLens
  syscall : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen before = .ok 0 after
  infos : inv.infos = [srcInfo, mintInfo, dstInfo, authInfo]
  token2022 : isToken2022Inv before.mem inv
  opcode : before.mem inv.dataPtr = 12
  amountEncoded : memReadU64 before.mem (inv.dataPtr + 1) = amount
  call : h before.mem inv = (0, propMem)
  source : Token2022AccountReadback b src mint before.mem propMem srcInfo post
  destination : Token2022AccountReadback b dst mint before.mem propMem dstInfo post
  destinationDelegate : ∀ a', (commitTx c metas signers post).accts (b.key dst) = some a' →
    a'.splDelegateOpt = (b.acct dst).splDelegateOpt
  frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1] x ∨
      CollateralTransferFootprint splToken2022ProgId (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    post.mem x = b.sPre.mem x

/-- Exact committed accounting follows from the Token-2022 policy and callee semantics.
    The run's caller readbacks contain no assumed balance change. -/
theorem transferChecked_token2022_commit
    {hCpi : VerifyCpiHandler} (hp : CpiPolicyAgaveToken2022 pid hCpi)
    (b : Slots c metas signers ix pid) (src dst mint : Fin 7) (amount : UInt64) (post : SvmState)
    (run : Token2022TransferRun b src dst mint amount hCpi post) :
    CollateralPostGen splToken2022ProgId b src dst mint amount post := by
  have canonical := cpiPolicyAgaveToken2022_agree hp _ _ _ run.token2022 run.call
  obtain ⟨source, mintInfo, dest, auth, infos, _, _, funded, room, debit, credit, _⟩ :=
    token2022_transferChecked_effect run.token2022 run.opcode canonical
  rw [run.infos] at infos
  simp only [List.cons.injEq, and_true] at infos
  obtain ⟨rfl, rfl, rfl, rfl⟩ := infos
  rw [run.amountEncoded, run.source.amountPre] at funded debit
  rw [run.amountEncoded, run.destination.amountPre] at room credit
  obtain ⟨a, foundA, ownerA, sizeA, mintA, walletA, stateA, delegateA, balanceA, magicA⟩ :=
    run.source.committed
  obtain ⟨d, foundD, ownerD, sizeD, mintD, walletD, stateD, _, balanceD, magicD⟩ :=
    run.destination.committed
  have debitWord : a.splAmount = (b.acct src).splAmount - amount := by
    apply UInt64.toNat_inj.mp
    rw [balanceA, debit, UInt64.toNat_sub_of_le]
    exact UInt64.le_iff_toNat_le.mpr funded
  have creditWord : d.splAmount = (b.acct dst).splAmount + amount := by
    apply UInt64.toNat_inj.mp
    rw [balanceD, credit, u64_add_toNat_noWrap room]
  exact ⟨run.frame, run.source.size, run.destination.size, run.source.owner, run.destination.owner,
    run.source.mintPre, run.destination.mintPre,
    ⟨a, foundA, ownerA, sizeA, mintA, walletA, stateA, delegateA, funded, debitWord, magicA⟩,
    ⟨d, foundD, ownerD, sizeD, mintD, walletD, stateD, run.destinationDelegate d foundD,
      room, creditWord, magicD⟩⟩

/-- Post-state facts of a vault handler covering both SPL Token v1 and Token-2022 transfers. -/
structure PostGen {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (src dst mint : Fin 7) (amount : UInt64)
    (dexUpdate : Dex → Dex) (stateUpdate : α → α) (hCpi : VerifyCpiHandler) (post : SvmState) : Prop where
  tokProg : b.key 6 = splTokenProgId ∨ b.key 6 = splToken2022ProgId
  frameSlots : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1] x ∨ b.inDirtySlots [src.val, dst.val] x) →
    post.mem x = b.sPre.mem x
  dexCommit : ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧
    a.owner = (b.acct 0).owner ∧ a.data.size = (b.acct 0).data.size ∧
    Dex.readBytes a.data = dexUpdate (Dex.readBytes (b.acct 0).data)
  conservationCommit : Conserves (Dex.readBytes (b.acct 0).data) →
    ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧
      a.owner = (b.acct 0).owner ∧ a.data.size = (b.acct 0).data.size ∧ Conserves (Dex.readBytes a.data)
  stateCommit : ∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧
    a.owner = (b.acct 1).owner ∧ a.data.size = (b.acct 1).data.size ∧
    codec.readBytes a.data = stateUpdate (codec.readBytes (b.acct 1).data)
  spl : b.key 6 = splTokenProgId → SplPostGen b src dst mint amount post
  tok22Keep : b.key 6 = splToken2022ProgId →
    ∀ i : Fin 7, i = src ∨ i = dst → (b.acct i).owner ≠ splToken2022ProgId →
      (∀ a, c.accts (b.key i) = some a → ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧
        a'.owner = a.owner ∧ a'.data = a.data) ∧
      (c.accts (b.key i) = none → ∀ a', (commitTx c metas signers post).accts (b.key i) = some a' →
        a'.owner = Pubkey.zero ∧ a'.data.size = 0)
  tok22NoEsc : b.key 6 = splToken2022ProgId → Token2022RuntimeGuard pid hCpi →
    ∀ i : Fin 7, i = src ∨ i = dst → (b.acct i).owner = splToken2022ProgId →
      ∀ a', (commitTx c metas signers post).accts (b.key i) = some a' → a'.owner ≠ pid
  others : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst → c.accts k = some a →
    ∃ a', (commitTx c metas signers post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data
  othersNone : ∀ k, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst → c.accts k = none →
    ∀ a', (commitTx c metas signers post).accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0

abbrev VaultResult {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (src dst mint : Fin 7) (amount : UInt64)
    (dexUpdate : Dex → Dex) (stateUpdate : α → α) (hCpi : VerifyCpiHandler) (post : SvmState) : Prop :=
  PostGen codec b src dst mint amount dexUpdate stateUpdate hCpi post ∧
    (b.key 6 = splTokenProgId → VaultPost codec b src dst amount dexUpdate stateUpdate post)

abbrev FrameSlots (b : Slots c metas signers ix pid) (src dst : Fin 7) (s t : SvmState) : Prop :=
  ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1] x ∨ b.inDirtySlots [src.val, dst.val] x) →
    t.mem x = s.mem x

private theorem withinSlot_not_dirtySlots2 {b : Slots c metas signers ix pid} (nd : ∀ k, b.nonDup k = true)
    {src dst i : Fin 7} {p w : UInt64}
    (within : FrameAuto.WithinSlot b i p w) (hs : i ≠ src) (hd : i ≠ dst) {x : Ptr} (hx : inSpan p w x) :
    ¬ b.inDirtySlots [src.val, dst.val] x := by
  rintro ⟨j, hj, ndj, hf⟩
  have hne : i ≠ j := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with h | h
    · exact fun eq => hs (Fin.ext (eq ▸ h))
    · exact fun eq => hd (Fin.ext (eq ▸ h))
  have hi := b.slot_info (nd i)
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hMaxPad : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hInI : inSlotFull (b.slotPtr i.val) (b.acct i).data.size x :=
    ⟨Nat.le_trans within.1 hx.1, Nat.lt_of_lt_of_le hx.2 (by
      have := within.2
      unfold FrameAuto.slotSize at this
      omega)⟩
  rcases TxCommitFrame.slotDisjoint hne (nd i) ndj with hsep | hsep
  all_goals
    unfold inSlotFull inSpanNat at hInI hf
    omega

private theorem clean_of_dirtySlots2 {b : Slots c metas signers ix pid} (nd : ∀ k, b.nonDup k = true)
    {s t : SvmState} {src dst i : Fin 7} {p w : UInt64}
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s.mem x)
    (within : FrameAuto.WithinSlot b i p w) (hs : i ≠ src) (hd : i ≠ dst) :
    AccMemUnchanged s t p w := fun x hx =>
  (hFr x (Nat.le_trans (b.slot_info (nd i)).1 (Nat.le_trans within.1 hx.1))
    (withinSlot_not_dirtySlots2 nd within hs hd hx)).symm

theorem core_readback_slots (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst i : Fin 7} {post : SvmState} (frame : FrameSlots b src dst b.sPre post)
    (hSrc : i ≠ src) (hDst : i ≠ dst) (hw : metaIsWritable metas (b.key i) = true) :
    TxCommitFrame.SlotReadback b post i := by
  refine (TxCommitFrame.readback_of_header ⟨nd i, hw⟩ fun x hx => ?_).1
  refine (frame x (Nat.le_trans (b.slot_info (nd i)).1 hx.1) (not_or.mpr ⟨?_,
    withinSlot_not_dirtySlots2 nd (slotPrefix (b := b) (i := i) (w := 88) (by decide)) hSrc hDst hx⟩)).symm
  rintro ⟨j, _, hj, inside⟩
  have base : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
    dataPtr_toNat_of_lt (FrameAuto.header_end_lt hj)
  unfold inSpanNat at inside
  change (b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88 at hx
  by_cases eq : i = j
  · subst j
    omega
  · rcases TxCommitFrame.slotDisjoint eq (nd i) hj with hsep | hsep
    all_goals omega

theorem other_slots (b : Slots c metas signers ix pid)
    {src dst : Fin 7} {post : SvmState} (frame : FrameSlots b src dst b.sPre post)
    {k : Pubkey} (h0 : k ≠ b.key 0) (h1 : k ≠ b.key 1) (hs : k ≠ b.key src) (ht : k ≠ b.key dst) :
    (∀ a, c.accts k = some a → (commitTx c metas signers post).accts k = some a) ∧
    (c.accts k = none → ∀ a, (commitTx c metas signers post).accts k = some a →
      a.owner = Pubkey.zero ∧ a.data.size = 0) := by
  have frameSlots : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [0, 1, src.val, dst.val] x →
      post.mem x = b.sPre.mem x := fun x hlo hx => frame x hlo (fun hor => hx (hor.elim
    (fun h => let ⟨i, hi, hn, hm⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
      ⟨i, List.mem_append_left [src.val, dst.val] hi, hn, hm⟩)
    (fun ⟨i, hi, hn, hm⟩ => ⟨i, List.mem_append_right [0, 1] hi, hn, hm⟩)))
  let D : Pubkey → Prop := fun p => p = b.key 0 ∨ p = b.key 1 ∨ p = b.key src ∨ p = b.key dst
  have memDirty (j : Nat) (hj : j < metas.length) (hm : j ∈ [0, 1, src.val, dst.val]) :
      D (metas[j]'hj).key := by
    have keyOf {i : Fin 7} (eq : j = i.val) : (metas[j]'hj).key = b.key i := by
      cases eq
      rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    exact hm.imp keyOf (Or.imp keyOf (Or.imp keyOf keyOf))
  have notDirty : ¬ D k := by simp [D, h0, h1, hs, ht]
  have avoid := AgaveAuto.SlotsAvoid.of_dirtySlots (b := b) (dirty := D) (slots := [0, 1, src.val, dst.val])
    fun i hi => memDirty i.val (Nat.lt_of_lt_of_le i.isLt b.hLen) hi
  refine ⟨fun a ha => ?_, fun absent a ha => ?_⟩
  · apply Eq.trans _ ha
    exact commitTx_untouched_of_not_in_dirtySlots_full c metas signers ix pid post [0, 1, src.val, dst.val] b.hB
      (fun x hlo h => frameSlots x hlo fun ⟨i, hi, hn, hx⟩ =>
        h _ (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hn) hi hx)
      (fun j hj _ hk hm => notDirty (hk ▸ memDirty j hj hm)) (fun missing => by cases ha.symm.trans missing)
  · exact commitTx_preserves_universal_acct_pred
      (fun p a => c.accts p = none → ¬ D p → a.owner = Pubkey.zero ∧ a.data.size = 0)
      (fun _ _ _ h => h) (fun _ _ _ _ => ⟨rfl, rfl⟩)
      c metas signers ix pid defaultCpiHandler post _ b.hB (fun _ _ h e => nomatch h.symm.trans e)
      frameSlots (fun _ j hj hk nd _ ⟨x, hx, hw⟩ _ hc => (avoid j hj nd (hk ▸ hc) x (hk ▸ hx) hw).elim)
      k a ha absent notDirty
def VaultSigner (hCpi : VerifyCpiHandler) (pid : Pubkey)
    (priv : UInt64 → Option (Bool × Bool)) (s : SvmState) : Prop :=
  CpiPolicyAgave pid hCpi ∧ s.cpiHandler = hCpi ∧ s.callerProgramId = pubkeyToBytes pid ∧
    s.callerSlotPrivileges = priv ∧ StackRoom s 449
theorem VaultSigner.sub {s t : SvmState} (signer : VaultSigner hCpi pid priv s)
    {ptr off amount err value : UInt64}
    (run : subU64At ptr off amount err s = .ok value t) : VaultSigner hCpi pid priv t := by
  obtain ⟨-, -, -, rfl⟩ := (subU64At_ok_iff ..).mp run
  exact signer
private structure MirrorTransferPrep
    (b : Slots c metas signers ix pid) (src dst mint auth : Fin 7)
    (a signersPtr : Ptr) (amount : UInt64) (hCpi : VerifyCpiHandler)
    (s0 sA sPost : SvmState) where
  buf : Ptr
  sPrep : SvmState
  proposedMem : UInt64 → UInt8
  inv : CpiInvocation
  hInvEq : inv = decodeCpiInvocation sPrep.mem buf (buf + 104) 4 signersPtr
    (if signersPtr == 0 then 0 else 1)
    sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges
    sPrep.slot sPrep.epochStartTimestamp sPrep.epoch sPrep.leaderScheduleEpoch
    sPrep.unixTimestamp sPrep.rent sPrep.callerSlotOrigDataLens
  hBufEq : buf = a - 344
  hBufNW : buf.toNat + 344 ≤ STACK_MEM_HI.toNat
  hBuf344 : buf.toNat + 344 = a.toNat
  hPrepOut : ∀ x, ¬ inSpanNat buf 344 x → sPrep.mem x = sA.mem x
  hPrepAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x
  hPrepSp : sPrep.stackSp = buf
  hPrepHand : sPrep.cpiHandler = hCpi
  hPrepCaller : sPrep.callerProgramId = s0.callerProgramId
  hPrepPriv : sPrep.callerSlotPrivileges = s0.callerSlotPrivileges
  hSys : sysInvokeSignedC buf (buf + 104) 4 signersPtr
    (if signersPtr == 0 then 0 else 1) sPrep = .ok 0 sPost
  hPrivOk : cpiPrivilegesValid sPrep.mem inv = true
  hHandCall : hCpi sPrep.mem inv = (0, proposedMem)
  hSpPost : sPost.stackSp = sPrep.stackSp
  hHandPost : sPost.cpiHandler = sPrep.cpiHandler
  hCallerPost : sPost.callerProgramId = sPrep.callerProgramId
  hMemPost : ∀ x, sPost.mem x =
    if cpiAddrWritable sPrep.mem proposedMem inv x (cpiModeOf sPrep inv) then proposedMem x else sPrep.mem x
  hInvProg : inv.progKeyPtr = AccountView.keyPtr (b.slotPtr 6)
  hInvMetasPtr : inv.metasPtr = buf + 40
  hInvMetasLen : inv.metasLen = 4
  hInvInfos : inv.infos = [tcInfo sA (buf + 104) (b.slotPtr src.val),
    tcInfo sA (buf + 160) (b.slotPtr mint.val), tcInfo sA (buf + 216) (b.slotPtr dst.val),
    tcInfo sA (buf + 272) (b.slotPtr auth.val)]
  hMetas : decodeCpiMetas sPrep.mem inv.metasPtr inv.metasLen.toNat =
    [{ pubkeyPtr := AccountView.keyPtr (b.slotPtr src.val), isWritable := true, isSigner := false },
     { pubkeyPtr := AccountView.keyPtr (b.slotPtr mint.val), isWritable := false, isSigner := false },
     { pubkeyPtr := AccountView.keyPtr (b.slotPtr dst.val), isWritable := true, isSigner := false },
     { pubkeyPtr := AccountView.keyPtr (b.slotPtr auth.val), isWritable := false, isSigner := true }]
  hProgKey22 : readPubkey sPrep inv.progKeyPtr = splToken2022ProgId
  h22 : isToken2022Inv sPrep.mem inv
  hop : sPrep.mem inv.dataPtr = 12
  hamount : memReadU64 sPrep.mem (inv.dataPtr + 1) = amount

private theorem writeMetasList_bind4 (p : Ptr) (a0 a1 a2 a3 : AccountView) (w0 sg0 w1 sg1 w2 sg2 w3 sg3 : UInt8)
    (k : SolanaM Unit) :
    (do
      CPI.writeMeta p a0 w0 sg0
      CPI.writeMeta (p + 16) a1 w1 sg1
      CPI.writeMeta (p + 32) a2 w2 sg2
      CPI.writeMeta (p + 48) a3 w3 sg3
      k) =
      (do
        writeMetasList p [(a0, w0, sg0), (a1, w1, sg1), (a2, w2, sg2), (a3, w3, sg3)]
        k) := by
  simp only [writeMetasList, bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd]

private theorem writeInfosList_bind4 (p : Ptr) (a0 a1 a2 a3 : AccountView) (k : SolanaM Unit) :
    (do
      CPI.writeAccountInfo p a0
      CPI.writeAccountInfo (p + 56) a1
      CPI.writeAccountInfo (p + 112) a2
      CPI.writeAccountInfo (p + 168) a3
      k) =
      (do
        writeInfosList p [a0, a1, a2, a3]
        k) := by
  simp only [writeInfosList, bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd]

private noncomputable def mirrorExecTransferChecked_prep
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7}
    {a signersPtr : Ptr} {amount : UInt64} {decimals : UInt8} {s0 sA sPost : SvmState}
    (hHand0 : s0.cpiHandler = hCpi) (hAH : sA.cpiHandler = s0.cpiHandler)
    (hAC : sA.callerProgramId = s0.callerProgramId)
    (hAPriv : sA.callerSlotPrivileges = s0.callerSlotPrivileges)
    (hASp : sA.stackSp = a) (hALo : 344 ≤ a.toNat) (hAHi : a.toNat ≤ STACK_MEM_HI.toNat)
    (hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hA0 : sA.readU64 a = b.slotPtr src.val) (hA1 : sA.readU64 (a + 8) = b.slotPtr mint.val)
    (hA2 : sA.readU64 (a + 16) = b.slotPtr dst.val) (hA3 : sA.readU64 (a + 24) = b.slotPtr auth.val)
    (hTok22 : accKey s0 (b.slotPtr 6) = splToken2022ProgId)
    (hExec : mirrorExecTransferChecked (b.slotPtr 6) a amount decimals signersPtr sA = .ok () sPost) :
    MirrorTransferPrep b src dst mint auth a signersPtr amount hCpi s0 sA sPost := by
  classical
  apply Classical.choice
  as_aux_lemma =>
    unfold mirrorExecTransferChecked at hExec
    obtain ⟨_, sL0, hL0, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨rfl, hsL0⟩ := loadU64_ok_elim hL0
    obtain ⟨_, sL1, hL1, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨rfl, hsL1⟩ := loadU64_ok_elim hL1
    obtain ⟨_, sL2, hL2, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨rfl, hsL2⟩ := loadU64_ok_elim hL2
    obtain ⟨_, sL3, hL3, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨rfl, hsL3⟩ := loadU64_ok_elim hL3
    rw [hsL3, hsL2, hsL1, hsL0, u64_add_0, hA0, hA1, hA2, hA3] at hExec
    obtain ⟨buf, s1, hAlloc, hExec⟩ := (bind_ok_iff ..).mp hExec
    have ⟨hBufEq, hBufHi, hs1Eq⟩ := stackAlloc_ok (n := 344) (by decide) (hASp ▸ hALo) hAlloc
    have hBuf344 : buf.toNat + 344 = a.toNat := by
      have : (344 : UInt64).toNat = 344 := rfl
      rw [← this, hBufHi, hASp]
    have hBufNW : buf.toNat + 344 ≤ STACK_MEM_HI.toNat := by omega
    obtain ⟨_, sD0, hD0, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sD1, hD1, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sD2, hD2, hExec⟩ := (bind_ok_iff ..).mp hExec
    rw [writeMetasList_bind4, writeInfosList_bind4] at hExec
    obtain ⟨_, sM, hM, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sI, hI, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sPrep, hIx, hExec⟩ := (bind_ok_iff ..).mp hExec
    have hSys := cpi_require_rc0_elim (err := id) hExec
    have hNz : buf ≠ 0 := (sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hSys).1
    have h344Lt : (344 : UInt64) < sA.stackSp := UInt64.lt_iff_toNat_lt.mpr (by
      have : buf.toNat ≠ 0 := fun hz => hNz (UInt64.toNat_inj.mp hz)
      have : (344 : UInt64).toNat = 344 := rfl
      rw [hASp]
      omega)
    have bg : CpiInvokeAuto.CpiScratchBudget sA 344 buf :=
      ⟨⟨hASp ▸ hALo, hASp ▸ hAHi⟩, h344Lt, hBufEq.trans (by rw [hASp])⟩
    rw [hs1Eq] at hD0
    have sc0 : CpiInvokeAuto.CpiScratchFrame buf sA.stackSp sA { sA with stackSp := buf } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    obtain ⟨sc1, br1, -⟩ := bg.step_op_u64 sc0 (k := 328) (by decide) hD0 hD1
    have hD2' : storeU8 (buf + 337) 0 decimals sD1 = .ok () sD2 := by
      simpa only [storeU8, u64_add_0, u64_add_assoc, UInt64.reduceAdd] using hD2
    obtain ⟨_, wD2⟩ := bg.storeU8_step (k := 337) (by decide) hD2'
    have br2 : CpiInvokeAuto.BytesReady sD2 (buf + 328) ([12] ++ u64ToLeBytes amount) :=
      br1.preserveSpan bg (k1 := 328) (k2 := 337) (w1 := 9) (w2 := 1) (by decide) (by decide)
        rfl (Or.inl (by decide)) wD2
    have scD2 : CpiInvokeAuto.CpiScratchFrame buf sA.stackSp sA sD2 :=
      sc1.stepSpan (bg.fit (k := 337) (w := 1) (by decide))
        (by cases hD2
            rfl)
        (by cases hD2
            rfl)
        (by cases hD2
            rfl)
        (by cases hD2
            rfl)
        (by cases hD2
            rfl)
        (by cases hD2
            rfl)
        (by cases hD2
            rfl)
        wD2
    let entries : List CpiInvokeAuto.MetaEntry :=
      [(b.slotPtr src.val, 1, 0), (b.slotPtr mint.val, 0, 0), (b.slotPtr dst.val, 1, 0), (b.slotPtr auth.val, 0, 1)]
    let views := [b.slotPtr src.val, b.slotPtr mint.val, b.slotPtr dst.val, b.slotPtr auth.val]
    let L := CpiInvokeAuto.metasFirstLayout buf entries views signersPtr (if signersPtr == 0 then 0 else 1)
    have windows : ∀ acc ∈ views, CpiInvokeAuto.AccWindow acc := fun acc ha => by
      simp only [views, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      all_goals exact CpiInvokeAuto.AccWindow.of_inAccMem88 ((inAccMem_slot (nd _)).mono (by omega))
    have fitL : L.Fits buf sA.stackSp := by
      apply bg.fits_metasFirst
      all_goals dsimp only [entries, views, List.length_cons, List.length_nil]
      all_goals decide
    obtain ⟨wire, mPtrEq, scU, wAllMem⟩ := bg.marshal_metasFirst_within (L := L) (wAll := 328) (kM := 40)
      (kI := 104) (b.slotPtr 6) ⟨buf + 328, 10⟩ fitL scD2 windows rfl rfl rfl rfl rfl (by decide) (by decide)
      (by
        dsimp only [L, CpiInvokeAuto.metasFirstLayout, entries, List.length_cons, List.length_nil]
        decide)
      (by
        dsimp only [L, CpiInvokeAuto.metasFirstLayout, views, List.length_cons, List.length_nil]
        decide) hM hI hIx
    have hdr := CpiInvokeAuto.IxHdrReady.of_write (bg.hi0 (w := 40) (by decide)) hIx
    have signed := CpiInvokeAuto.signedCall_of_run (call := L.call) hSys
    have hPrepOut : ∀ x, ¬ inSpanNat buf 344 x → sPrep.mem x = sA.mem x := fun x hx =>
      scU.outside x (by
        unfold inSpanNat at hx
        rw [hASp]
        omega)
    have hStackLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hPrepAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x := fun x hx =>
      (scU.agreeAccMem (hASp ▸ hAHi) x (Nat.le_trans hStackLt hx)).trans (hAbvA x hx)
    have brPrep : CpiInvokeAuto.BytesReady sPrep (buf + 328) ([12] ++ u64ToLeBytes amount) :=
      br2.preserveSpan bg (k1 := 328) (k2 := 0) (w1 := 9) (w2 := 328) (by decide) (by decide) rfl
        (Or.inr (by decide)) (by simpa only [u64_add_0] using wAllMem)
    have hB := brPrep.2
    change memReadBytes sPrep.mem (buf + 328) (1 + 8) = 12 :: u64ToLeBytes amount at hB
    rw [memReadBytes_add] at hB
    change sPrep.mem (buf + 328) :: memReadBytes sPrep.mem (buf + 328 + 1) 8 =
      12 :: u64ToLeBytes amount at hB
    have ⟨hOp12, hBytesAmt⟩ := List.cons.inj hB
    have brU64 : CpiInvokeAuto.BytesReady sPrep (buf + 328 + 1) (u64ToLeBytes amount) :=
      ⟨by
        rw [u64_add_assoc]
        exact Nat.le_of_lt (bg.lim (k := 329) (w := 8) (by decide)), hBytesAmt⟩
    have hAmt : memReadU64 sPrep.mem (buf + 328 + 1) = amount :=
      (memReadU64_eq_readU64 sPrep _).trans brU64.to_readU64
    have hTok := b.slot_info (nd 6)
    have h6v : (6 : Fin 7).val = 6 := rfl
    rw [h6v] at hTok
    have hkp := keyPtr_toNat_of_lt (a := b.slotPtr 6) (by omega)
    have hProgKey22 : readPubkey sPrep (L.call.inv sPrep).progKeyPtr = splToken2022ProgId := by
      rw [wire.programPtr]
      exact (readPubkey_eq_of_memEqRange (by omega) fun x hx => hPrepAbv x (by
        unfold inSpan at hx
        omega)).trans hTok22
    have hInfoPtr : L.call.infosPtr = buf + 104 := by
      dsimp only [L, CpiInvokeAuto.metasFirstLayout, entries, List.length_cons, List.length_nil]
      rfl
    have hInvInfos : (L.call.inv sPrep).infos =
        [tcInfo sA (buf + 104) (b.slotPtr src.val), tcInfo sA (buf + 160) (b.slotPtr mint.val),
         tcInfo sA (buf + 216) (b.slotPtr dst.val), tcInfo sA (buf + 272) (b.slotPtr auth.val)] := by
      have hw := wire.infos
      rw [hInfoPtr] at hw
      change (L.call.inv sPrep).infos = expectedCpiInfosList sA (buf + 104) views at hw
      simpa only [views, expectedCpiInfosList, expectedCpiInfo, u64_add_assoc, UInt64.reduceAdd] using hw
    have hMetas := wire.metas
    simp only [L, CpiInvokeAuto.metasFirstLayout, entries, expectedCpiMetasList, expectedCpiMeta,
      show ((1 : UInt8) != 0) = true from rfl, show ((0 : UInt8) != 0) = false from rfl] at hMetas
    have hHandCall := signed.success
    rw [scU.handler, hAH, hHand0] at hHandCall
    obtain ⟨_, _, _, _, _, hSpPost, hHandPost, hCallerPost, _, _, _, _⟩ :=
      sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hSys
    have hInvEq : L.call.inv sPrep = decodeCpiInvocation sPrep.mem buf (buf + 104) 4 signersPtr
        (if signersPtr == 0 then 0 else 1) sPrep.callerProgramId sPrep.txDataAllocated
        sPrep.callerSlotPrivileges
        sPrep.slot sPrep.epochStartTimestamp sPrep.epoch sPrep.leaderScheduleEpoch
        sPrep.unixTimestamp sPrep.rent sPrep.callerSlotOrigDataLens := rfl
    exact ⟨⟨buf, sPrep, CpiInvokeAuto.proposal L.call sPrep, L.call.inv sPrep, hInvEq,
      hBufEq.trans (by rw [hASp]), hBufNW, hBuf344, hPrepOut, hPrepAbv, scU.sp,
      scU.handler.trans (hAH.trans hHand0), scU.caller.trans hAC, scU.privileges.trans hAPriv,
      hSys, signed.privileges, hHandCall, hSpPost, hHandPost, hCallerPost,
      signed.writeback, wire.programPtr, mPtrEq, hdr.2.2.2.1, hInvInfos, hMetas, hProgKey22,
      (isProgInv_iff_readPubkey splToken2022ProgId sPrep _).mpr hProgKey22,
      wire.dataPtr ▸ hOp12, wire.dataPtr ▸ hAmt⟩⟩

private theorem alloc_store4_ptrs
    {n : UInt64} {v0 v1 v2 v3 : UInt64} {s0 t : SvmState} {k : Ptr → SolanaM Unit}
    (hAlign : (n + 7 &&& 18446744073709551608) = n) (hn : 32 ≤ n.toNat)
    (hLo : n.toNat ≤ s0.stackSp.toNat) (hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (do
      let a ← stackAlloc n
      storeU64 a 0 v0
      storeU64 a 8 v1
      storeU64 a 16 v2
      storeU64 a 24 v3
      k a) s0 = .ok () t) :
    ∃ a sA0, a.toNat + n.toNat = s0.stackSp.toNat ∧ a.toNat ≤ STACK_MEM_HI.toNat ∧
      sA0.cpiHandler = s0.cpiHandler ∧ sA0.callerProgramId = s0.callerProgramId ∧
      sA0.callerSlotPrivileges = s0.callerSlotPrivileges ∧ sA0.stackSp = a ∧
      (∀ x, ¬ inSpanNat a 32 x → sA0.mem x = s0.mem x) ∧
      sA0.readU64 a = v0 ∧ sA0.readU64 (a + 8) = v1 ∧
      sA0.readU64 (a + 16) = v2 ∧ sA0.readU64 (a + 24) = v3 ∧ k a sA0 = .ok () t := by
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨a, s1, hAlloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, hAHi, hs1⟩ := stackAlloc_ok (n := n) hAlign hLo hAlloc
  obtain ⟨_, s2, hW0, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s3, hW1, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s4, hW2, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, sA0, hW3, hK⟩ := (bind_ok_iff ..).mp run
  have hsA0 : sA0 = writePubkey s1 a ⟨v0, v1, v2, v3⟩ := by
    rw [storeU64_ok_elim hW3, storeU64_ok_elim hW2, storeU64_ok_elim hW1, storeU64_ok_elim hW0, u64_add_0]
    rfl
  have hS4 := store4_u64_spec (a := a) (v0 := v0) (v1 := v1) (v2 := v2) (v3 := v3) (s := s1) (by omega)
  have hS0Out (x : Ptr) (hx : ¬ inSpanNat a 32 x) : sA0.mem x = s0.mem x := by
    rw [hsA0, hS4.2.2.2.2 x hx, hs1]
  refine ⟨a, sA0, by omega, by omega, hsA0 ▸ hs1 ▸ rfl, hsA0 ▸ hs1 ▸ rfl, hsA0 ▸ hs1 ▸ rfl,
    hsA0 ▸ hs1 ▸ rfl, hS0Out, hsA0.symm ▸ hS4.1, hsA0.symm ▸ hS4.2.1, hsA0.symm ▸ hS4.2.2.1,
    hsA0.symm ▸ hS4.2.2.2.1, hK⟩

private theorem unsigned_prep_sA
    (b : Slots c metas signers ix pid) {src dst mint auth : Fin 7}
    {amount : UInt64} {dec : UInt8} {s0 t : SvmState}
    (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 = .ok () t) :
    ∃ a sA, a.toNat + 32 = s0.stackSp.toNat ∧ 344 ≤ a.toNat ∧ a.toNat ≤ STACK_MEM_HI.toNat ∧
      sA.cpiHandler = s0.cpiHandler ∧ sA.callerProgramId = s0.callerProgramId ∧
      sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧ sA.stackSp = a ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x) ∧
      sA.readU64 a = b.slotPtr src.val ∧ sA.readU64 (a + 8) = b.slotPtr mint.val ∧
      sA.readU64 (a + 16) = b.slotPtr dst.val ∧ sA.readU64 (a + 24) = b.slotPtr auth.val ∧
      mirrorExecTransferChecked (b.slotPtr 6) a amount dec 0 sA = .ok () t := by
  have h32 : (32 : UInt64).toNat = 32 := rfl
  obtain ⟨a, sA, hSpEq, hAHi, hH, hC, hP, hSp, hOut, r0, r1, r2, r3, hExec⟩ :=
    alloc_store4_ptrs (n := 32) (by decide) (by decide) (by omega) hSpHi run
  exact ⟨a, sA, hSpEq, by omega, hAHi, hH, hC, hP, hSp,
    stack_preserves_above_accLo (by omega) hOut, r0, r1, r2, r3, hExec⟩

theorem tcs_def (tokProg source mint dest pdaAuthority : AccountView) (amount : UInt64)
    (decimals : UInt8) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) :
    CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals tagU32 keySeedPtr bump =
      (do
        let sbuf ← stackAlloc 104
        storeU64 sbuf 0 source
        storeU64 sbuf 8 mint
        storeU64 sbuf 16 dest
        storeU64 sbuf 24 pdaAuthority
        storeU32 (sbuf + 32) 0 tagU32
        storeU8 (sbuf + 32) 4 bump
        storeU64 (sbuf + 40) 0 (sbuf + 32)
        storeU64 (sbuf + 40) 8 4
        storeU64 (sbuf + 40) 16 keySeedPtr
        storeU64 (sbuf + 40) 24 32
        storeU64 (sbuf + 40) 32 (sbuf + 32 + 4)
        storeU64 (sbuf + 40) 40 1
        storeU64 (sbuf + 88) 0 (sbuf + 40)
        storeU64 (sbuf + 88) 8 3
        mirrorExecTransferChecked tokProg sbuf amount decimals (sbuf + 88)) := rfl

private theorem signed_prep_sA
    (b : Slots c metas signers ix pid) {src dst mint auth : Fin 7}
    {amount : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 t : SvmState}
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () t) :
    ∃ a sA, a.toNat + 104 = s0.stackSp.toNat ∧ 344 ≤ a.toNat ∧ a.toNat ≤ STACK_MEM_HI.toNat ∧
      sA.cpiHandler = s0.cpiHandler ∧ sA.callerProgramId = s0.callerProgramId ∧
      sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧ sA.stackSp = a ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x) ∧
      sA.readU64 a = b.slotPtr src.val ∧ sA.readU64 (a + 8) = b.slotPtr mint.val ∧
      sA.readU64 (a + 16) = b.slotPtr dst.val ∧ sA.readU64 (a + 24) = b.slotPtr auth.val ∧
      Pda3BufAt sA (a + 32) tagU32 keySeedPtr bump ∧
      mirrorExecTransferChecked (b.slotPtr 6) a amount dec (a + 32 + 56) sA = .ok () t := by
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  rw [tcs_def] at run
  obtain ⟨a, sA0, hSpEq, hAHi, hH0, hC0, hP0, hSp0, hOut0, r0, r1, r2, r3, run⟩ :=
    alloc_store4_ptrs (n := 104) (by decide) (by decide) (by omega) hSpHi run
  have ha32 := ptr_add (b := a) 32 32 (by omega)
  have h40 : a + 40 = a + 32 + 8 := by
    rw [u64_add_assoc]
    rfl
  have h88 : a + 88 = a + 32 + 56 := by
    rw [u64_add_assoc]
    rfl
  rw [h40, h88] at run
  obtain ⟨sA, hASp, hAH, hAC, _, _, hAPriv, hPdaBuf, hPdaOut, hExec⟩ := pda3_stores_bind_ok (by omega) run
  have hAOut : ∀ x, ¬ inSpanNat a 104 x → sA.mem x = s0.mem x := fun x hx => by
    have hin1 : ¬ inSpanNat (a + 32) 72 x := fun hin => hx ⟨by
        unfold inSpanNat at hin
        omega,
      by
        unfold inSpanNat at hin
        omega⟩
    have hin0 : ¬ inSpanNat a 32 x := fun hin => hx ⟨hin.1, by
      unfold inSpanNat at hin
      omega⟩
    rw [hPdaOut x hin1, hOut0 x hin0]
  have hEq0 (p : Ptr) (hp : p.toNat + 8 ≤ a.toNat + 32) : sA.readU64 p = sA0.readU64 p :=
    readU64_eq_of_memEqRange (by omega) fun x hx =>
      hPdaOut x (fun hin => by
        unfold inSpan at hx
        unfold inSpanNat at hin
        have : (8 : UInt64).toNat = 8 := rfl
        omega)
  have r8 := ptr_add (b := a) 8 8 (by omega)
  have r16 := ptr_add (b := a) 16 16 (by omega)
  have r24 := ptr_add (b := a) 24 24 (by omega)
  exact ⟨a, sA, hSpEq, by omega, hAHi, hAH.trans hH0, hAC.trans hC0, hAPriv.trans hP0, hASp.trans hSp0,
    stack_preserves_above_accLo (by omega) hAOut, (hEq0 a (by omega)).trans r0,
    (hEq0 _ (by omega)).trans r1, (hEq0 _ (by omega)).trans r2, (hEq0 _ (by omega)).trans r3, hPdaBuf, hExec⟩

theorem mirrorExecTransferChecked_ext_frame
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hne : src ≠ dst) (hmSrc : mint ≠ src) (hmDst : mint ≠ dst)
    (haD : auth = src ∨ (auth ≠ src ∧ auth ≠ dst))
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {a signersPtr : Ptr} {amount : UInt64} {decimals : UInt8} {s0 sA sPost : SvmState}
    {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    (hHand0 : s0.cpiHandler = hCpi) (hAH : sA.cpiHandler = s0.cpiHandler)
    (hAC : sA.callerProgramId = s0.callerProgramId) (hAPriv : sA.callerSlotPrivileges = s0.callerSlotPrivileges)
    (hASp : sA.stackSp = a) (hALo : 344 ≤ a.toNat) (hAHi : a.toNat ≤ STACK_MEM_HI.toNat)
    (hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hA0 : sA.readU64 a = b.slotPtr src.val) (hA1 : sA.readU64 (a + 8) = b.slotPtr mint.val)
    (hA2 : sA.readU64 (a + 16) = b.slotPtr dst.val) (hA3 : sA.readU64 (a + 24) = b.slotPtr auth.val)
    (hTok22 : accKey s0 (b.slotPtr 6) = splToken2022ProgId)
    (hExec : mirrorExecTransferChecked (b.slotPtr 6) a amount decimals signersPtr sA = .ok () sPost) :
    sPost.stackSp = a - 344 ∧ sPost.cpiHandler = s0.cpiHandler ∧ sPost.callerProgramId = s0.callerProgramId ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → sPost.mem x = s0.mem x) ∧
    (∀ j : Fin 7, accOwner s0 (b.slotPtr j.val) ≠ splToken2022ProgId →
      ∀ x : UInt64,
        (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
          inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
        sPost.mem x = s0.mem x) ∧
    (Token2022RuntimeGuard pid hCpi →
      ∀ j : Fin 7, j = src ∨ j = dst → accOwner s0 (b.slotPtr j.val) = splToken2022ProgId →
        accOwner sPost (b.slotPtr j.val) ≠ pid) ∧
    (accCallerSigner s0 (b.slotPtr auth.val) = false →
      signersPtr ≠ 0 ∧ ∃ sPrep : SvmState, (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x) ∧
        (∀ x, a.toNat ≤ x.toNat → sPrep.mem x = sA.mem x) ∧
        cpiSignedBySeeds sPrep.mem s0.callerProgramId
          (AccountView.keyPtr (b.slotPtr auth.val)) signersPtr 1 = true) := by
  have _ := hne
  obtain ⟨buf, sPrep, proposedMem, inv, hInvEq, hBufEq, hBufNW, hBuf344, hPrepOut, hPrepAbv,
    hPrepSp, hPrepHand, hPrepCaller, hPrepPriv, _, hPrivOk, hHandCall,
    hSpPost, hHandPost, hCallerPost, hMemPost, _, _, _, hInvInfos, hMetas, hProgKey22, _, _, _⟩ :=
    mirrorExecTransferChecked_prep b nd hHand0 hAH hAC hAPriv hASp hALo hAHi
      hAbvA hA0 hA1 hA2 hA3 hTok22 hExec
  have infoOf (i : Fin 7) := b.slot_info (nd i)
  have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (nd i) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd i))
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h72Off : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hMaxPad : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hP (c : UInt64) (hc : c.toNat ≤ 344) : (buf + c).toNat = buf.toNat + c.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hNotProg {q : Pubkey} (hneQ : splToken2022ProgId ≠ q) (hInvQ : readPubkey sPrep inv.progKeyPtr = q) :
      False := hneQ (hProgKey22.symm.trans hInvQ)
  obtain ⟨hFr, _, _⟩ := hPol.2 sPrep.mem proposedMem inv
    (fun h => hNotProg (by decide) ((isSplTokenV1Inv_iff_readPubkey sPrep inv).mp h))
    (fun h => hNotProg (by decide) ((isSystemProgInv_iff_readPubkey sPrep inv).mp h))
    (fun h => hNe22 (((isProgInv_iff_readPubkey pid sPrep inv).mp h).symm.trans hProgKey22)) hHandCall
  have slotLenEq (i : Fin 7) : (sA.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size := by
    have hi := infoOf i
    have h80 : (b.slotPtr i.val + ABI.accDataLenOffset).toNat = (b.slotPtr i.val).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    rw [readU64_eq_of_memEqRange (by omega) fun x hx => hAbvA x (by
        unfold inSpan at hx
        omega),
      (hdr i).2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have keyOf (i : Fin 7) : readPubkey sPrep (AccountView.keyPtr (b.slotPtr i.val)) = b.key i := by
    have hi := infoOf i
    have hkp := keyPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
    exact (readPubkey_eq_of_memEqRange (by omega) fun x hx => hPrepAbv x (by
      unfold inSpan at hx
      omega)).trans (hdr i).1
  let slotMatch (k : Fin 7) (w : CpiAccountInfo) : Prop :=
    w.keyPtr = AccountView.keyPtr (b.slotPtr k.val) ∧ w.ownerPtr = AccountView.ownerPtr (b.slotPtr k.val) ∧
    w.lamportsPtr = b.slotPtr k.val + ABI.accLamportsOffset ∧ w.dataPtr = b.dataPtr k.val ∧
    w.dataLen.toNat = (b.acct k).data.size
  have wrtCase {w : CpiAccountInfo} (hw : w ∈ inv.infos) (hW : cpiMetaAllowsWrite sPrep.mem inv w = true) :
      slotMatch src w ∨ slotMatch dst w := by
    have keyMemEq {i j : Fin 7} (ne : i ≠ j) :
        memEq32 sPrep.mem (AccountView.keyPtr (b.slotPtr i.val)) (AccountView.keyPtr (b.slotPtr j.val)) = false := by
      cases hq : memEq32 sPrep.mem (AccountView.keyPtr (b.slotPtr i.val)) (AccountView.keyPtr (b.slotPtr j.val))
      · rfl
      · exfalso
        have eq := (memEq32_iff_readPubkey sPrep _ _).mp hq
        rw [keyOf i, keyOf j] at eq
        exact b.key_ne ne (nd i) (nd j) eq
    unfold cpiMetaAllowsWrite at hW
    rw [hMetas] at hW
    simp only [Bool.not_eq_true', Bool.or_eq_true] at hW
    split at hW
    · cases hW
    · simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.true_and, Bool.false_and, Bool.false_or,
        Bool.or_eq_true] at hW
      rw [hInvInfos] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl, rfl, rfl, slotLenEq src⟩
      · simp only [keyMemEq hmSrc, keyMemEq hmDst, Bool.false_eq_true, or_self] at hW
      · exact Or.inr ⟨rfl, rfl, rfl, rfl, slotLenEq dst⟩
      · rcases haD with rfl | ⟨haS, haD⟩
        · exact Or.inl ⟨rfl, rfl, rfl, rfl, slotLenEq auth⟩
        · simp only [keyMemEq haS, keyMemEq haD, Bool.false_eq_true, or_self] at hW
  have info16All (x : Ptr) (hx : ACC_MEM_LO.toNat ≤ x.toNat) {w : CpiAccountInfo} (hw : w ∈ inv.infos) :
      ¬ inSpan (w.infoPtr + 16) 8 x := by
    have info16 (c : UInt64) (hc : c.toNat + 56 ≤ 344) : ¬ inSpan (buf + c + 16) 8 x := fun h16 => by
      have hc' := hP c (by omega)
      have h16v : (16 : UInt64).toNat = 16 := rfl
      have h16' := u64_add_toNat_noWrap (a := buf + c) (b := 16) (by omega)
      unfold inSpan at h16
      omega
    rw [hInvInfos] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact info16 104 (by decide)
    · exact info16 160 (by decide)
    · exact info16 216 (by decide)
    · exact info16 272 (by decide)
  have notInSlotFull {k : Fin 7} {w : CpiAccountInfo} {x : Ptr} (hEq : slotMatch k w)
      (nFullK : ¬ inSlotFull (b.slotPtr k.val) (b.acct k).data.size x) :
      ¬ inSpanNat w.dataPtr (w.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x ∧
      ¬ inSpan w.lamportsPtr 8 x ∧ ¬ inSpan (w.lamportsPtr + 8) 8 x ∧ ¬ inSpan w.ownerPtr 32 x := by
    have hkInfo := infoOf k
    have hdK := dataPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
    change (b.dataPtr k.val).toNat = (b.slotPtr k.val).toNat + 88 at hdK
    have hoK := ownerPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
    have h72K := u64_add_toNat_noWrap (a := b.slotPtr k.val) (b := ABI.accLamportsOffset) (by omega)
    have h80K := u64_add_toNat_noWrap (a := b.slotPtr k.val + ABI.accLamportsOffset) (b := 8) (by omega)
    rcases hEq with ⟨_, hOwn, hLam, hDat, hdl⟩
    refine ⟨fun h => nFullK ?_, fun h => nFullK ?_, fun h => nFullK ?_, fun h => nFullK ?_⟩
    · unfold inSlotFull inSpanNat at *
      rw [hDat, hdl, hdK] at h
      omega
    · unfold inSlotFull inSpanNat
      unfold inSpan at h
      rw [hLam, h72K] at h
      omega
    · unfold inSlotFull inSpanNat
      unfold inSpan at h
      rw [hLam, h80K] at h
      omega
    · unfold inSlotFull inSpanNat
      unfold inSpan at h
      rw [hOwn, hoK] at h
      omega
  have propKeepOf (x : Ptr) (hx : ACC_MEM_LO.toNat ≤ x.toNat)
      (hN : ∀ w ∈ inv.infos, cpiMetaAllowsWrite sPrep.mem inv w = true →
        (memEq32 sPrep.mem w.ownerPtr inv.progKeyPtr = true →
          ¬ inSpanNat w.dataPtr (w.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x ∧
          ¬ inSpan (w.lamportsPtr + 8) 8 x ∧ ¬ inSpan w.ownerPtr 32 x) ∧
        ¬ inSpan w.lamportsPtr 8 x) : sPost.mem x = s0.mem x := by
    rw [hMemPost x, hFr x (fun w hw hW hO => ((hN w hw hW).1 hO).1) (fun w hw hW => (hN w hw hW).2)
        (fun w hw hW hO => ⟨info16All x hx hw, ((hN w hw hW).1 hO).2.1⟩)
        (fun w hw hW hO _ => ((hN w hw hW).1 hO).2.2), ite_self]
    exact hPrepAbv x hx
  have packDisj {k : Fin 7} {w : CpiAccountInfo} {x : Ptr} (hEq : slotMatch k w)
      (nf : ¬ inSlotFull (b.slotPtr k.val) (b.acct k).data.size x) :
      (memEq32 sPrep.mem w.ownerPtr inv.progKeyPtr = true →
        ¬ inSpanNat w.dataPtr (w.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x ∧
        ¬ inSpan (w.lamportsPtr + 8) 8 x ∧ ¬ inSpan w.ownerPtr 32 x) ∧
      ¬ inSpan w.lamportsPtr 8 x :=
    let ⟨a1, a2, a3, a4⟩ := notInSlotFull hEq nf
    ⟨fun _ => ⟨a1, a3, a4⟩, a2⟩
  have propOutside (x : Ptr) (hx : ACC_MEM_LO.toNat ≤ x.toNat) (hNot : ¬ b.inDirtySlots [src.val, dst.val] x) :
      sPost.mem x = s0.mem x :=
    propKeepOf x hx fun w hw hW => (wrtCase hw hW).elim
      (fun h => packDisj h fun hf => hNot ⟨src, by simp, nd src, hf⟩)
      (fun h => packDisj h fun hf => hNot ⟨dst, by simp, nd dst, hf⟩)
  have ownKeep (j : Fin 7) (hNot : accOwner s0 (b.slotPtr j.val) ≠ splToken2022ProgId) (x : Ptr)
      (hx : inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
            inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) :
      sPost.mem x = s0.mem x := by
    have hj := infoOf j
    have hoJ := ownerPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
    have h80J := u64_add_toNat_noWrap (a := b.slotPtr j.val) (b := ABI.accDataLenOffset) (by omega)
    have hFullJ : inSlotFull (b.slotPtr j.val) (b.acct j).data.size x := by
      unfold inSlotFull inSpanNat
      rcases hx with hx | hx
      · unfold inSpan at hx
        omega
      · unfold inSpanNat at hx
        omega
    have xLo : ACC_MEM_LO.toNat ≤ x.toNat := by
      unfold inSlotFull inSpanNat at hFullJ
      omega
    by_cases hIn : j = src ∨ j = dst
    · have hNotCallee : memEq32 sPrep.mem (AccountView.ownerPtr (b.slotPtr j.val)) inv.progKeyPtr = false := by
        cases hq : memEq32 sPrep.mem (AccountView.ownerPtr (b.slotPtr j.val)) inv.progKeyPtr
        · rfl
        · exfalso
          have eq := (memEq32_iff_readPubkey sPrep _ _).mp hq
          have eqL : readPubkey sPrep (AccountView.ownerPtr (b.slotPtr j.val)) = accOwner s0 (b.slotPtr j.val) :=
            readPubkey_eq_of_memEqRange (by omega) fun y hy => hPrepAbv y (by
              unfold inSpan at hy
              omega)
          exact hNot (eqL.symm.trans (eq.trans hProgKey22))
      have notOwnK {k : Fin 7} {w : CpiAccountInfo} (hEq : slotMatch k w) :
          (memEq32 sPrep.mem w.ownerPtr inv.progKeyPtr = true →
            ¬ inSpanNat w.dataPtr (w.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x ∧
            ¬ inSpan (w.lamportsPtr + 8) 8 x ∧ ¬ inSpan w.ownerPtr 32 x) ∧
          ¬ inSpan w.lamportsPtr 8 x := by
        by_cases eqJK : j = k
        · subst eqJK
          refine ⟨fun hCal => absurd hCal (by
            rw [hEq.2.1, hNotCallee]
            decide), fun hLam => ?_⟩
          rw [hEq.2.2.1] at hLam
          have h72J := u64_add_toNat_noWrap (a := b.slotPtr j.val) (b := ABI.accLamportsOffset) (by omega)
          unfold inSpan at hLam
          rcases hx with hx | hx
          · unfold inSpan at hx
            omega
          · unfold inSpanNat at hx
            omega
        · exact packDisj hEq fun hK => by
            unfold inSlotFull inSpanNat at hFullJ hK
            rcases TxCommitFrame.slotDisjoint eqJK (nd j) (nd k) with hsep | hsep
            all_goals omega
      exact propKeepOf x xLo fun w hw hW => (wrtCase hw hW).elim notOwnK notOwnK
    · refine propOutside x xLo fun ⟨i, hi, _, hf⟩ => ?_
      have hne : j ≠ i := fun eq => hIn (by
        subst eq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        exact hi.imp Fin.ext Fin.ext)
      unfold inSlotFull inSpanNat at hFullJ hf
      rcases TxCommitFrame.slotDisjoint hne (nd j) (nd i) with hsep | hsep
      all_goals omega
  refine ⟨hSpPost.trans (hPrepSp.trans hBufEq),
    hHandPost.trans (hPrepHand.trans hHand0.symm), hCallerPost.trans hPrepCaller, propOutside, ownKeep,
    fun hGuard j hj hOwn22 eqPid => ?_, fun hNotSig => ?_⟩
  · have hInv22 :
        memReadU64 sPrep.mem inv.progKeyPtr = CPI.TOKEN_2022_W0 ∧
        memReadU64 sPrep.mem (inv.progKeyPtr + 8) = CPI.TOKEN_2022_W1 ∧
        memReadU64 sPrep.mem (inv.progKeyPtr + 16) = CPI.TOKEN_2022_W2 ∧
        memReadU64 sPrep.mem (inv.progKeyPtr + 24) = CPI.TOKEN_2022_W3 :=
      (Pubkey.mk.injEq ..).mp hProgKey22
    have guardAt {k : Fin 7} (ip : Ptr) (hMem : tcInfo sA ip (b.slotPtr k.val) ∈ inv.infos)
        (hOwnK : accOwner s0 (b.slotPtr k.val) = splToken2022ProgId)
        (eqPidK : accOwner sPost (b.slotPtr k.val) = pid) : False := by
      have hkInfo := infoOf k
      have hoK := ownerPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
      have hPrepOwn : accOwner sPrep (b.slotPtr k.val) = splToken2022ProgId :=
        (readPubkey_eq_of_memEqRange (by omega) fun y hy => hPrepAbv y (by
          unfold inSpan at hy
          omega)).trans hOwnK
      let ti := tcInfo sA ip (b.slotPtr k.val)
      have hOwned : memEq32 sPrep.mem ti.ownerPtr inv.progKeyPtr = true :=
        (memEq32_iff_readPubkey sPrep _ _).mpr (hPrepOwn.trans hProgKey22.symm)
      by_cases hMW : cpiMetaAllowsWrite sPrep.mem inv ti = true
      · have hAll : ∀ y, inSpan (AccountView.ownerPtr (b.slotPtr k.val)) 32 y →
            sPost.mem y = proposedMem y := fun y hy => by
          have hSub : decide (y - AccountView.ownerPtr (b.slotPtr k.val) < 32) = true := by
            unfold inSpan at hy
            exact decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by
              rw [u64_sub_toNat_noWrap (by omega)]
              omega))
          have hCW : cpiAccountWritable sPrep.mem proposedMem inv ti y (cpiModeOf sPrep inv) = true := by
            unfold cpiAccountWritable cpiWriteWindowOf CpiWriteWindow.contains
            simp [ti, hMW, hOwned, hSub]
          have hAW : cpiAddrWritable sPrep.mem proposedMem inv y (cpiModeOf sPrep inv) = true :=
            List.any_eq_true.mpr ⟨ti, hMem, hCW⟩
          simp only [hMemPost y, hAW, ↓reduceIte]
        have frame := hGuard sPrep.mem proposedMem inv hInv22 hHandCall
        have oldOwner : readPubkey { mem := sPrep.mem } ti.ownerPtr ≠ pid :=
          fun eq => hNe22 (eq.symm.trans hPrepOwn)
        have newOwner : readPubkey { mem := proposedMem } ti.ownerPtr = pid :=
          (readPubkey_eq_of_memEqRange (s1 := { sPost with mem := proposedMem }) (s2 := sPost) (by omega)
            fun y hy => (hAll y hy).symm).trans eqPidK
        exact frame.owner_ne hMem (by
          change (AccountView.ownerPtr (b.slotPtr k.val)).toNat + 32 ≤ 2 ^ 64
          omega) oldOwner newOwner
      · have hAll : ∀ y, inSpan (AccountView.ownerPtr (b.slotPtr k.val)) 32 y →
            sPost.mem y = s0.mem y := fun y hy => by
          have notGuardK {m : Fin 7} {w : CpiAccountInfo}
              (hW : cpiMetaAllowsWrite sPrep.mem inv w = true) (hEq : slotMatch m w) :
              (memEq32 sPrep.mem w.ownerPtr inv.progKeyPtr = true →
                ¬ inSpanNat w.dataPtr (w.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) y ∧
                ¬ inSpan (w.lamportsPtr + 8) 8 y ∧ ¬ inSpan w.ownerPtr 32 y) ∧
              ¬ inSpan w.lamportsPtr 8 y :=
            packDisj (x := y) hEq fun hK => by
              by_cases eqMK : m = k
              · subst eqMK
                apply hMW
                unfold cpiMetaAllowsWrite cpiCallerPrivileges at hW ⊢
                rw [hEq.1, hEq.2.2.1] at hW
                exact hW
              · have hm := infoOf m
                unfold inSpan at hy
                unfold inSlotFull inSpanNat at hK
                rcases TxCommitFrame.slotDisjoint eqMK (nd m) (nd k) with hsep | hsep
                all_goals omega
          exact propKeepOf y (by
            unfold inSpan at hy
            omega) fun w hw hW => (wrtCase hw hW).elim (notGuardK hW) (notGuardK hW)
        exact hNe22 (eqPidK.symm.trans ((readPubkey_eq_of_memEqRange (by omega) hAll).trans hOwnK))
    rcases hj with rfl | rfl
    · exact guardAt (buf + 104) (by
        rw [hInvInfos]
        simp) hOwn22 eqPid
    · exact guardAt (buf + 216) (by
        rw [hInvInfos]
        simp) hOwn22 eqPid
  · have idx : (decodeCpiMetas sPrep.mem inv.metasPtr inv.metasLen.toNat)[3]? =
        some (expectedCpiMeta (b.slotPtr auth.val) 0 1) := by
      rw [hMetas]
      rfl
    obtain ⟨info, _, rights⟩ := CpiInvokeAuto.resolveMeta hPrivOk idx
    have kInfoEq {k : Fin 7} (hKP : info.keyPtr = AccountView.keyPtr (b.slotPtr k.val)) : k = auth :=
      Classical.byContradiction fun hneK => by
        have eq := (memEq32_iff_readPubkey sPrep _ _).mp
          (hKP ▸ (memEq32_iff_memReadPubkey ..).mpr rights.key)
        dsimp only [expectedCpiMeta] at eq
        rw [keyOf k, keyOf auth] at eq
        exact b.key_ne hneK (nd k) (nd auth) eq
    have hInfoAt : info.keyPtr = AccountView.keyPtr (b.slotPtr auth.val) ∧
        info.lamportsPtr = b.slotPtr auth.val + ABI.accLamportsOffset := by
      have hm := rights.member
      rw [hInvInfos] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · rw [kInfoEq (k := src) rfl]
        exact ⟨rfl, rfl⟩
      · rw [kInfoEq (k := mint) rfl]
        exact ⟨rfl, rfl⟩
      · rw [kInfoEq (k := dst) rfl]
        exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    have hAuthInfo := infoOf auth
    have hF := accCallerSigner_false_of_cpi hInfoAt.2 hInfoAt.1 hAuthInfo.1 (by omega) hPrepAbv hNotSig
    have hF' : (cpiCallerPrivileges inv.callerSlotPrivileges sPrep.mem info).1 = false := by
      rw [show inv.callerSlotPrivileges = sPrep.callerSlotPrivileges from hInvEq ▸ rfl, hPrepPriv]
      exact hF
    have hSigned := (rights.signer rfl).resolve_left fun h => by
      rw [hF'] at h
      cases h
    rw [show inv.callerProgramId = s0.callerProgramId from hInvEq ▸ hPrepCaller,
      show inv.seedsPtr = signersPtr from hInvEq ▸ rfl, hInfoAt.1] at hSigned
    have hNz : signersPtr ≠ 0 := by
      intro hz
      have hSl0 : inv.seedsLen = 0 := by
        rw [hInvEq, hz]
        rfl
      rw [hSl0] at hSigned
      unfold cpiSignedBySeeds at hSigned
      simp at hSigned
    have hSl1 : inv.seedsLen = 1 := by
      rw [hInvEq]
      change (if signersPtr == 0 then (0 : UInt64) else 1) = 1
      rw [beq_false_of_ne hNz]
      rfl
    rw [hSl1] at hSigned
    exact ⟨hNz, sPrep, hPrepAbv, fun x hx => hPrepOut x (fun hin => by
      unfold inSpanNat at hin
      omega), hSigned⟩

theorem tokenTransferChecked_tok22_frame
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hne : src ≠ dst) (hmSrc : mint ≠ src) (hmDst : mint ≠ dst)
    (haD : auth = src ∨ (auth ≠ src ∧ auth ≠ dst))
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {amount : UInt64} {dec : UInt8} {s0 t : SvmState} {dirty : List (Fin 7)}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    (hHand : s0.cpiHandler = hCpi) (_hCaller : s0.callerProgramId = pubkeyToBytes pid)
    (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTok22 : accKey s0 (b.slotPtr 6) = splToken2022ProgId)
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 = .ok () t) :
    t.stackSp = s0.stackSp - 376 ∧ t.cpiHandler = s0.cpiHandler ∧ t.callerProgramId = s0.callerProgramId ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s0.mem x) ∧
    (∀ j : Fin 7, accOwner s0 (b.slotPtr j.val) ≠ splToken2022ProgId →
      ∀ x : UInt64,
        (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
          inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
        t.mem x = s0.mem x) ∧
    (Token2022RuntimeGuard pid hCpi →
      ∀ j : Fin 7, j = src ∨ j = dst → accOwner s0 (b.slotPtr j.val) = splToken2022ProgId →
        accOwner t (b.slotPtr j.val) ≠ pid) := by
  obtain ⟨a, sA, hASpEq, hALo, hAHi, hAH, hAC, hAPriv, hASp, hAbvA, hA0, hA1, hA2, hA3, hExec⟩ :=
    unsigned_prep_sA b hSpLo hSpHi run
  obtain ⟨hSp, hH, hC, hFr, hKeep, hGuard, _⟩ := mirrorExecTransferChecked_ext_frame b nd hne hmSrc hmDst haD
    hPol hNe22 pre hHand hAH hAC hAPriv hASp hALo hAHi hAbvA hA0 hA1 hA2 hA3 hTok22 hExec
  have hSpEq : a - 344 = s0.stackSp - 376 := by
    apply UInt64.toNat_inj.mp
    have : (344 : UInt64).toNat = 344 := rfl
    have : (376 : UInt64).toNat = 376 := rfl
    rw [u64_sub_toNat_noWrap (by omega), u64_sub_toNat_noWrap (by omega)]
    omega
  exact ⟨hSp.trans hSpEq, hH, hC, hFr, hKeep, hGuard⟩

theorem tokenTransferCheckedSigned_tok22_frame
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hne : src ≠ dst) (hmSrc : mint ≠ src) (hmDst : mint ≠ dst)
    (haD : auth = src ∨ (auth ≠ src ∧ auth ≠ dst))
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {amount : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 t : SvmState} {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    (hHand : s0.cpiHandler = hCpi) (hCaller : s0.callerProgramId = pubkeyToBytes pid)
    (hPriv : s0.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hTok22 : accKey s0 (b.slotPtr 6) = splToken2022ProgId)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () t) :
    t.stackSp = s0.stackSp - 448 ∧ t.cpiHandler = s0.cpiHandler ∧ t.callerProgramId = s0.callerProgramId ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s0.mem x) ∧
    (∀ j : Fin 7, accOwner s0 (b.slotPtr j.val) ≠ splToken2022ProgId →
      ∀ x : UInt64,
        (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
          inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
        t.mem x = s0.mem x) ∧
    (Token2022RuntimeGuard pid hCpi →
      ∀ j : Fin 7, j = src ∨ j = dst → accOwner s0 (b.slotPtr j.val) = splToken2022ProgId →
        accOwner t (b.slotPtr j.val) ≠ pid) ∧
    (b.key auth ∉ signers →
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump)
        (pubkeyToBytes pid) = pubkeyToBytes (b.key auth)) := by
  obtain ⟨a, sA, hASpEq, hALo, hAHi, hAH, hAC, hAPriv, hASp, hAbvA, hA0, hA1, hA2, hA3, hPdaBuf, hExec⟩ :=
    signed_prep_sA b hSpLo hSpHi run
  obtain ⟨hSp, hH, hC, hFr, hKeep, hGuard, hSignedPda⟩ := mirrorExecTransferChecked_ext_frame b nd hne hmSrc hmDst haD
    hPol hNe22 pre hHand hAH hAC hAPriv hASp hALo hAHi hAbvA hA0 hA1 hA2 hA3 hTok22 hExec
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have ha32 := ptr_add (b := a) 32 32 (by omega)
  have hSpEq : a - 344 = s0.stackSp - 448 := by
    apply UInt64.toNat_inj.mp
    have : (344 : UInt64).toNat = 344 := rfl
    have : (448 : UInt64).toNat = 448 := rfl
    rw [u64_sub_toNat_noWrap (by omega), u64_sub_toNat_noWrap (by omega)]
    omega
  refine ⟨hSp.trans hSpEq, hH, hC, hFr, hKeep, hGuard, fun hNotMem => ?_⟩
  have hNotSig : accCallerSigner s0 (b.slotPtr auth.val) = false :=
    (Bool.not_eq_true _).mp (mt (callerFlags b nd auth hPriv).1.mp hNotMem)
  obtain ⟨_, sPrep, hPrepAbv, hPrepA, hSeeds⟩ := hSignedPda hNotSig
  have hBufPrep : Pda3BufAt sPrep (a + 32) tagU32 keySeedPtr bump :=
    pda3Buf_transfer (by omega) (fun x hx => hPrepA x (by
        unfold inSpanNat at hx
        omega)) hPdaBuf
  have hAuthInfo := b.slot_info (nd auth)
  have hKeyPtr := keyPtr_toNat_of_lt (a := b.slotPtr auth.val) (by omega)
  have hDerive := (pda3_derive_from_buf (s := sPrep) (s0 := s0) (by omega) (by omega) hSeedLo hSeedNW
    (by omega) (by omega) hPrepAbv hBufPrep (hCaller ▸ hSeeds)).1
  have hHdr := b.slot_hdr_info_of_unchanged (nd auth) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd auth))
  have hAuthKey : readPubkey s0 (AccountView.keyPtr (b.slotPtr auth.val)) = b.key auth := hHdr.1
  rw [hAuthKey] at hDerive
  exact hDerive
private theorem tok22Keep_of_mem {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {i : Fin 7} {post : SvmState}
    (hAg : ∀ x : Ptr,
      (inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x ∨
        inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) →
      post.mem x = b.sPre.mem x) :
    (∀ a, c.accts (b.key i) = some a → ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data) ∧
    (c.accts (b.key i) = none → ∀ a', (commitTx c metas signers post).accts (b.key i) = some a' →
      a'.owner = Pubkey.zero ∧ a'.data.size = 0) := by
  have hInfo := b.slot_info (nd i)
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have h80 := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accDataLenOffset) (by omega)
  have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have hdp := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  change (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 at hdp
  have hDlen : post.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size :=
    (readU64_eq_of_memEqRange (by omega) fun x hx => hAg x (Or.inr (by
      unfold inSpan at hx
      unfold inSpanNat
      have : (8 : UInt64).toNat = 8 := rfl
      exact ⟨hx.1, by omega⟩))).trans hInfo.2.2.2.2.2.2.1
  have hOwn : accOwner post (b.slotPtr i.val) = (b.acct i).owner :=
    (readPubkey_eq_of_memEqRange (by omega) fun x hx => hAg x (Or.inl hx)).trans hInfo.2.2.2.2.1
  have hLenNat : (post.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size :=
    (congrArg UInt64.toNat hDlen).trans (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
  refine ⟨fun a ha => ?_, fun hNone a' ha' => ?_⟩
  · rcases hw : metaIsWritable metas (b.key i) with _ | _
    · exact ⟨a, (commitTx_readOnly_eq c metas signers post hw).trans ha, rfl, rfl⟩
    · have rd := TxCommitFrame.readback_of_fields ⟨nd i, hw⟩ hOwn hLenNat
      have hEqA : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
      have hDataEq : ((commitTx c metas signers post).acctOrEmpty (b.key i)).data = a.data := by
        rw [← hEqA, rd.data_eq]
        refine byteArray_ext_of_read_eq (readByteArray_size _ _ _) fun j hj => ?_
        have hj' : j < (b.acct i).data.size := by
          rw [readByteArray_size] at hj
          exact hj
        have hNW := u64_add_ofNat_toNat_noWrap (a := b.dataPtr i.val) (k := j) (by omega)
        rw [byteArrayRead_readByteArray post _ _ j hj']
        exact (hAg _ (Or.inr ⟨by
            rw [hNW]
            omega,
          by
            rw [hNW]
            omega⟩)).trans
          ((ConstructiveChainAuto.slotFacts b i.isLt (nd i)).data j hj')
      exact ⟨_, rd.lookup, rd.owner_eq.trans (congrArg ChainAcct.owner hEqA), hDataEq⟩
  · have hw : metaIsWritable metas (b.key i) = true :=
      Classical.byContradiction fun hro => by
        rw [commitTx_readOnly_eq c metas signers post (Bool.eq_false_iff.mpr hro), hNone] at ha'
        cases ha'
    have hSz0 : (b.acct i).data.size = 0 := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hNone]
    have hOwn0 : (b.acct i).owner = Pubkey.zero := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hNone]
    have rd := TxCommitFrame.readback_of_fields ⟨nd i, hw⟩ hOwn hLenNat
    cases ha'.symm.trans rd.lookup
    exact ⟨rd.owner_eq.trans hOwn0, rd.data_size_eq.trans hSz0⟩

theorem finalizeTok22 {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α} {post : SvmState}
    (htok22 : b.key 6 = splToken2022ProgId) (hNe22 : pid ≠ splToken2022ProgId)
    (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1])
    (frSlots : FrameSlots b src dst b.sPre post)
    (hKeep : ∀ i : Fin 7, i = src ∨ i = dst → (b.acct i).owner ≠ splToken2022ProgId →
      ∀ x : Ptr,
        (inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x ∨
          inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) →
        post.mem x = b.sPre.mem x)
    (hGuard : Token2022RuntimeGuard pid hCpi →
      ∀ i : Fin 7, i = src ∨ i = dst → (b.acct i).owner = splToken2022ProgId → accOwner post (b.slotPtr i.val) ≠ pid)
    (hd : Dex.read post (b.dataPtr 0) = du (Dex.read b.sPre (b.dataPtr 0)))
    (ha : codec.read post (b.dataPtr 1) = au (codec.read b.sPre (b.dataPtr 1)))
    (preserve : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0)))) :
    VaultResult codec b src dst mint amount du au hCpi post := by
  have hc : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (Dex.read post (b.dataPtr 0)) := hd ▸ preserve
  have dp : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0) := Dex.readBytes_eq_read_pre b (nd 0) d.fits
  have different {i j : Fin 7} (hi : i.val ∈ [0, 1]) (hj : j.val ∉ [0, 1]) : i ≠ j := fun h => hj (h ▸ hi)
  have rbD := core_readback_slots b nd frSlots (different (i := 0) (by decide) hsrcN)
    (different (i := 0) (by decide) hdstN) d.writable
  have rbA := core_readback_slots b nd frSlots (different (i := 1) (by decide) hsrcN)
    (different (i := 1) (by decide) hdstN) a.writable
  let d' := (commitTx c metas signers post).acctOrEmpty (b.key 0)
  let a' := (commitTx c metas signers post).acctOrEmpty (b.key 1)
  have hdr : Dex.readBytes d'.data = Dex.read post (b.dataPtr 0) := rbD.readStruct (svm_codec Dex) d.fits
  have dexRead := hdr.trans (hd.trans (congrArg du dp.symm))
  have stRead := (rbA.readStruct codec a.fits).trans (ha.trans (congrArg au (a.readPre codec (nd 1)).symm))
  have conRead (hOld : Conserves (Dex.readBytes (b.acct 0).data)) : Conserves (Dex.readBytes d'.data) :=
    hdr ▸ hc (dp ▸ hOld)
  have other k (h0 : k ≠ b.key 0) (h1 : k ≠ b.key 1) (hs : k ≠ b.key src) (ht : k ≠ b.key dst) :=
    other_slots b frSlots h0 h1 hs ht
  have untouched := fun k a h0 h1 hs ht => (other k h0 h1 hs ht).1 a
  refine ⟨⟨Or.inr htok22, frSlots, ⟨d', rbD.lookup, rbD.owner_eq, rbD.data_size_eq, dexRead⟩,
    fun h => ⟨d', rbD.lookup, rbD.owner_eq, rbD.data_size_eq, conRead h⟩,
    ⟨a', rbA.lookup, rbA.owner_eq, rbA.data_size_eq, stRead⟩,
    fun hSpl => absurd (hSpl.symm.trans htok22) (by decide),
    fun _ i hi hNot22 => tok22Keep_of_mem nd (hKeep i hi hNot22), ?_,
    fun k old h0 h1 hs hd hk => ⟨old, untouched k old h0 h1 hs hd hk, rfl, rfl⟩,
    fun k h0 h1 hs ht => (other k h0 h1 hs ht).2⟩, fun hSpl => absurd (hSpl.symm.trans htok22) (by decide)⟩
  intro _ hGuard' i hi hOwn22 a' ha'
  rcases hw : metaIsWritable metas (b.key i) with _ | _
  · rw [commitTx_readOnly_eq c metas signers post hw] at ha'
    cases hC : c.accts (b.key i) with
    | none =>
      rw [hC] at ha'
      cases ha'
    | some ac =>
      rw [hC] at ha'
      obtain rfl := Option.some.inj ha'
      have : ac.owner = splToken2022ProgId := (AgaveAuto.acctOrEmpty_eq_of_lookup hC) ▸ hOwn22
      exact fun eqPid => hNe22 (eqPid.symm.trans this)
  · have hEq : a' = readChainAcctFromSlot post (b.key i) (b.slotPtr i.val) (b.acct i).executable :=
      Option.some.inj (ha'.symm.trans (commitTx_writable_at_slot c metas signers post hw
        (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i (nd i))))
    rw [hEq, readChainAcctFromSlot_owner]
    exact hGuard hGuard' i hi hOwn22
theorem dirty01_preserves_tokSlot (b : Slots c metas signers ix pid) (nd : ∀ k, b.nonDup k = true)
    {i : Fin 7} (hiN : i.val ∉ [0, 1]) {s t : SvmState} {dirty : List (Fin 7)}
    (tail : MemStackOr s t (TxCommitFrame.dirtyData b dirty)) (sub : ∀ n ∈ dirty, n ∈ [0, 1]) :
    ∀ x : Ptr,
      (inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x ∨
        inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) →
      t.mem x = s.mem x := by
  have hi := b.slot_info (nd i)
  have hclean : i ∉ dirty := fun h => hiN (by
    have hs := sub i h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    all_goals decide)
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have h80 := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accDataLenOffset) (by omega)
  have h32v : (32 : UInt64).toNat = 32 := rfl
  have wOwn : FrameAuto.WithinSlot b i (AccountView.ownerPtr (b.slotPtr i.val)) 32 :=
    ⟨by omega, by
      unfold FrameAuto.slotSize
      omega⟩
  have wData : FrameAuto.WithinSlot b i (b.slotPtr i.val + ABI.accDataLenOffset)
      (UInt64.ofNat (8 + (b.acct i).data.size)) :=
    ⟨by omega, by
      unfold FrameAuto.slotSize
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega⟩
  intro x hx
  rcases hx with hx | hx
  · exact (AgaveAuto.cleanSlot_unchanged tail wOwn (nd i) hclean x hx).symm
  · refine (AgaveAuto.cleanSlot_unchanged tail wData (nd i) hclean x ?_).symm
    change _ ≤ _ ∧ _ < _ + (UInt64.ofNat (8 + (b.acct i).data.size)).toNat
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hx
theorem accOwner_eq_of_dirty01 (b : Slots c metas signers ix pid) (nd : ∀ k, b.nonDup k = true)
    {i : Fin 7} (hiN : i.val ∉ [0, 1]) {s : SvmState} {dirty : List (Fin 7)}
    (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty)) (sub : ∀ n ∈ dirty, n ∈ [0, 1]) :
    accOwner s (b.slotPtr i.val) = (b.acct i).owner := by
  have hiInfo := b.slot_info (nd i)
  have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
    dirty01_preserves_tokSlot b nd hiN pre sub x (Or.inl hx)).trans hiInfo.2.2.2.2.1
theorem deposit_slots_frame (b : Slots c metas signers ix pid)
    {t post : SvmState}
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [3, 5] x → t.mem x = b.sPre.mem x)
    {dirty : List (Fin 7)} (tail : MemStackOr t post (TxCommitFrame.dirtyData b dirty))
    (sub : ∀ n ∈ dirty, n ∈ [0, 1]) : FrameSlots b 3 5 b.sPre post := by
  have writes : MemStackOr t post (TxCommitFrame.dirtyData b [0, 1]) :=
    tail.weaken fun _ ⟨i, hi, hn, hx⟩ => ⟨i, List.map_subset (f := Fin.val) sub hi, hn, hx⟩
  intro x hx h
  exact (writes x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hx),
    (not_or.mp h).1⟩)).trans (hFr x hx (not_or.mp h).2)
theorem withdraw_slots_frame (b : Slots c metas signers ix pid) {src dst : Fin 7} {s post : SvmState}
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → post.mem x = s.mem x)
    {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty))
    (sub : ∀ n ∈ dirty, n ∈ [0, 1]) : FrameSlots b src dst b.sPre post := fun x hx h =>
  (hFr x hx (not_or.mp h).2).trans ((pre.weaken fun _ ⟨i, hi, hn, hp⟩ =>
    ⟨i, List.map_subset (f := Fin.val) sub hi, hn, hp⟩) x
    (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hx),
      (not_or.mp h).1⟩))
theorem xfer_slots_keeps_state {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {src dst i : Fin 7} {s t : SvmState}
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s.mem x)
    (d : StateSlot b i codec.size) (hs : i ≠ src) (ht : i ≠ dst) :
    codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) :=
  codec.read_local d.span (clean_of_dirtySlots2 nd hFr
    (FrameAuto.slot_data_span (nd i) (Nat.le_trans d.fits (Nat.le_add_right _ _))) hs ht)

theorem pda_from_dex_key {b : Slots c metas signers ix pid} {s : SvmState} {dirty : List (Fin 7)}
    (nd : b.nonDup 0 = true) (frame : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty))
    {src : Fin 7} {bump : UInt8}
    (hpda : b.key src ∉ signers → pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s (b.slotPtr 0)) bump)
        (pubkeyToBytes pid) = pubkeyToBytes (b.key src)) : b.key src ∉ signers → ∃ bump : UInt8,
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) = pubkeyToBytes (b.key src) :=
  fun hn => ⟨bump, (b.slot_hdr_info_of_unchanged nd (b.hdr_unchanged_of_inDirtyDataSlots frame nd)).1 ▸ hpda hn⟩
abbrev legLayout := ArrayLayout.ofTypedStructArray portfolioLayout (by decide)
theorem legLens : StructArrayLens legLayout Leg.read :=
  StructArrayLens.ofStruct legLayout Leg.size (by decide) (by decide) Leg.read_congr
abbrev SameLegs (b : Slots c metas signers ix pid) (s t : SvmState) := ∀ j, j < legLayout.cap →
  Leg.read t (legLayout.elemPtr (b.dataPtr 1) j) = Leg.read s (legLayout.elemPtr (b.dataPtr 1) j)
theorem legs_of_clean {b : Slots c metas signers ix pid} {s t : SvmState} {dirty : List (Fin 7)}
    (nd : b.nonDup 1 = true) (fit : legLayout.totalSize ≤ (b.acct 1).data.size)
    (frame : MemStackOr s t (TxCommitFrame.dirtyData b dirty)) (clean : 1 ∉ dirty := by decide) : SameLegs b s t := by
  have span := FrameAuto.slot_data_span (w := legLayout.totalSizeU64) nd (by
    rw [legLayout.totalSizeU64_toNat]
    omega)
  exact fun j hj => legLens.readElem_eq_of_accMemUnchanged (FrameAuto.slot_spanValid span nd) hj
    (fun x hx => AgaveAuto.cleanSlot_unchanged frame span nd clean x
      (legLayout.elemSpan_sub_totalSpan (FrameAuto.slot_spanValid span nd) hj hx))
theorem legs_of_slots_transfer {b : Slots c metas signers ix pid} {s t : SvmState} {src dst : Fin 7}
    (nd : ∀ i, b.nonDup i = true) (fit : legLayout.totalSize ≤ (b.acct 1).data.size)
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s.mem x)
    (hs : (1 : Fin 7) ≠ src := by decide) (hd : (1 : Fin 7) ≠ dst := by decide) : SameLegs b s t := by
  have span := FrameAuto.slot_data_span (w := legLayout.totalSizeU64) (nd 1) (by
    rw [legLayout.totalSizeU64_toNat]
    omega)
  have valid := FrameAuto.slot_spanValid span (nd 1)
  exact fun j hj => legLens.readElem_eq_of_accMemUnchanged valid hj fun x hx =>
    clean_of_dirtySlots2 nd hFr span hs hd x (legLayout.elemSpan_sub_totalSpan valid hj hx)
theorem commit_legs {b : Slots c metas signers ix pid} {post : SvmState}
    (rd : TxCommitFrame.SlotReadback b post 1) (fit : legLayout.totalSize ≤ (b.acct 1).data.size)
    (same : SameLegs b b.sPre post) : ∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧
      ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a.data j = portfolioLayout.readSlotBytes (b.acct 1).data j := by
  refine ⟨_, rd.lookup, fun j hj => ?_⟩
  have pre := StructArrayLens.readElem_serializeTx_codec (L := legLayout) (svm_codec Leg) b
    rd.writable.1 fit (by decide) hj
  exact ((rd.readArray portfolioLayout fit).2 j hj).trans ((same j hj).trans pre)

private theorem signedWithdraw_tok22_core {α : Type} (codec : TypedStructCodec α) {sl : TransferSlots}
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    (hTok22 : b.key 6 = splToken2022ProgId) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {s2 post : SvmState} {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (hs1 : sl.vault ≠ sl.counterparty) (hs2 : sl.mint ≠ sl.vault) (hs3 : sl.mint ≠ sl.counterparty)
    (hvN : sl.vault.val ∉ [0, 1]) (hcN : sl.counterparty.val ∉ [0, 1])
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges s2)
    (fw : MemStackOr b.sPre s2 (TxCommitFrame.dirtyData b [1, 0]))
    (hd : Dex.read s2 (b.dataPtr 0) = du (Dex.read b.sPre (b.dataPtr 0)))
    (ha : codec.read s2 (b.dataPtr 1) = au (codec.read b.sPre (b.dataPtr 1)))
    (hCon : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0))))
    (hXfer : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr sl.vault.val)
      (b.slotPtr sl.mint.val) (b.slotPtr sl.counterparty.val) (b.slotPtr sl.vault.val)
      amount (Dex.read s2 (b.dataPtr 0)).decimals TAG_DEX_VAULT
      (AccountView.keyPtr (b.slotPtr 0)) (Dex.read s2 (b.dataPtr 0)).vaultBump s2 = .ok () post) :
    (b.key sl.vault ∉ signers → ∃ bump : UInt8,
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
        pubkeyToBytes (b.key sl.vault)) ∧
    VaultResult codec b sl.vault sl.counterparty sl.mint amount du au hCpi post ∧
    FrameSlots b sl.vault sl.counterparty b.sPre post ∧
    (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [sl.vault.val, sl.counterparty.val] x →
      post.mem x = s2.mem x) := by
  obtain ⟨_, hCpiS, hCalS, hPrivS, hSpLo, hSpHi⟩ := signer
  have hInfo0 := b.slot_info (nd 0)
  have h0v : (0 : Fin 7).val = 0 := rfl
  rw [h0v] at hInfo0
  have hKey0 := keyPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  have hTokS : accKey _ (b.slotPtr 6) = splToken2022ProgId :=
    (b.slot_hdr_info_of_unchanged (nd 6) (b.hdr_unchanged_of_inDirtyDataSlots fw (nd 6))).1.trans hTok22
  obtain ⟨_, _, _, hFr, hKeep, hGuard, hpda⟩ := tokenTransferCheckedSigned_tok22_frame b nd (src := sl.vault)
    (dst := sl.counterparty) (mint := sl.mint) (auth := sl.vault) hs1 hs2 hs3 (Or.inl rfl) hPol hNe22 fw
    hCpiS hCalS hPrivS hSpLo hSpHi (by omega) (by omega) hTokS hXfer
  have postD := xfer_slots_keeps_state (svm_codec Dex) nd hFr d (fun eq => hvN (by simp [← eq]))
    (fun eq => hcN (by simp [← eq]))
  have postA := xfer_slots_keeps_state codec nd hFr a (fun eq => hvN (by simp [← eq]))
    (fun eq => hcN (by simp [← eq]))
  dsimp only [Fin.val_zero, Fin.val_one] at postD postA
  have frSlots := withdraw_slots_frame b hFr fw (by decide)
  have not01 (i : Fin 7) (hi : i = sl.vault ∨ i = sl.counterparty) : i.val ∉ [0, 1] := by
    rcases hi with rfl | rfl
    · exact hvN
    · exact hcN
  have hKeepPost : ∀ i : Fin 7, i = sl.vault ∨ i = sl.counterparty → (b.acct i).owner ≠ splToken2022ProgId →
      ∀ x : Ptr, (inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x ∨
        inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) →
      post.mem x = b.sPre.mem x := fun i hi hNot22 x hx =>
    (hKeep i (by rwa [accOwner_eq_of_dirty01 b nd (not01 i hi) fw (by decide)]) x hx).trans
      (dirty01_preserves_tokSlot b nd (not01 i hi) fw (by decide) x hx)
  have hGuardPost : Token2022RuntimeGuard pid hCpi →
      ∀ i : Fin 7, i = sl.vault ∨ i = sl.counterparty → (b.acct i).owner = splToken2022ProgId →
      accOwner post (b.slotPtr i.val) ≠ pid := fun hG i hi hOwn22 =>
    hGuard hG i hi (by rwa [accOwner_eq_of_dirty01 b nd (not01 i hi) fw (by decide)])
  exact ⟨pda_from_dex_key (nd 0) fw hpda,
    finalizeTok22 codec b nd d a hTok22 hNe22 hvN hcN frSlots hKeepPost hGuardPost
      (postD.trans hd) (postA.trans ha) hCon,
    frSlots, hFr⟩

theorem marketWithdraw_tok22_res {sl : TransferSlots}
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 Market.size)
    (hTok22 : b.key 6 = splToken2022ProgId) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {s1 s2 post : SvmState} {amount : UInt64} {du : Dex → Dex} {mu : Market → Market}
    (hs1 : sl.vault ≠ sl.counterparty) (hs2 : sl.mint ≠ sl.vault) (hs3 : sl.mint ≠ sl.counterparty)
    (hvN : sl.vault.val ∉ [0, 1]) (hcN : sl.counterparty.val ∉ [0, 1])
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges s2)
    (fwCpi : MemStackOr (b.sPreCpi hCpi) s2 (TxCommitFrame.dirtyData b [1, 0]))
    (fw : MemStackOr b.sPre s2 (TxCommitFrame.dirtyData b [1, 0]))
    (midD : Dex.read s1 (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0))
    (midM : Market.read s2 (b.dataPtr 1) = Market.read s1 (b.dataPtr 1))
    (hd2 : Dex.read s2 (b.dataPtr 0) = du (Dex.read s1 (b.dataPtr 0)))
    (hm1 : Market.read s1 (b.dataPtr 1) = mu (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)))
    (hCon : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0))))
    (hXfer : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr sl.vault.val)
      (b.slotPtr sl.mint.val) (b.slotPtr sl.counterparty.val) (b.slotPtr sl.vault.val)
      amount (Dex.read s2 (b.dataPtr 0)).decimals TAG_DEX_VAULT
      (AccountView.keyPtr (b.slotPtr 0)) (Dex.read s2 (b.dataPtr 0)).vaultBump s2 = .ok () post) :
    (b.key sl.vault ∉ signers → ∃ bump : UInt8,
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
        pubkeyToBytes (b.key sl.vault)) ∧
    VaultResult (svm_codec Market) b sl.vault sl.counterparty sl.mint amount du mu hCpi post := by
  have _ := fwCpi
  obtain ⟨hpda, res, _, _⟩ := signedWithdraw_tok22_core (svm_codec Market) b nd d a hTok22 hPol hNe22
    hs1 hs2 hs3 hvN hcN signer fw (hd2.trans (congrArg du midD))
    (midM.trans (hm1.trans (congrArg mu (readCpi Market.read b (b.dataPtr 1))))) hCon hXfer
  exact ⟨hpda, res⟩

theorem deposit_tok22_common {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    (hTok22 : b.key 6 = splToken2022ProgId) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {t post : SvmState} {amount : UInt64} {du : Dex → Dex} {au : α → α} {dirty : List (Fin 7)}
    (hXfer : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4)
      (b.slotPtr 5) (b.slotPtr 2) amount (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)).decimals
      (b.sPreCpi hCpi) = .ok () t)
    (fwrites : MemStackOr t post (TxCommitFrame.dirtyData b dirty)) (sub : ∀ n ∈ dirty, n ∈ [0, 1])
    (hd : Dex.read post (b.dataPtr 0) = du (Dex.read t (b.dataPtr 0)))
    (ha : codec.read post (b.dataPtr 1) = au (codec.read t (b.dataPtr 1)))
    (hCon : Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) →
      Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0)))) :
    FrameSlots b 3 5 b.sPre post ∧
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [3, 5] x → t.mem x = (b.sPreCpi hCpi).mem x) ∧
    Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) ∧
    codec.read t (b.dataPtr 1) = codec.read b.sPre (b.dataPtr 1) ∧
    VaultResult codec b 3 5 4 amount du au hCpi post := by
  have hPreCpi : MemStackOr b.sPre (b.sPreCpi hCpi) (TxCommitFrame.dirtyData b []) :=
    fun x _ => congrFun (b.sPreCpi_mem hCpi) x
  have hTok22S : accKey (b.sPreCpi hCpi) (b.slotPtr 6) = splToken2022ProgId :=
    (keyAt b 6 (nd 6)).trans hTok22
  have hSpLoCpi : 376 ≤ (b.sPreCpi hCpi).stackSp.toNat := by
    rw [show (b.sPreCpi hCpi).stackSp = STACK_MEM_HI from (serializeTx_resets_runtime c metas signers ix pid).1]
    decide
  obtain ⟨_, _, _, hFr, hKeep, hGuard⟩ := tokenTransferChecked_tok22_frame b nd (src := 3) (dst := 5)
    (mint := 4) (auth := 2) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩) hPol hNe22
    hPreCpi rfl (serializeTx_resets_runtime c metas signers ix pid).2.2.2.2
    hSpLoCpi (by
      rw [show (b.sPreCpi hCpi).stackSp = STACK_MEM_HI from
        (serializeTx_resets_runtime c metas signers ix pid).1]
      exact Nat.le_refl _) hTok22S hXfer
  have frSlots := deposit_slots_frame b (fun x hx hn => (hFr x hx hn).trans (congrFun (b.sPreCpi_mem hCpi) x))
    fwrites sub
  have preD : Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
    (xfer_slots_keeps_state (svm_codec Dex) nd hFr d (by decide) (by decide)).trans (readCpi Dex.read b _)
  have preA : codec.read t (b.dataPtr 1) = codec.read b.sPre (b.dataPtr 1) :=
    (xfer_slots_keeps_state codec nd hFr a (by decide) (by decide)).trans
      (codec.read_local a.span fun x _ => congrFun (b.sPreCpi_mem hCpi) x)
  have hKeepPost : ∀ i : Fin 7, i = 3 ∨ i = 5 → (b.acct i).owner ≠ splToken2022ProgId →
      ∀ x : Ptr, (inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x ∨
        inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) →
      post.mem x = b.sPre.mem x := fun i hi hNot22 x hx => by
    have hiN : i.val ∉ [0, 1] := by
      rcases hi with rfl | rfl
      all_goals decide
    have hPost := dirty01_preserves_tokSlot b nd hiN fwrites sub x hx
    have hPreOwn : accOwner (b.sPreCpi hCpi) (b.slotPtr i.val) ≠ splToken2022ProgId := by
      rw [accOwner_eq_of_dirty01 b nd hiN hPreCpi (by simp)]
      exact hNot22
    exact hPost.trans ((hKeep i hPreOwn x hx).trans (congrFun (b.sPreCpi_mem hCpi) x))
  have hGuardPost : Token2022RuntimeGuard pid hCpi →
      ∀ i : Fin 7, i = 3 ∨ i = 5 → (b.acct i).owner = splToken2022ProgId →
      accOwner post (b.slotPtr i.val) ≠ pid := fun hG i hi hOwn22 => by
    have hiN : i.val ∉ [0, 1] := by
      rcases hi with rfl | rfl
      all_goals decide
    have hInfo := b.slot_info (nd i)
    have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
    have hPostOwn : accOwner post (b.slotPtr i.val) = accOwner t (b.slotPtr i.val) :=
      readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        dirty01_preserves_tokSlot b nd hiN fwrites sub x (Or.inl hx)
    have hPreOwn : accOwner (b.sPreCpi hCpi) (b.slotPtr i.val) = splToken2022ProgId := by
      rw [accOwner_eq_of_dirty01 b nd hiN hPreCpi (by simp)]
      exact hOwn22
    rw [hPostOwn]
    exact hGuard hG i hi hPreOwn
  refine ⟨frSlots, hFr, preD, preA, finalizeTok22 codec b nd d a hTok22 hNe22 (by decide) (by decide) frSlots
    hKeepPost hGuardPost (hd.trans (congrArg du preD)) (ha.trans (congrArg au preA)) (hCon preD)⟩

theorem withdrawCollateral_tok22_res
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 PortfolioHeader.size)
    (hTok22 : b.key 6 = splToken2022ProgId) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {s3 s4 post : SvmState} {amount : UInt64} {du : Dex → Dex} {pu : PortfolioHeader → PortfolioHeader}
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges s4)
    (fw : MemStackOr b.sPre s4 (TxCommitFrame.dirtyData b [1, 0]))
    (preD : Dex.read s3 (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0))
    (preP : PortfolioHeader.read s3 (b.dataPtr 1) = PortfolioHeader.read b.sPre (b.dataPtr 1))
    (midP : PortfolioHeader.read s4 (b.dataPtr 1) = pu (PortfolioHeader.read s3 (b.dataPtr 1)))
    (hd4 : Dex.read s4 (b.dataPtr 0) = du (Dex.read s3 (b.dataPtr 0)))
    (hCon : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0))))
    (fit : legLayout.totalSize ≤ (b.acct 1).data.size)
    (hLegsPre : SameLegs b b.sPre s4)
    (hXfer : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4)
      (b.slotPtr 3) (b.slotPtr 5) amount (Dex.read s4 (b.dataPtr 0)).decimals TAG_DEX_VAULT
      (AccountView.keyPtr (b.slotPtr 0)) (Dex.read s4 (b.dataPtr 0)).vaultBump s4 = .ok () post) :
    (b.key 5 ∉ signers → ∃ bump : UInt8,
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
        pubkeyToBytes (b.key 5)) ∧
    VaultResult (svm_codec PortfolioHeader) b 5 3 4 amount du pu hCpi post ∧
    (∃ a', (commitTx c metas signers post).accts (b.key 1) = some a' ∧
      ∀ j : Nat, j < 8 →
        portfolioLayout.readSlotBytes a'.data j = portfolioLayout.readSlotBytes (b.acct 1).data j) := by
  obtain ⟨hpda, res, frSlots, hFr⟩ := signedWithdraw_tok22_core (svm_codec PortfolioHeader)
    (sl := vaultSlots) b nd d a hTok22 hPol hNe22 (by decide) (by decide) (by decide) (by decide) (by decide)
    signer fw (hd4.trans (congrArg du preD)) (by
      change PortfolioHeader.read s4 (b.dataPtr 1) = pu (PortfolioHeader.read b.sPre (b.dataPtr 1))
      rw [midP, preP]) hCon hXfer
  exact ⟨hpda, res, commit_legs (core_readback_slots b nd frSlots (by decide) (by decide) a.writable) fit
    fun j hj => (legs_of_slots_transfer nd fit hFr (by decide) (by decide) j hj).trans (hLegsPre j hj)⟩

/-- Parametric Token-2022 transfer run witness parameterized by the pre-transfer `dirty` slot set. -/
structure Token2022TransferRunDirty (dirty : List (Fin 7))
    (b : Slots c metas signers ix pid) (src dst mint : Fin 7)
    (amount : UInt64) (h : VerifyCpiHandler) (post : SvmState) where
  before : SvmState
  after : SvmState
  ixPtr : UInt64
  infosPtr : UInt64
  infosLen : UInt64
  seedsPtr : UInt64
  seedsLen : UInt64
  inv : CpiInvocation
  propMem : UInt64 → UInt8
  srcInfo : CpiAccountInfo
  mintInfo : CpiAccountInfo
  dstInfo : CpiAccountInfo
  authInfo : CpiAccountInfo
  handler : before.cpiHandler = h
  decode : inv = decodeCpiInvocation before.mem ixPtr infosPtr infosLen seedsPtr seedsLen
    before.callerProgramId before.txDataAllocated before.callerSlotPrivileges
    before.slot before.epochStartTimestamp before.epoch before.leaderScheduleEpoch
    before.unixTimestamp before.rent before.callerSlotOrigDataLens
  syscall : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen before = .ok 0 after
  infos : inv.infos = [srcInfo, mintInfo, dstInfo, authInfo]
  token2022 : isToken2022Inv before.mem inv
  opcode : before.mem inv.dataPtr = 12
  amountEncoded : memReadU64 before.mem (inv.dataPtr + 1) = amount
  call : h before.mem inv = (0, propMem)
  source : Token2022AccountReadback b src mint before.mem propMem srcInfo post
  destination : Token2022AccountReadback b dst mint before.mem propMem dstInfo post
  destinationDelegate : ∀ a', (commitTx c metas signers post).accts (b.key dst) = some a' →
    a'.splDelegateOpt = (b.acct dst).splDelegateOpt
  frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (TxCommitFrame.dirtyData b dirty x ∨
      CollateralTransferFootprint splToken2022ProgId (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    post.mem x = b.sPre.mem x

private theorem transferPatches_in_footprint {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo} {p : Token2022Cpi.Patch}
    (hp : p ∈ Token2022Cpi.transferPatches mem inv src mint dst auth) {x : Ptr}
    (hIn : inSpanNat p.base p.size x) :
    inSpan (src.dataPtr + 64) 8 x ∨ inSpan (dst.dataPtr + 64) 8 x ∨
    inSpan (src.dataPtr + 72) 36 x ∨ inSpan (src.dataPtr + 121) 8 x := by
  unfold Token2022Cpi.transferPatches at hp
  dsimp only at hp
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (rfl | rfl) | hEx
  · exact Or.inl hIn
  · exact Or.inr (Or.inl hIn)
  · split at hEx
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hEx
      rcases hEx with rfl | hZ
      · exact Or.inr (Or.inr (Or.inr hIn))
      · split at hZ
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
          subst hZ
          exact Or.inr (Or.inr (Or.inl hIn))
        · simp at hZ
    · simp at hEx

private noncomputable def token2022TransferRunDirty_of_mirror
    {dirty : List (Fin 7)}
    (hp : CpiPolicyAgaveToken2022 pid hCpi)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7}
    (hTok : b.key 6 = splToken2022ProgId)
    (srcSize : (b.acct src).data.size = 165) (dstSize : (b.acct dst).data.size = 165)
    (srcOwner : (b.acct src).owner = splToken2022ProgId)
    (dstOwner : (b.acct dst).owner = splToken2022ProgId)
    (srcMint : (b.acct src).splMint = b.key mint) (dstMint : (b.acct dst).splMint = b.key mint)
    (srcWrite : metaIsWritable metas (b.key src) = true)
    (dstWrite : metaIsWritable metas (b.key dst) = true)
    {a signersPtr : Ptr} {amount : UInt64} {dec : UInt8} {s0 sA post : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    (hClean : ∀ i : Fin 7, i = src ∨ i = dst → ∀ x : Ptr,
      inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x →
      s0.mem x = b.sPre.mem x)
    (hHand0 : s0.cpiHandler = hCpi) (hAH : sA.cpiHandler = s0.cpiHandler)
    (hAC : sA.callerProgramId = s0.callerProgramId)
    (hAPriv : sA.callerSlotPrivileges = s0.callerSlotPrivileges)
    (hASp : sA.stackSp = a) (hALo : 344 ≤ a.toNat) (hAHi : a.toNat ≤ STACK_MEM_HI.toNat)
    (hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hA0 : sA.readU64 a = b.slotPtr src.val) (hA1 : sA.readU64 (a + 8) = b.slotPtr mint.val)
    (hA2 : sA.readU64 (a + 16) = b.slotPtr dst.val) (hA3 : sA.readU64 (a + 24) = b.slotPtr auth.val)
    (hExec : mirrorExecTransferChecked (b.slotPtr 6) a amount dec signersPtr sA = .ok () post) :
    Token2022TransferRunDirty dirty b src dst mint amount hCpi post := by
  classical
  apply Classical.choice
  as_aux_lemma =>
    have hTok22 : accKey s0 (b.slotPtr 6) = splToken2022ProgId :=
      (b.slot_hdr_info_of_unchanged (nd 6) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd 6))).1.trans hTok
    have p := mirrorExecTransferChecked_prep b nd hHand0 hAH hAC hAPriv hASp hALo hAHi
      hAbvA hA0 hA1 hA2 hA3 hTok22 hExec
    obtain ⟨buf, sPrep, proposedMem, inv, hInvEq, _, _, _, _, hPrepAbv,
      _, hPrepHand, _, _, hSys, _, hHandCall,
      _, _, _, hMemPost, _, _, _, hInvInfos, _, _, h22, hop, hamount⟩ := p
    have infoOf (i : Fin 7) := b.slot_info (nd i)
    have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (nd i) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd i))
    have canonical := cpiPolicyAgaveToken2022_agree hp _ _ _ h22 hHandCall
    obtain ⟨si, mi, di, ai, infos, checks, proposed, funded, room, debit, credit,
      patchFrame, metadata, calleePrefix⟩ := token2022_transferChecked_effect h22 hop canonical
    clear funded room debit credit
    rw [hInvInfos] at infos
    simp only [List.cons.injEq, and_true] at infos
    obtain ⟨rfl, rfl, rfl, rfl⟩ := infos
    have fields := checks
    simp only [Token2022Cpi.transferChecks, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fields
    have separated := fields.1.2.2.2
    simp only [and_assoc] at fields
    obtain ⟨_, _, _, _, _, _, _, w0, w2, _, ownS, ownD, lenS, lenD, stS, stD, rest⟩ := fields
    clear rest
    change Token2022Cpi.apart (b.dataPtr src.val) 165 (b.dataPtr dst.val) 165 at separated
    have sizeOf (i : Fin 7) (hi : i = src ∨ i = dst) : (b.acct i).data.size = 165 :=
      hi.elim (· ▸ srcSize) (· ▸ dstSize)
    have ownerOf (i : Fin 7) (hi : i = src ∨ i = dst) : (b.acct i).owner = splToken2022ProgId :=
      hi.elim (· ▸ srcOwner) (· ▸ dstOwner)
    have mintOf (i : Fin 7) (hi : i = src ∨ i = dst) : (b.acct i).splMint = b.key mint :=
      hi.elim (· ▸ srcMint) (· ▸ dstMint)
    have dp0 (i : Fin 7) : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := by
      have hi := infoOf i
      have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      exact dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
    have dpOff (i : Fin 7) (k : Nat) (hk : k ≤ 165) :
        (b.dataPtr i.val + UInt64.ofNat k).toNat = (b.slotPtr i.val).toNat + 88 + k := by
      have hi := infoOf i
      have hd := dp0 i
      have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      rw [u64_add_ofNat_toNat_noWrap (by omega), hd]
    have dpC (i : Fin 7) (c : UInt64) (hc : c.toNat ≤ 165) :
        (b.dataPtr i.val + c).toNat = (b.slotPtr i.val).toNat + 88 + c.toNat := by
      simpa only [UInt64.ofNat_toNat] using dpOff i c.toNat hc
    have beforeData (i : Fin 7) (hi : i = src ∨ i = dst) (x : Ptr)
        (hx : inSpanNat (b.dataPtr i.val) 165 x) : sPrep.mem x = b.sPre.mem x := by
      have bounds := infoOf i
      have hd := dp0 i
      have h80 := ptr_add (b := b.slotPtr i.val) ABI.accDataLenOffset 80 (by omega)
      unfold inSpanNat at hx
      exact (hPrepAbv x (by omega)).trans (hClean i hi x ⟨by omega, by
        rw [sizeOf i hi]
        omega⟩)
    have preBytes (i : Fin 7) (hi : i = src ∨ i = dst) (k : Nat) (hk : k < 165) :
        byteArrayRead (b.acct i).data k = sPrep.mem (b.dataPtr i.val + UInt64.ofNat k) := by
      have kp := dpOff i k (by omega)
      have hd := dp0 i
      have fit : k < (b.acct i).data.size := by
        rw [sizeOf i hi]
        exact hk
      have equal := (ConstructiveChainAuto.slotFacts b i.isLt (nd i)).data k fit
      change b.sPre.mem (b.dataPtr i.val + UInt64.ofNat k) = _ at equal
      exact equal.symm.trans (beforeData i hi _ ⟨by omega, by omega⟩).symm
    have propFrame (x : Ptr) (hx : ¬ Token2022TransferFootprint (b.slotPtr src.val) (b.slotPtr dst.val) x) :
        proposedMem x = sPrep.mem x :=
      patchFrame x fun _ member hIn => hx (transferPatches_in_footprint member hIn)
    have stableTail (i : Fin 7) (hi : i = src ∨ i = dst) (x : Ptr)
        (hx : inSpan (b.dataPtr i.val + 108) 1 x ∨ (i = dst ∧ inSpan (b.dataPtr i.val + 72) 4 x)) :
        proposedMem x = sPrep.mem x := by
      refine propFrame x ?_
      have hN : (1 : UInt64).toNat = 1 ∧ (4 : UInt64).toNat = 4 ∧ (8 : UInt64).toNat = 8 ∧
          (36 : UInt64).toNat = 36 ∧ (64 : UInt64).toNat = 64 ∧ (72 : UInt64).toNat = 72 ∧
          (108 : UInt64).toNat = 108 ∧ (121 : UInt64).toNat = 121 := by decide
      have s0 := dp0 src
      have s64 := dpC src 64 (by decide)
      have s72 := dpC src 72 (by decide)
      have s121 := dpC src 121 (by decide)
      have d0 := dp0 dst
      have d64 := dpC dst 64 (by decide)
      have i0 := dp0 i
      have i72 := dpC i 72 (by decide)
      have i108 := dpC i 108 (by decide)
      unfold Token2022Cpi.apart at separated
      change ¬ (inSpan (b.dataPtr src.val + 64) 8 x ∨ inSpan (b.dataPtr dst.val + 64) 8 x ∨
        inSpan (b.dataPtr src.val + 72) 36 x ∨ inSpan (b.dataPtr src.val + 121) 8 x)
      unfold inSpan at *
      change (_ ≤ _ ∧ _ < _ + 1) ∨ (i = dst ∧ (_ ≤ _ ∧ _ < _ + 4)) at hx
      rcases hx with hx | ⟨rfl, hx⟩
      · rcases hi with rfl | rfl
        all_goals omega
      · omega
    have memberOf (i : Fin 7) (hi : i = src ∨ i = dst) :
        tcInfo sA (if i = src then buf + 104 else buf + 216) (b.slotPtr i.val) ∈ inv.infos := by
      rw [hInvInfos]
      rcases hi with rfl | ht
      · simp
      · subst i
        by_cases he : dst = src
        · simp [he]
        · simp only [he, ↓reduceIte, List.mem_cons, or_true, true_or]
    have postData (i : Fin 7) (hi : i = src ∨ i = dst) (x : Ptr)
        (hx : inSpanNat (b.dataPtr i.val) 165 x) : post.mem x = proposedMem x := by
      have hd := dp0 i
      have wr : cpiMetaAllowsWrite sPrep.mem inv (tcInfo sA (if i = src then buf + 104 else buf + 216)
          (b.slotPtr i.val)) = true := by
        rcases hi with rfl | ht
        · simpa only [↓reduceIte] using cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ w0
        · subst i
          by_cases he : dst = src
          · simpa only [he, ↓reduceIte] using cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ w0
          · simpa only [he, ↓reduceIte] using cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ w2
      have own : memEq32 sPrep.mem (AccountView.ownerPtr (b.slotPtr i.val)) inv.progKeyPtr = true :=
        hi.elim (· ▸ ownS) (· ▸ ownD)
      have len : (tcInfo sA (if i = src then buf + 104 else buf + 216) (b.slotPtr i.val)).dataLen = 165 :=
        hi.elim (· ▸ lenS) (· ▸ lenD)
      have allowed := cpiAddrWritable_of_owned_data sPrep.mem proposedMem inv _ x (memberOf i hi) wr own
        (by
          rw [len]
          decide)
        (by
          rw [len]
          decide) (by
          rw [len, UInt64.lt_iff_toNat_lt]
          change (x - b.dataPtr i.val).toNat < 165
          rw [u64_sub_toNat_noWrap hx.1]
          have := hx.1
          have := hx.2
          omega)
      rw [hMemPost x, cpiAddrWritable_mono_mode _ _ _ _ _ allowed]
      rfl
    have metadataPost (i : Fin 7) (hi : i = src ∨ i = dst) :
        accOwner post (b.slotPtr i.val) = (b.acct i).owner ∧
        post.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165 := by
      have bounds := infoOf i
      have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
      have h80 := ptr_add (b := b.slotPtr i.val) ABI.accDataLenOffset 80 (by omega)
      have md := metadata _ (memberOf i hi)
      have keep {x : Ptr} (low : ACC_MEM_LO.toNat ≤ x.toNat) (hm : proposedMem x = sPrep.mem x) :
          post.mem x = s0.mem x := by
        rw [hMemPost x, hm, ite_self]
        exact hPrepAbv x low
      have addr : b.slotPtr i.val + ABI.accLamportsOffset + 8 = b.slotPtr i.val + ABI.accDataLenOffset := by
        rw [u64_add_assoc]
        rfl
      refine ⟨(readPubkey_eq_of_memEqRange (by omega)
        fun x (hx : inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x) =>
          keep (Nat.le_trans bounds.1 (Nat.le_trans (by omega) hx.1)) (md.1 x hx)).trans (hdr i).2.1, ?_⟩
      rw [readU64_eq_of_memEqRange (by omega) fun x hx =>
        keep (Nat.le_trans bounds.1 (Nat.le_trans (by omega) hx.1)) (md.2.2 x (addr.symm ▸ hx)),
        (hdr i).2.2.1, sizeOf i hi]
      rfl
    have readback (i : Fin 7) (hi : i = src ∨ i = dst) :
        Token2022AccountReadback b i mint sPrep.mem proposedMem
          (tcInfo sA (if i = src then buf + 104 else buf + 216) (b.slotPtr i.val)) post ∧
        (i = dst → ∀ a', (commitTx c metas signers post).accts (b.key i) = some a' →
          a'.splDelegateOpt = (b.acct i).splDelegateOpt) := by
      have sz := sizeOf i hi
      have hd := dp0 i
      have bounds := infoOf i
      have valid : SpanValid (b.dataPtr i.val) 165 :=
        ⟨Nat.le_trans (by decide) (Nat.le_trans bounds.1 (by omega)), by
          change (b.dataPtr i.val).toNat + 165 < 2 ^ 64
          omega⟩
      have writable : metaIsWritable metas (b.key i) = true := hi.elim (· ▸ srcWrite) (· ▸ dstWrite)
      have rd := TxCommitFrame.readback_of_fields ⟨nd i, writable⟩ (metadataPost i hi).1
        ((congrArg UInt64.toNat (metadataPost i hi).2).trans sz.symm)
      let account := (commitTx c metas signers post).acctOrEmpty (b.key i)
      have bytes (k : Nat) (hk : k < 165) :
          byteArrayRead account.data k = proposedMem (b.dataPtr i.val + UInt64.ofNat k) := by
        have kp := dpOff i k (by omega)
        rw [rd.data_eq, byteArrayRead_readByteArray _ _ _ _ (by omega)]
        exact postData i hi _ ⟨by omega, by omega⟩
      have same (k : Nat) (hk : k < 165)
          (keep : proposedMem (b.dataPtr i.val + UInt64.ofNat k) =
            sPrep.mem (b.dataPtr i.val + UInt64.ofNat k)) :
          byteArrayRead account.data k = byteArrayRead (b.acct i).data k :=
        (bytes k hk).trans (keep.trans (preBytes i hi k hk).symm)
      have fieldPrefix (k : Nat) (hk : k < 64) :
          byteArrayRead account.data k = byteArrayRead (b.acct i).data k := by
        refine same k (by omega) (calleePrefix _ ?_)
        have kp := dpOff i k (by omega)
        have h64 : (64 : UInt64).toNat = 64 := rfl
        change inSpan (b.dataPtr src.val) 64 _ ∨ inSpan (b.dataPtr dst.val) 64 _
        rcases hi with hs | ht
        · subst i
          have hd := dp0 src
          exact Or.inl ⟨by omega, by omega⟩
        · subst i
          have hd := dp0 dst
          exact Or.inr ⟨by omega, by omega⟩
      have stateEq : account.splState = 1 := by
        rw [ChainAcct.splState, bytes 108 (by decide), show UInt64.ofNat 108 = 108 from rfl,
          stableTail i hi _ (Or.inl ⟨Nat.le_refl _, by
            change _ < _ + 1
            omega⟩)]
        exact hi.elim (· ▸ stS) (· ▸ stD)
      have amountPre : memReadU64 sPrep.mem (b.dataPtr i.val + 64) = (b.acct i).splAmount :=
        (memReadU64_eq_readU64 sPrep _).trans
          (rb_u64_of_mem (s := sPrep) (ba := (b.acct i).data)
            (p := b.dataPtr i.val) (sz := 165) (off := 64) (preBytes i hi) valid (by decide)).symm
      have amountPost : account.splAmount = memReadU64 proposedMem (b.dataPtr i.val + 64) :=
        (rb_u64_of_mem (s := { mem := proposedMem }) (ba := account.data)
          (p := b.dataPtr i.val) (sz := 165) (off := 64) bytes valid (by decide)).trans
          (memReadU64_eq_readU64 { mem := proposedMem } _).symm
      have delegateEq (keep : ∀ k : Nat, 72 ≤ k → k < 76 →
          proposedMem (b.dataPtr i.val + UInt64.ofNat k) =
            sPrep.mem (b.dataPtr i.val + UInt64.ofNat k)) :
          account.splDelegateOpt = (b.acct i).splDelegateOpt :=
        byteArrayReadU32_eq_of_bytes fun k hk => same (72 + k) (by omega) (keep (72 + k) (by omega) (by omega))
      have destinationDelegate (eq : i = dst) : account.splDelegateOpt = (b.acct i).splDelegateOpt :=
        delegateEq fun k hlo hhi => by
          have kp := dpOff i k (by omega)
          have p72 := dpC i 72 (by decide)
          have h72 : (72 : UInt64).toNat = 72 := rfl
          exact stableTail i hi _ (Or.inr ⟨eq, by
            change _ ≤ _ ∧ _ < _ + 4
            omega⟩)
      have delegateZero (zero : (b.acct i).splDelegateOpt = 0) : account.splDelegateOpt = 0 := by
        rcases hi with hs | ht
        · subst i
          have preZero : memReadU32 sPrep.mem (b.dataPtr src.val + 72) = 0 :=
            (memReadU32_eq_readU32 sPrep _).trans
              ((rb_u32_of_mem (s := sPrep) (ba := (b.acct src).data)
                (p := b.dataPtr src.val) (sz := 165) (off := 72)
                (preBytes src (Or.inl rfl)) valid (by decide)).symm.trans zero)
          have notDelegated : Token2022Cpi.delegated sPrep.mem
              (tcInfo sA (buf + 104) (b.slotPtr src.val))
              (tcInfo sA (buf + 160) (b.slotPtr mint.val))
              (tcInfo sA (buf + 272) (b.slotPtr auth.val)) = false := by
            change ((!Token2022Cpi.permanentDelegate sPrep.mem
                (tcInfo sA (buf + 160) (b.slotPtr mint.val))
                (tcInfo sA (buf + 272) (b.slotPtr auth.val)) &&
              (memReadU32 sPrep.mem (b.dataPtr src.val + 72) == 1)) &&
              memEq32 sPrep.mem (b.dataPtr src.val + 76) (AccountView.keyPtr (b.slotPtr auth.val))) = false
            rw [preZero, show ((0 : UInt32) == 1) = false from rfl, Bool.and_false, Bool.false_and]
          refine (delegateEq fun k hlo hhi => ?_).trans zero
          rw [proposed]
          apply Token2022Cpi.applyPatches_frame
          intro patch member
          simp only [Token2022Cpi.transferPatches, Token2022Cpi.wordPatch, notDelegated, Bool.false_eq_true, ↓reduceIte,
            List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at member
          have kp := dpOff src k (by omega)
          have h64 : (64 : UInt64).toNat = 64 := rfl
          have s64 := dpC src 64 (by decide)
          have d64 := dpC dst 64 (by decide)
          have d0 := dp0 dst
          have s0 := dp0 src
          unfold Token2022Cpi.apart at separated
          rcases member with rfl | rfl
          · change ¬ ((b.dataPtr src.val + 64).toNat ≤ _ ∧ _ < (b.dataPtr src.val + 64).toNat + 8)
            omega
          · change ¬ ((b.dataPtr dst.val + 64).toNat ≤ _ ∧ _ < (b.dataPtr dst.val + 64).toNat + 8)
            omega
        · exact (destinationDelegate ht).trans zero
      refine ⟨⟨sz, ownerOf i hi, mintOf i hi, amountPre,
        ⟨account, rd.lookup, rd.owner_eq, rd.data_size_eq.trans sz,
          (byteArrayReadPubkey_eq_of_bytes fun k hk => fieldPrefix (0 + k) (by omega)).trans (mintOf i hi),
          byteArrayReadPubkey_eq_of_bytes fun k hk => fieldPrefix (32 + k) (by omega),
          stateEq, delegateZero, amountPost,
          byteArrayReadU32_eq_of_bytes fun k hk => fieldPrefix (0 + k) (by omega)⟩⟩, ?_⟩
      intro eq a' found
      rw [Option.some.inj (found.symm.trans rd.lookup)]
      exact destinationDelegate eq
    have source := (readback src (Or.inl rfl)).1
    have destination := (readback dst (Or.inr rfl)).1
    have source' : Token2022AccountReadback b src mint sPrep.mem proposedMem
        (tcInfo sA (buf + 104) (b.slotPtr src.val)) post := by
      simpa only [↓reduceIte] using source
    have ne : dst ≠ src := by
      intro eq
      rw [eq] at separated
      unfold Token2022Cpi.apart at separated
      omega
    have destination' : Token2022AccountReadback b dst mint sPrep.mem proposedMem
        (tcInfo sA (buf + 216) (b.slotPtr dst.val)) post := by
      simpa only [ne, ↓reduceIte] using destination
    refine ⟨⟨sPrep, post, buf, buf + 104, 4, signersPtr, if signersPtr == 0 then 0 else 1,
      inv, proposedMem, _, _, _, _, hPrepHand, hInvEq, hSys, hInvInfos, h22, hop, hamount, hHandCall,
      source', destination', (readback dst (Or.inr rfl)).2 rfl, ?_⟩⟩
    intro x hx hn
    have outside : ¬ Token2022TransferFootprint (b.slotPtr src.val) (b.slotPtr dst.val) x := by
      intro h
      apply hn
      exact Or.inr h
    have eq := propFrame x outside
    rw [hMemPost x, eq, ite_self]
    exact (hPrepAbv x hx).trans (pre x (by
      refine not_or.mpr ⟨?_, ?_⟩
      · exact Nat.not_lt.mpr (Nat.le_trans (by decide) hx)
      · exact fun h => hn (Or.inl h)))

/-- Recover a parametric PDA-signed Token-2022 invocation for any `dirty` slot set. -/
noncomputable def token2022TransferRunDirty_of_signed
    {dirty : List (Fin 7)}
    (hp : CpiPolicyAgaveToken2022 pid hCpi)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7}
    (hTok : b.key 6 = splToken2022ProgId)
    (srcSize : (b.acct src).data.size = 165) (dstSize : (b.acct dst).data.size = 165)
    (srcOwner : (b.acct src).owner = splToken2022ProgId)
    (dstOwner : (b.acct dst).owner = splToken2022ProgId)
    (srcMint : (b.acct src).splMint = b.key mint) (dstMint : (b.acct dst).splMint = b.key mint)
    (srcWrite : metaIsWritable metas (b.key src) = true)
    (dstWrite : metaIsWritable metas (b.key dst) = true)
    {amount : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 post : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    (hClean : ∀ i : Fin 7, i = src ∨ i = dst → ∀ x : Ptr,
      inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x →
      s0.mem x = b.sPre.mem x)
    (hHand0 : s0.cpiHandler = hCpi)
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () post) :
    Token2022TransferRunDirty dirty b src dst mint amount hCpi post := by
  classical
  apply Classical.choice
  obtain ⟨a, sA, _, hALo, hAHi, hAH, hAC, hAPriv, hASp, hAbvA, hA0, hA1, hA2, hA3, _, hExec⟩ :=
    signed_prep_sA b hSpLo hSpHi run
  exact ⟨token2022TransferRunDirty_of_mirror hp b nd hTok srcSize dstSize srcOwner dstOwner
    srcMint dstMint srcWrite dstWrite pre hClean hHand0 hAH hAC hAPriv hASp hALo hAHi
    hAbvA hA0 hA1 hA2 hA3 hExec⟩

private theorem dirty01_clean_src_dst {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {src dst : Fin 7} (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1]) {s0 : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [0, 1])) :
    ∀ i : Fin 7, i = src ∨ i = dst → ∀ x : Ptr,
      inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x →
      s0.mem x = b.sPre.mem x := fun i hi x hx =>
  dirty01_preserves_tokSlot b nd (hi.elim (fun h => h ▸ hsrcN) (fun h => h ▸ hdstN)) pre (by decide) x (Or.inr hx)

private noncomputable def Token2022TransferRunDirty.toRun {b : Slots c metas signers ix pid}
    {src dst mint : Fin 7} {amount : UInt64} {hCpi : VerifyCpiHandler} {post : SvmState}
    (r : Token2022TransferRunDirty [0, 1] b src dst mint amount hCpi post) :
    Token2022TransferRun b src dst mint amount hCpi post :=
  ⟨r.before, r.after, r.ixPtr, r.infosPtr, r.infosLen, r.seedsPtr, r.seedsLen,
    r.inv, r.propMem, r.srcInfo, r.mintInfo, r.dstInfo, r.authInfo, r.handler, r.decode,
    r.syscall, r.infos, r.token2022, r.opcode, r.amountEncoded, r.call, r.source, r.destination,
    r.destinationDelegate, r.frame⟩

/-- Recover the actual unsigned Token-2022 invocation and committed caller readbacks. -/
noncomputable def token2022TransferRun_of_unsigned
    (hp : CpiPolicyAgaveToken2022 pid hCpi)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1])
    (hTok : b.key 6 = splToken2022ProgId) (_hNe22 : pid ≠ splToken2022ProgId)
    (srcSize : (b.acct src).data.size = 165) (dstSize : (b.acct dst).data.size = 165)
    (srcOwner : (b.acct src).owner = splToken2022ProgId)
    (dstOwner : (b.acct dst).owner = splToken2022ProgId)
    (srcMint : (b.acct src).splMint = b.key mint) (dstMint : (b.acct dst).splMint = b.key mint)
    (srcWrite : metaIsWritable metas (b.key src) = true)
    (dstWrite : metaIsWritable metas (b.key dst) = true)
    {amount : UInt64} {dec : UInt8} {s0 post : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [0, 1]))
    (hHand0 : s0.cpiHandler = hCpi) (_hCaller : s0.callerProgramId = pubkeyToBytes pid)
    (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 = .ok () post) :
    Token2022TransferRun b src dst mint amount hCpi post := by
  classical
  apply Classical.choice
  obtain ⟨_, _, _, hALo, hAHi, hAH, hAC, hAPriv, hASp, hAbvA, hA0, hA1, hA2, hA3, hExec⟩ :=
    unsigned_prep_sA b hSpLo hSpHi run
  exact ⟨(token2022TransferRunDirty_of_mirror hp b nd hTok srcSize dstSize srcOwner dstOwner
    srcMint dstMint srcWrite dstWrite pre (dirty01_clean_src_dst nd hsrcN hdstN pre)
    hHand0 hAH hAC hAPriv hASp hALo hAHi hAbvA hA0 hA1 hA2 hA3 hExec).toRun⟩

/-- Recover the actual PDA-signed Token-2022 invocation and committed caller readbacks. -/
noncomputable def token2022TransferRun_of_signed
    (hp : CpiPolicyAgaveToken2022 pid hCpi)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1])
    (hTok : b.key 6 = splToken2022ProgId) (_hNe22 : pid ≠ splToken2022ProgId)
    (srcSize : (b.acct src).data.size = 165) (dstSize : (b.acct dst).data.size = 165)
    (srcOwner : (b.acct src).owner = splToken2022ProgId)
    (dstOwner : (b.acct dst).owner = splToken2022ProgId)
    (srcMint : (b.acct src).splMint = b.key mint) (dstMint : (b.acct dst).splMint = b.key mint)
    (srcWrite : metaIsWritable metas (b.key src) = true)
    (dstWrite : metaIsWritable metas (b.key dst) = true)
    {amount : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 post : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [0, 1]))
    (hHand0 : s0.cpiHandler = hCpi) (_hCaller : s0.callerProgramId = pubkeyToBytes pid)
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () post) :
    Token2022TransferRun b src dst mint amount hCpi post :=
  (token2022TransferRunDirty_of_signed hp b nd hTok srcSize dstSize srcOwner dstOwner
    srcMint dstMint srcWrite dstWrite pre (dirty01_clean_src_dst nd hsrcN hdstN pre)
    hHand0 hSpLo hSpHi run).toRun
/-- Compose the actual helper execution with exact Token-2022 committed accounting. -/
theorem tokenTransferChecked_token2022_commit
    (hp : CpiPolicyAgaveToken2022 pid hCpi)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1])
    (hTok : b.key 6 = splToken2022ProgId) (hNe22 : pid ≠ splToken2022ProgId)
    (srcSize : (b.acct src).data.size = 165) (dstSize : (b.acct dst).data.size = 165)
    (srcOwner : (b.acct src).owner = splToken2022ProgId)
    (dstOwner : (b.acct dst).owner = splToken2022ProgId)
    (srcMint : (b.acct src).splMint = b.key mint) (dstMint : (b.acct dst).splMint = b.key mint)
    (srcWrite : metaIsWritable metas (b.key src) = true)
    (dstWrite : metaIsWritable metas (b.key dst) = true)
    {amount : UInt64} {dec : UInt8} {s0 post : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [0, 1]))
    (hHand0 : s0.cpiHandler = hCpi) (hCaller : s0.callerProgramId = pubkeyToBytes pid)
    (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 = .ok () post) :
    CollateralPostGen splToken2022ProgId b src dst mint amount post := by
  exact transferChecked_token2022_commit hp b src dst mint amount post
    (token2022TransferRun_of_unsigned hp b nd hsrcN hdstN hTok hNe22 srcSize dstSize
      srcOwner dstOwner srcMint dstMint srcWrite dstWrite pre hHand0 hCaller hSpLo hSpHi run)

/-- Compose the actual helper execution with exact Token-2022 committed accounting. -/
theorem tokenTransferCheckedSigned_token2022_commit
    (hp : CpiPolicyAgaveToken2022 pid hCpi)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1])
    (hTok : b.key 6 = splToken2022ProgId) (hNe22 : pid ≠ splToken2022ProgId)
    (srcSize : (b.acct src).data.size = 165) (dstSize : (b.acct dst).data.size = 165)
    (srcOwner : (b.acct src).owner = splToken2022ProgId)
    (dstOwner : (b.acct dst).owner = splToken2022ProgId)
    (srcMint : (b.acct src).splMint = b.key mint) (dstMint : (b.acct dst).splMint = b.key mint)
    (srcWrite : metaIsWritable metas (b.key src) = true)
    (dstWrite : metaIsWritable metas (b.key dst) = true)
    {amount : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 post : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [0, 1]))
    (hHand0 : s0.cpiHandler = hCpi) (hCaller : s0.callerProgramId = pubkeyToBytes pid)
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () post) :
    CollateralPostGen splToken2022ProgId b src dst mint amount post := by
  exact transferChecked_token2022_commit hp b src dst mint amount post
    (token2022TransferRun_of_signed hp b nd hsrcN hdstN hTok hNe22 srcSize dstSize
      srcOwner dstOwner srcMint dstMint srcWrite dstWrite pre hHand0 hCaller hSpLo hSpHi run)


end Percolator.Verify.TypedToken2022Vault

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedToken2022Vault."
