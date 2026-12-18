import LeanSVM.Verify.CalleeLinkDepth
import LeanSVM.Verify.CpiCommitAuto
import Percolator.Verify.AbstractCompanionSuite
import Percolator.Verify.AbstractInsuranceSpecsModel
import Percolator.Verify.AbstractVaultSpecsCollateral

/-!
# Linked CPI into the compiled Core program (issue 176)

A successful `linkedCore` call registered to `Core.dispatch` yields a `CoreCpiRun` on the marshalled input.
The opcode and the callee bytes come from caller memory. The proposed writeback preserves bytes outside
the writable infos. `linked_core_withdraw_allowed` needs only the withdrawal contract's own premises.

With distinct keys, account geometry and a nested token handler satisfying `CpiPolicyAgave`,
`linked_core_cash` also proves the insurance or buffer credit or debit and preservation of the market's
fronted insurance and status. Its conclusion concerns the caller's proposed memory. The runtime and
outer commit still have to accept it. Collateral transfers lack this postcondition.
These implications do not guarantee a call can succeed. At nested depth zero the token CPI fails.
-/

namespace Percolator.Verify.PromiseLinkedCoreCpi

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.CalleeLinkDepth
open Percolator Percolator.Core.VaultOps Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractCompanionSuite Percolator.Verify.AbstractInsuranceSpecs

/-- Callee instruction-data pointer of a marshalled CPI. -/
abbrev calleeIx (mem : UInt64 → UInt8) (inv : CpiInvocation) : Ptr :=
  afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8

/-- Callee data pointer of resolved account `i` of a marshalled CPI. -/
abbrev calleeData (mem : UInt64 → UInt8) (inv : CpiInvocation) (i : Nat) : Ptr :=
  AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) i)

/-- Memory component of the depth-indexed linked handler with at least one level of budget. -/
abbrev linkedCore (reg : ProgramRegistry) (d : Nat) (fb : VerifyCpiFullHandler) (stack : List Pubkey)
    (linked : List (List UInt8)) : VerifyCpiHandler :=
  fun m i => (depthCpiFullHandler reg (d + 1) fb stack linked m i).1

/-- The handler the callee `pid` itself calls for its own CPIs: one level less, `pid` pushed on the stack. -/
abbrev nested (reg : ProgramRegistry) (d : Nat) (fb : VerifyCpiFullHandler) (stack : List Pubkey)
    (linked : List (List UInt8)) (pid : Pubkey) (inv : CpiInvocation) : VerifyCpiFullHandler :=
  depthCpiFullHandler reg d fb (pid :: if stack.isEmpty then [bytesToPubkey inv.callerProgramId] else stack) linked

/-- One successful linked CPI into Core: `cs` is exactly the callee state marshalled from the caller's memory
    with nested handler `inner`, `cs'` the state after the compiled `Core.dispatch`, `o` the handler that ran. -/
structure CoreCpiRun (pid : Pubkey) (inner : VerifyCpiFullHandler) (linked : List (List UInt8))
    (mem proposed : UInt64 → UInt8) (inv : CpiInvocation) (cs cs' : SvmState) (o : LiveOp) : Prop where
  marshal : marshalCpiCalleeStateWith pid mem inv (fun m i => (inner m i).1) linked (fun m i => (inner m i).2) =
    some cs
  input : ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen
  run : Core.dispatch ACC_MEM_LO cs = .ok () cs'
  dataBytes : ∀ (resolved : List CpiAccountInfo) (i : Nat) (hi : i < resolved.length) (spec : SerializedAccSpec),
    resolveCpiInfos mem inv = some resolved → (cpiCalleeAccSpecs mem inv)[i]? = some spec → spec.isDup = false →
    ∀ k : Nat, k < (resolved[i]'hi).dataLen.toNat →
      cs.mem (calleeData mem inv i + UInt64.ofNat k) = mem ((resolved[i]'hi).dataPtr + UInt64.ofNat k)
  ixBytes : ∀ k : Nat, k < inv.dataLen.toNat →
    cs.mem (calleeIx mem inv + UInt64.ofNat k) = mem (inv.dataPtr + UInt64.ofNat k)
  opcode : 1 ≤ inv.dataLen.toNat ∧ o.code = mem inv.dataPtr
  handler : o.handler ACC_MEM_LO cs = .ok () cs'
  collateral : o = .withdrawCollateral → CollateralSigner ACC_MEM_LO cs cs'
  insurance : o = .withdrawInsurance → InsuranceSigner ACC_MEM_LO cs cs'
  buffer : o = .withdrawBuffer → BufferSigner ACC_MEM_LO cs cs'
  writeback : proposed = commitCpiCalleeWritable mem inv cs'

/-- A marshal with linked programs and a nested return-data handler shares its memory with the default one. -/
theorem marshal_default {pid : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation} {inner : VerifyCpiHandler}
    {linked : List (List UInt8)} {ret : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)}
    {cs : SvmState} (hM : marshalCpiCalleeStateWith pid mem inv inner linked ret = some cs) :
    ∃ cs0, marshalCpiCalleeStateWith pid mem inv inner = some cs0 ∧ cs.mem = cs0.mem := by
  unfold marshalCpiCalleeStateWith at hM ⊢
  split at hM
  · rename_i hb
    cases hM
    rw [hb]
    exact ⟨_, rfl, rfl⟩
  · cases hM

variable {reg : ProgramRegistry} {pid : Pubkey} {d : Nat} {fb inner : VerifyCpiFullHandler}
  {stack : List Pubkey} {linked : List (List UInt8)} {mem proposed : UInt64 → UInt8} {inv : CpiInvocation}

/-- A successful linked CPI into Core executed the compiled `Core.dispatch` on the marshalled accounts,
    opcode and instruction bytes, and proposes exactly the committed writeback of that run. -/
theorem linked_core_cpi_run (hReg : reg pid = some Core.dispatch) (hProg : isProgInv pid mem inv)
    (hOk : linkedCore reg d fb stack linked mem inv = (0, proposed)) :
    isIndirectReentrancy inv stack pid = false ∧
      ∃ cs cs' o, CoreCpiRun pid (nested reg d fb stack linked pid inv) linked mem proposed inv cs cs' o := by
  have hKey : memReadPubkey mem inv.progKeyPtr = pid := isProgInv_eq_of_both ⟨rfl, rfl, rfl, rfl⟩ hProg
  obtain ⟨hNoR, cs, cs', hM, hRun, hProp, -⟩ :=
    depthCpiFullHandler_callee_ok reg d fb stack linked mem proposed inv Core.dispatch (hKey ▸ hReg) hOk
  rw [hKey] at hNoR hM
  obtain ⟨cs0, hM0, hMem0⟩ := marshal_default hM
  have hv := LinkedCpiAuto.validSerializedInput_of_mem_eq hMem0 (marshalCpiCalleeState_valid_input hM0)
  obtain ⟨o, _, _, _, _, hp, hop, hH, hC, hI, _, hB⟩ := core_outflow_ops_exhaustive.2 hRun
  obtain ⟨_, _, _, _, _, _, hp', hLen, _⟩ := dispatch_ok_exists_op hRun
  rw [hv.parseIxOnly_valid] at hp hp'
  cases hp
  cases hp'
  have hBytes : ∀ k : Nat, k < inv.dataLen.toNat →
      cs.mem (calleeIx mem inv + UInt64.ofNat k) = mem (inv.dataPtr + UInt64.ofNat k) :=
    fun k hk => (congrFun hMem0 _).trans (marshalCpiCalleeState_ix_byte hM0 hk)
  replace hLen : 1 ≤ inv.dataLen.toNat := hLen
  have h0 : cs.mem (calleeIx mem inv) = mem inv.dataPtr := by simpa [u64_add_0] using hBytes 0 (by omega)
  have hData : ∀ (resolved : List CpiAccountInfo) (i : Nat) (hi : i < resolved.length) (spec : SerializedAccSpec),
      resolveCpiInfos mem inv = some resolved → (cpiCalleeAccSpecs mem inv)[i]? = some spec → spec.isDup = false →
      ∀ k : Nat, k < (resolved[i]'hi).dataLen.toNat →
        cs.mem (calleeData mem inv i + UInt64.ofNat k) = mem ((resolved[i]'hi).dataPtr + UInt64.ofNat k) := by
    intro resolved i hi spec hRes hs hnd k hk
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hs
    exact (congrFun hMem0 _).trans (marshalCpiCalleeState_data_byte hM0 hRes hi hnd hk)
  exact ⟨hNoR, cs, cs', o, hM, hv, hRun, hData, hBytes, ⟨hLen, hop.symm.trans h0⟩, hH, hC, hI,
    hB, hProp⟩

/-- Withdraw opcodes and the market cash word each one debits. -/
def WithdrawOp (op : UInt8) (off : UInt64) : Prop :=
  (op = IxOp.withdrawInsurance ∧ off = MktOff.insurance) ∨ (op = IxOp.withdrawBuffer ∧ off = MktOff.buffer)

theorem word_of_bytes {m1 m2 : UInt64 → UInt8} {p1 p2 off : UInt64}
    (h : ∀ k : Nat, k < 8 → m1 (p1 + UInt64.ofNat (off.toNat + k)) = m2 (p2 + UInt64.ofNat (off.toNat + k))) :
    memReadU64 m1 (p1 + off) = memReadU64 m2 (p2 + off) :=
  CpiCommitAuto.memReadU64_eq_of_8bytes_ptrs fun k hk => by
    have hb := h k hk
    rwa [UInt64.ofNat_add, UInt64.ofNat_toNat, ← u64_add_assoc, ← u64_add_assoc] at hb

theorem code_inj {o p : LiveOp} (h : o.code = p.code) : o = p := by
  revert h
  cases o
  all_goals cases p
  all_goals decide

/-- The opcode byte the caller wrote selects the compiled handler that ran: for the Core CPIs of
    `InsuranceModule` (8, 9, 24, 25) and `PercolatorVault` (6, 7), `p.handler` is the named `VaultOps` handler. -/
theorem linked_core_cpi_handler (hReg : reg pid = some Core.dispatch) (hProg : isProgInv pid mem inv)
    (hOk : linkedCore reg d fb stack linked mem inv = (0, proposed)) (p : LiveOp)
    (hOp : mem inv.dataPtr = p.code) :
    ∃ cs cs', CoreCpiRun pid (nested reg d fb stack linked pid inv) linked mem proposed inv cs cs' p := by
  obtain ⟨-, cs, cs', _, run⟩ := linked_core_cpi_run hReg hProg hOk
  cases code_inj (run.opcode.2.trans hOp)
  exact ⟨cs, cs', run⟩

/-- The callee's amount word and market word are the caller's: instruction bytes `1..9` and the data of the
    account resolved for meta 1, which the strict seven-account parse placed in callee slot 1. -/
theorem callee_words {cs cs' : SvmState} {o : LiveOp} (run : CoreCpiRun pid inner linked mem proposed inv cs cs' o)
    {dex subject auth dest mint vault tok : AccountView} {ix : LeanSVM.ByteSlice} {prog : Ptr}
    (hU : VaultTransferAccs.unpack ACC_MEM_LO cs = .ok (dex, subject, auth, dest, mint, vault, tok, ix, prog) cs)
    (hLen : inv.dataLen = 9) {info : CpiAccountInfo} (hInfo : cpiMetaInfo mem inv 1 = some info)
    {off : UInt64} (hOff : off.toNat + 8 ≤ info.dataLen.toNat) :
    cs.readU64 (ix.ptr + 1) = memReadU64 mem (inv.dataPtr + 1) ∧
      cs.readU64 (subject.dataPtr + off) = memReadU64 mem (info.dataPtr + off) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, hp, hPure⟩ := (bind_ok_iff ..).mp hU
  obtain ⟨-, h7, -, rfl, -, -, -, -, -, rfl, -, -, hNd, -⟩ := run.input.parseStrict7_ok hp
  obtain ⟨hTup, -⟩ := (pure_ok_iff ..).mp hPure
  cases hTup
  cases hRes : resolveCpiInfos mem inv with
  | none => simp [cpiCalleeAccSpecs, hRes] at h7
  | some resolved =>
    have hl := cpiCalleeAccSpecs_length hRes
    have hr : 1 < resolved.length := by omega
    have hm : 1 < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length := by
      rw [decodeCpiMetas_length, ← resolveCpiInfos_length hRes]
      exact hr
    have hGet := resolveCpiInfos_getElem hRes hm hr
    simp only [cpiMetaInfo, List.getElem?_eq_getElem hm, Option.bind_some, hGet, Option.some.injEq] at hInfo
    subst hInfo
    have h9 : inv.dataLen.toNat = 9 := congrArg UInt64.toNat hLen
    rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
    exact ⟨word_of_bytes (off := 1) fun k hk => run.ixBytes (1 + k) (by omega),
      word_of_bytes fun k hk => run.dataBytes resolved 1 hr _ hRes (List.getElem?_eq_getElem (by omega)) hNd
        (off.toNat + k) (by omega)⟩

/-- `WithdrawInsurance` (9) and `WithdrawBuffer` (25) through the linked handler: the compiled Core guard
    `amount <= cash` holds on the caller's own instruction and market words. This is the `allowed` conjunct
    of `CoreWithdrawCpiContract` for the real handler, with that contract's premises and nothing else. -/
theorem linked_core_withdraw_allowed {op : UInt8} {off : UInt64} (hW : WithdrawOp op off)
    (hReg : reg pid = some Core.dispatch)
    (hOk : linkedCore reg d fb stack linked mem inv = (0, proposed))
    (hProg : isProgInv pid mem inv) (hLen : inv.dataLen = 9) (hOp : mem inv.dataPtr = op)
    {info : CpiAccountInfo} (hInfo : cpiMetaInfo mem inv 1 = some info)
    (hSz : MktOff.size.toNat ≤ info.dataLen.toNat) :
    Kit.debit.allowed (memReadU64 mem (info.dataPtr + off)) (memReadU64 mem (inv.dataPtr + 1)) := by
  rcases hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨_, _, run⟩ := linked_core_cpi_handler hReg hProg hOk .withdrawInsurance hOp
    obtain ⟨_, _, _, _, _, _, _, _, _, hU, -, -, -, -, hLe, -⟩ := run.insurance rfl
    obtain ⟨hA, hC⟩ := callee_words run hU hLen hInfo (off := MktOff.insurance) (Nat.le_trans (by decide) hSz)
    exact hC ▸ hA ▸ UInt64.le_iff_toNat_le.mp hLe
  · obtain ⟨_, _, run⟩ := linked_core_cpi_handler hReg hProg hOk .withdrawBuffer hOp
    obtain ⟨_, _, _, _, _, _, _, _, _, hU, -, -, -, -, hLe, -⟩ := run.buffer rfl
    obtain ⟨hA, hC⟩ := callee_words run hU hLen hInfo (off := MktOff.buffer) (Nat.le_trans (by decide) hSz)
    exact hC ▸ hA ▸ UInt64.le_iff_toNat_le.mp hLe

private theorem resolvedSpec {resolved : List CpiAccountInfo} (hRes : resolveCpiInfos mem inv = some resolved)
    {i : Nat} (hi : i < resolved.length) :
    (cpiCalleeAccSpecs mem inv)[i]? = some ((cpiCalleeAccSpecsOf mem inv resolved)[i]'(by
      rw [cpiCalleeAccSpecsOf_length]
      exact hi)) := by
    simp only [cpiCalleeAccSpecs, hRes]
    exact List.getElem?_eq_getElem _

/-- Under the account-info geometry `geom` (as produced by `CpiSlotsGeom.of_expected`) AND distinct resolved keys
    `hNd`, every word of a writable resolved account `i` is the caller's word on entry to the callee and the
    callee's word in the proposed memory. A caller-side statement about such a word is therefore a statement
    about the compiled `Core.dispatch` run from `cs` to `cs'`. -/
theorem linked_core_slot_words (hReg : reg pid = some Core.dispatch) (hProg : isProgInv pid mem inv)
    (hOk : linkedCore reg d fb stack linked mem inv = (0, proposed))
    {resolved : List CpiAccountInfo} {views : List AccountView} (hRes : resolveCpiInfos mem inv = some resolved)
    (hNd : (resolved.map (cpiInfoKey mem)).Nodup) (geom : CpiCommitAuto.CpiSlotsGeom resolved views)
    {i : Nat} (hi : i < resolved.length) (hWr : cpiMetaAllowsWrite mem inv (resolved[i]'hi) = true) :
    ∃ cs cs' o, CoreCpiRun pid (nested reg d fb stack linked pid inv) linked mem proposed inv cs cs' o ∧
      ∀ off : UInt64, off.toNat + 8 ≤ (resolved[i]'hi).dataLen.toNat →
        cs.readU64 (calleeData mem inv i + off) = memReadU64 mem ((resolved[i]'hi).dataPtr + off) ∧
        memReadU64 proposed ((resolved[i]'hi).dataPtr + off) = cs'.readU64 (calleeData mem inv i + off) := by
  obtain ⟨-, cs, cs', o, run⟩ := linked_core_cpi_run hReg hProg hOk
  refine ⟨cs, cs', o, run, fun off hOff => ⟨?_, ?_⟩⟩
  · rw [← memReadU64_eq_readU64]
    exact word_of_bytes fun k hk => run.dataBytes resolved i hi _ hRes (resolvedSpec hRes hi)
      (CpiCommitAuto.specs_nonDup_of_nodup hNd i hi) (off.toNat + k) (by omega)
  · rw [run.writeback]
    exact CpiCommitAuto.commitCpiCalleeWritable_slot_data_u64 hRes hNd geom hi hWr hOff

/-- Caller bytes outside every writable info's owner, length, data and lamports fields are unchanged. -/
theorem linked_core_cpi_frame (hReg : reg pid = some Core.dispatch) (hProg : isProgInv pid mem inv)
    (hOk : linkedCore reg d fb stack linked mem inv = (0, proposed)) (x : UInt64)
    (hOut : ∀ info ∈ cpiInfoPool inv, cpiMetaAllowsWrite mem inv info = true →
      ¬ inSpanNat info.ownerPtr 32 x ∧ ¬ inSpanNat (info.infoPtr + 16) 8 x ∧
      ¬ inSpanNat (info.lamportsPtr + 8) 8 x ∧ ¬ inSpanNat info.dataPtr info.dataLen.toNat x ∧
      ¬ inSpan info.lamportsPtr 8 x) : proposed x = mem x := by
  obtain ⟨-, _, cs', _, run⟩ := linked_core_cpi_run hReg hProg hOk
  rw [run.writeback]
  exact commitCpiCalleeWritable_preserves_outside mem inv cs' x (fun i hi hw => (hOut i hi hw).1)
    (fun i hi hw => (hOut i hi hw).2.1) (fun i hi hw => (hOut i hi hw).2.2.1) (fun i hi hw => (hOut i hi hw).2.2.2.1)
    (fun i hi hw => (hOut i hi hw).2.2.2.2)

open LeanSVM.Verify.LinkedCpiAuto Percolator.Verify.AbstractVaultSpecs
open Percolator.Verify.AbstractToken2022VaultCpi (withFrame)

/-- Each market cash instruction determines both the balance it touches and the checked arithmetic. -/
inductive CashOp : LiveOp → UInt64 → Kit.CashChange → Prop
  | fund : CashOp .depositInsurance MktOff.insurance Kit.credit
  | draw : CashOp .withdrawInsurance MktOff.insurance Kit.debit
  | add : CashOp .depositBuffer MktOff.buffer Kit.credit
  | take : CashOp .withdrawBuffer MktOff.buffer Kit.debit

private theorem market_change {cs t : SvmState} {o : LiveOp} {off : UInt64} {ch : Kit.CashChange}
    (run : CoreCpiRun pid inner linked mem proposed inv cs t o) (which : CashOp o off ch)
    (policy : CpiPolicyAgave pid (fun m i => (inner m i).1)) (ne : pid ≠ splToken2022ProgId)
    {resolved : List CpiAccountInfo} (res : resolveCpiInfos mem inv = some resolved) :
    let p := calleeData mem inv 1
    let amt := byteArrayReadU64 (calleeViewIx mem inv) 1
    0 < amt ∧ ch.allowed (cs.readU64 (p + off)) amt ∧
      t.readU64 (p + off) = ch.update (cs.readU64 (p + off)) amt ∧
      t.readU64 (p + MktOff.insFronted) = cs.readU64 (p + MktOff.insFronted) ∧
      t.readU8 (p + MktOff.status) = cs.readU8 (p + MktOff.status) := by
  have hm := run.marshal
  obtain ⟨bounds, same⟩ := marshalCpiCalleeStateWith_view hm
  have pol : CpiPolicyAgave pid cs.cpiHandler := by
    unfold marshalCpiCalleeStateWith at hm
    split at hm
    · cases hm
      exact policy
    · contradiction
  let base := serializeTxWithCpi (calleeViewChain mem inv) (calleeViewMetas mem inv)
    (calleeViewSigners mem inv) (calleeViewIx mem inv) pid cs.cpiHandler
  have restore : withFrame cs base = cs :=
    (congrArg (withFrame cs) same.symm).trans (show withFrame cs (eraseCpiFrame cs) = cs by rfl)
  have spec := marketTransfers (post := t) bounds pol ne cs
  have handler := run.handler
  rw [← restore] at handler
  have ptr : calleeData mem inv 1 = AccountView.dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs (calleeViewChain mem inv) (calleeViewMetas mem inv) (calleeViewSigners mem inv)) 1) := by
    unfold calleeData
    rw [← canonSpec_accPtr, ← calleeView_canon res, canonSpec_accPtr]
  dsimp only
  rw [ptr, ← restore]
  have words (p) : base.readU64 p = (serializeTx (calleeViewChain mem inv) (calleeViewMetas mem inv)
      (calleeViewSigners mem inv) (calleeViewIx mem inv) pid).readU64 p := rfl
  have byte (p) : (withFrame cs base).readU8 p = (serializeTx (calleeViewChain mem inv) (calleeViewMetas mem inv)
      (calleeViewSigners mem inv) (calleeViewIx mem inv) pid).readU8 p := rfl
  simp only [frameWord, words, byte]
  cases which
  case' fund => obtain ⟨b, _, pos, _, _, _, pre, post, ok, _⟩ := spec.creditInsurance handler
  case' add => obtain ⟨b, _, pos, _, _, _, pre, post, ok, _⟩ := spec.creditBuffer handler
  case' fund | add =>
    have h : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := pre.stRead
    rw [h] at ok
  case' draw => obtain ⟨b, _, _, _, _, pos, ok, _, _, _, post⟩ := spec.insurance handler
  case' take => obtain ⟨b, _, _, _, _, pos, ok, _, _, _, post⟩ := spec.buffer handler
  all_goals
    have m : Market.read t (b.dataPtr 1) = _ := post.stateRead
    refine ⟨pos, ok, ?_, congrArg Market.insFronted m, congrArg Market.status m⟩
  case fund | draw => exact congrArg Market.insurance m
  case add | take => exact congrArg Market.buffer m

/-- The insurance and buffer changes seen by the caller, including the fields used to price future exits. -/
theorem linked_core_cash {op : LiveOp} {off : UInt64} {ch : Kit.CashChange} (which : CashOp op off ch)
    (hReg : reg pid = some Core.dispatch) (hProg : isProgInv pid mem inv)
    (hOk : linkedCore reg d fb stack linked mem inv = (0, proposed))
    (ne : pid ≠ splToken2022ProgId)
    (policy : CpiPolicyAgave pid (fun m i => (nested reg d fb stack linked pid inv m i).1))
    (len : inv.dataLen = 9) (fit : inv.dataPtr.toNat + 9 ≤ 2 ^ 64) (tag : mem inv.dataPtr = op.code)
    {resolved : List CpiAccountInfo} {views : List AccountView} (res : resolveCpiInfos mem inv = some resolved)
    (nd : (resolved.map (cpiInfoKey mem)).Nodup) (geom : CpiCommitAuto.CpiSlotsGeom resolved views)
    (hi : 1 < resolved.length) (wr : cpiMetaAllowsWrite mem inv resolved[1] = true)
    (size : MktOff.size.toNat ≤ resolved[1].dataLen.toNat) :
    let p := resolved[1].dataPtr
    let amt := memReadU64 mem (inv.dataPtr + 1)
    0 < amt ∧ ch.allowed (memReadU64 mem (p + off)) amt ∧
      memReadU64 proposed (p + off) = ch.update (memReadU64 mem (p + off)) amt ∧
      memReadU64 proposed (p + MktOff.insFronted) = memReadU64 mem (p + MktOff.insFronted) ∧
      proposed (p + MktOff.status) = mem (p + MktOff.status) := by
  obtain ⟨s, t, o, run, words⟩ := linked_core_slot_words hReg hProg hOk res nd geom hi wr
  have change := market_change run ((code_inj (run.opcode.2.trans tag)).symm ▸ which) policy ne res
  have amt : byteArrayReadU64 (calleeViewIx mem inv) 1 = memReadU64 mem (inv.dataPtr + 1) :=
    byteArrayReadU64_readByteArray { SvmState.empty with mem := mem } inv.dataPtr inv.dataLen.toNat 1
      (len ▸ by decide) fit
  have fits : off.toNat + 8 ≤ MktOff.size.toNat := by
    cases which
    all_goals decide
  obtain ⟨cash, write⟩ := words off (Nat.le_trans fits size)
  obtain ⟨front, after⟩ := words MktOff.insFronted (Nat.le_trans (by decide) size)
  dsimp only at change ⊢
  rw [amt, cash, front] at change
  refine ⟨change.1, change.2.1, write.trans change.2.2.1, after.trans change.2.2.2.1, ?_⟩
  have pos : MktOff.status.toNat < resolved[1].dataLen.toNat := Nat.lt_of_lt_of_le (by decide) size
  rw [run.writeback]
  exact ((CpiCommitAuto.commitCpiCalleeWritable_slot_readback res nd geom hi wr (cs' := t)).2.2.2.2 _ pos).trans
    (change.2.2.2.2.trans (run.dataBytes resolved 1 hi _ res (resolvedSpec res hi)
      (CpiCommitAuto.specs_nonDup_of_nodup nd 1 hi) _ pos))

end Percolator.Verify.PromiseLinkedCoreCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseLinkedCoreCpi."
