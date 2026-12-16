import Percolator.Verify.TypedVaultDepositNoDilution
import Percolator.Verify.TypedVaultWithdrawFull
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.ConstructiveCpiFwd
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.WitnessAuto

/-!
Portfolio byte preservation through the linked Core collateral deposit and committed transfer tail,
plus fresh stack-allocated NAV replay from preserved leg and trailing-market regions.

The post-credit reader theorem constructs the scan from finite freshness facts and proves the exact
non-wrapping NAV increase. The final dispatch theorem composes floor minting, committed linked-Core
capital credit, supply readback, and strict NAV replay on the initial and final dispatch states.
Each replay allocates and initializes its own 24-byte context before scanning. The empty-stack
fixture checks that a normally serialized open-spot state supports fresh NAV evaluation.
The three cross-multiplied bounds use the supply and NAV words of the dispatch states directly.
The Core collateral success theorem constructs opcode 6 execution from validation, real SPL transfer,
and non-overflow preconditions. The linked-handler and committed-syscall lemmas lift this execution
under the explicit runtime guard checks. The final theorem derives the staged CPI specification
and NAV byte agreement from the actual pricing prefix, receipt update, and committed transfer tail.
Header replay uses universal marshal and commit address readback and separation certificates.
Instantiating the complete open-spot dispatch theorem remains outstanding, so this module does not
yet close issue #108.
-/

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault
open Percolator.Verify.TypedVaultDepositNoDilution
open LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathAuto

namespace Percolator.Verify.TypedVaultDepositNavPost

private theorem bind_at {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {a : α} (run : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, run]

private theorem frame_false_above {s t : SvmState} {x : Ptr}
    (frame : SymFrame (fun _ => False) s t) (above : s.stackSp.toNat ≤ x.toNat) : t.mem x = s.mem x :=
  frame.mem x (fun h => h.elim (fun low => False.elim (Nat.not_lt_of_ge above low)) False.elim)

private theorem frame_false_u64 {s t : SvmState} {p : Ptr}
    (frame : SymFrame (fun _ => False) s t) (above : s.stackSp.toNat ≤ p.toNat)
    (nw : p.toNat + 8 ≤ 2 ^ 64) : t.readU64 p = s.readU64 p :=
  frame.readU64_preserved above nw (fun _ _ h => h.elim)

private theorem collateral_credit_tail_exists {s : SvmState} {dex pfl : AccountView} {amount : UInt64}
    (dexValid : SpanValid dex.dataPtr Dex.size) (pflValid : SpanValid pfl.dataPtr PflOff.size)
    (disj : spansDisjoint dex.dataPtr Dex.size pfl.dataPtr PflOff.size)
    (vaultRoom : (s.readU64 (dex.dataPtr + Dex.vaultBalanceOff)).toNat + amount.toNat < 2 ^ 64)
    (totalRoom : (s.readU64 (dex.dataPtr + Dex.totalCapitalOff)).toNat + amount.toNat < 2 ^ 64)
    (capitalRoom : (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat + amount.toNat < 2 ^ 64) :
    ∃ t, (do
      let _ ← Dex.add_vaultBalance dex.dataPtr amount
      let _ ← Dex.add_totalCapital dex.dataPtr amount
      let _ ← PortfolioHeader.add_capital pfl.dataPtr amount
      pure ()) s = .ok () t := by
  have vb := dexValid.field_noWrap (off := Dex.vaultBalanceOff) (w := 8) (by decide)
  have tc := dexValid.field_noWrap (off := Dex.totalCapitalOff) (w := 8) (by decide)
  have cp := pflValid.field_noWrap (off := PflOff.capital) (w := 8) (by decide)
  have vt : spansDisjoint (dex.dataPtr + Dex.vaultBalanceOff) 8 (dex.dataPtr + Dex.totalCapitalOff) 8 := by
    unfold spansDisjoint
    rw [vb.1, tc.1]
    change dex.dataPtr.toNat + 88 + 8 ≤ dex.dataPtr.toNat + 96 ∨
      dex.dataPtr.toNat + 96 + 8 ≤ dex.dataPtr.toNat + 88
    omega
  have dexCap : spansDisjoint dex.dataPtr Dex.size (pfl.dataPtr + PflOff.capital) 8 :=
    spansDisjoint_symm (spansDisjoint_sub_left pflValid (by decide) (spansDisjoint_symm disj))
  let t1 := s.writeU64 (dex.dataPtr + Dex.vaultBalanceOff) (s.readU64 (dex.dataPtr + Dex.vaultBalanceOff) + amount)
  have r1 : t1.readU64 (dex.dataPtr + Dex.totalCapitalOff) = s.readU64 (dex.dataPtr + Dex.totalCapitalOff) :=
    readU64_writeU64_disjoint_span _ _ _ _ vb.2.1 tc.2.1 vt
  let t2 := t1.writeU64 (dex.dataPtr + Dex.totalCapitalOff) (t1.readU64 (dex.dataPtr + Dex.totalCapitalOff) + amount)
  have r2 : t2.readU64 (pfl.dataPtr + PflOff.capital) = s.readU64 (pfl.dataPtr + PflOff.capital) := by
    change (t1.writeU64 _ _).readU64 _ = _
    rw [readU64_writeU64_disjoint_span _ _ _ _ tc.2.1 cp.2.1 (spansDisjoint_sub_left dexValid (by decide) dexCap)]
    exact readU64_writeU64_disjoint_span _ _ _ _ vb.2.1 cp.2.1 (spansDisjoint_sub_left dexValid (by decide) dexCap)
  have h1 := fwd_addU64AtErr dex.dataPtr Dex.vaultBalanceOff amount Err.arithmeticOverflow s vaultRoom vb.2.1
  have h2 := fwd_addU64AtErr dex.dataPtr Dex.totalCapitalOff amount Err.arithmeticOverflow t1
    (by rw [r1]
        exact totalRoom) tc.2.1
  have h3 := fwd_addU64AtErr pfl.dataPtr PflOff.capital amount Err.arithmeticOverflow t2
    (by rw [r2]
        exact capitalRoom) cp.2.1
  unfold Dex.add_vaultBalance Dex.add_totalCapital PortfolioHeader.add_capital
  rw [bind_at h1.run, bind_at h2.run, bind_at h3.run]
  exact ⟨_, rfl⟩

/-- Validation, SPL transfer, and non-overflow conditions for constructive Core deposit execution. -/
structure CoreCollateralSuccessInputs {s : SvmState} (I : CoreDepositInputs s) : Prop where
  len : I.ix.len ≥ 9
  signer : s.readU8 (I.owner + ABI.accIsSignerOffset) ≠ 0
  wd : s.readU8 (I.dex + ABI.accIsWritableOffset) ≠ 0
  wp : s.readU8 (I.pfl + ABI.accIsWritableOffset) ≠ 0
  ownedDex : checkOwnedMagic I.dex I.pid Dex.size MAGIC_DEX PErr.invalidMagic s = .ok () s
  ownedPfl : checkOwnedMagic I.pfl I.pid
    (PortfolioHeader.size + MAX_LEGS * Leg.size) MAGIC_PORTFOLIO PErr.invalidMagic s = .ok () s
  dexKey : requireKeyEq I.dex.keyPtr (PortfolioHeader.ptr_dex I.pfl.dataPtr)
    PErr.dexMismatch s = .ok () s
  vaultMint : Core.Kernels.checkDexVaultAndMint I.dex.dataPtr I.mint I.vault I.tokProg s = .ok () s
  positive : s.readU64 (I.ix.ptr + 1) > 0
  distinct : requireKeyNe I.token.keyPtr I.vault.keyPtr PErr.aliasedAccounts s = .ok () s
  transfer : TransferInputs s I.tokProg I.token I.mint I.vault I.owner
    (s.readU64 (I.ix.ptr + 1)) (s.readU8 (I.dex.dataPtr + Dex.decimalsOff))
  transferRoom : MathSpecs.StackRoom s 377
  callerSigner : SplTokenSpecs.accCallerSigner s I.owner = true
  dexAvoid : WireAuto.CpiBufAuto.Avoids I.dex.dataPtr Dex.size
    (transferBalanceWrites I.token I.vault)
  vaultRoom : (s.readU64 (I.dex.dataPtr + Dex.vaultBalanceOff)).toNat +
    (s.readU64 (I.ix.ptr + 1)).toNat < 2 ^ 64
  totalRoom : (s.readU64 (I.dex.dataPtr + Dex.totalCapitalOff)).toNat +
    (s.readU64 (I.ix.ptr + 1)).toNat < 2 ^ 64
  capitalRoom : (s.readU64 (I.pfl.dataPtr + PflOff.capital)).toNat +
    (s.readU64 (I.ix.ptr + 1)).toNat < 2 ^ 64

/-- Construct the real collateral handler run using the existing SPL transfer success certificate. -/
theorem core_collateral_handler_exists {s : SvmState} (I : CoreDepositInputs s)
    (H : CoreCollateralSuccessInputs I) :
    ∃ t, Core.VaultOps.handleDepositCollateral ACC_MEM_LO s = .ok () t := by
  rcases H with ⟨len, signer, wd, wp, ownedDex, ownedPfl, dexKey, vaultMint, positive, distinct,
    transfer, transferRoom, callerSigner, dexAvoid, vaultRoom, totalRoom, capitalRoom⟩
  obtain ⟨⟨⟩, t, exec, balances⟩ := tokenTransferChecked_succeeds transfer transferRoom callerSigner
  have frame := exec.mem
  have dexKeep {off : Ptr} (fit : off.toNat + 8 ≤ Dex.size.toNat) :
      t.readU64 (I.dex.dataPtr + off) = s.readU64 (I.dex.dataPtr + off) :=
    frame.readU64_outside I.dexValid fit (fun x hx => dexAvoid x (I.dexValid.inSpan_sub fit hx))
  have capRead : t.readU64 (I.pfl.dataPtr + PflOff.capital) =
      s.readU64 (I.pfl.dataPtr + PflOff.capital) := by
    apply frame.readU64_outside I.valid (by decide)
    intro x hx dirty
    apply I.avoid x (I.valid.inSpan_sub (by decide) hx)
    rcases dirty with src | dst
    · apply Or.inr
      apply Or.inl
      change (I.token.dataPtr + 64).toNat ≤ x.toNat ∧ x.toNat < (I.token.dataPtr + 64).toNat + 8 at src
      change (I.token.dataPtr + 64).toNat ≤ x.toNat ∧ x.toNat < (I.token.dataPtr + 64).toNat + 65
      omega
    · exact Or.inr (Or.inr (Or.inl dst))
  obtain ⟨post, finish⟩ := collateral_credit_tail_exists I.dexValid I.valid I.disj
    (by rw [dexKeep (off := Dex.vaultBalanceOff) (by decide)]
        exact vaultRoom)
    (by rw [dexKeep (off := Dex.totalCapitalOff) (by decide)]
        exact totalRoom)
    (by rw [capRead]
        exact capitalRoom)
  have rs : (AccountView.requireSigner I.owner) s = .ok () s := by svm_fwd_run
  have rw1 : (AccountView.requireWritable I.dex) s = .ok () s := by svm_fwd_run
  have rw2 : (AccountView.requireWritable I.pfl) s = .ok () s := by svm_fwd_run
  unfold Core.VaultOps.handleDepositCollateral
  rw [bind_at I.unpack]
  dsimp only
  rw [bind_at (require_succeeds _ _ s (by simpa only [decide_eq_true_eq] using len)),
    bind_at rs, bind_at rw1, bind_at rw2, bind_at ownedDex, bind_at ownedPfl, bind_at dexKey,
    bind_at vaultMint, bind_at distinct,
    bind_at (show loadU64 I.ix.ptr 1 s = .ok (s.readU64 (I.ix.ptr + 1)) s from rfl),
    bind_at (require_succeeds _ _ s (by simpa only [decide_eq_true_eq] using positive)),
    bind_at (show Dex.get_decimals I.dex.dataPtr s =
      .ok (s.readU8 (I.dex.dataPtr + Dex.decimalsOff)) s from rfl),
    bind_at exec.run]
  exact ⟨post, finish⟩

/-- Valid collateral input constructs a successful opcode 6 Core dispatch. -/
theorem handleDepositCollateral_exists {s : SvmState} (I : CoreDepositInputs s)
    (H : CoreCollateralSuccessInputs I) : ∃ t, Core.dispatch ACC_MEM_LO s = .ok () t := by
  obtain ⟨t, run⟩ := core_collateral_handler_exists I H
  refine ⟨t, ?_⟩
  unfold Core.dispatch
  rw [bind_at I.parseIx]
  dsimp only
  rw [bind_at (require_succeeds _ _ s (decide_eq_true (UInt64.le_trans (by decide) H.len))),
    bind_at (show loadU8 I.ix.ptr 0 s = .ok (s.readU8 (I.ix.ptr + 0)) s from rfl)]
  simp only [I.opcode]
  simpa [IxOp.depositCollateral, IxOp.initDex, IxOp.createMarket, IxOp.updateOracle,
    IxOp.initPortfolio] using run

/-- Lift a successful opcode 6 callee run through the real program-linked handler. -/
theorem linked_core_deposit_handler_succeeds
    {pid : Pubkey} {mem : Ptr → UInt8} {inv : CpiInvocation} {cs ct : SvmState}
    (program : isProgInv pid mem inv)
    (resolve : cpiMetasResolveOk mem inv = true)
    (marshal : marshalCpiCalleeState pid mem inv = some cs)
    (run : Core.dispatch ACC_MEM_LO cs = .ok () ct)
    (diff : cpiDirectDiffValid (ct.cpiBaselineMem.getD cs.mem) ct.mem
      (pubkeyToBytes pid) cs.cpiBaselineSlots = true) :
    calleeLinkedProgramCpiHandler pid Core.dispatch defaultCpiHandler mem inv =
      (0, commitCpiCalleeWritable mem inv ct) := by
  exact calleeLinkedCpiHandler_callee_succeeds pid (calleeEntryOfProgram Core.dispatch)
    defaultCpiHandler mem inv cs ct program resolve marshal
    ((calleeEntryOfProgram_ok0_iff Core.dispatch cs ct).mpr run) diff

/-- Construct the committed caller syscall state from a real successful Core callee run.
    All remaining premises are the syscall's decode, privilege, writeback, and allocation checks. -/
theorem linked_core_deposit_syscall_succeeds
    {s cs ct : SvmState} {pid : Pubkey} {inv : CpiInvocation}
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    (handler : s.cpiHandler = calleeLinkedProgramCpiHandler pid Core.dispatch defaultCpiHandler)
    (program : isProgInv pid s.mem inv)
    (resolve : cpiMetasResolveOk s.mem inv = true)
    (marshal : marshalCpiCalleeState pid s.mem inv = some cs)
    (run : Core.dispatch ACC_MEM_LO cs = .ok () ct)
    (diff : cpiDirectDiffValid (ct.cpiBaselineMem.getD cs.mem) ct.mem
      (pubkeyToBytes pid) cs.cpiBaselineSlots = true)
    (ixNonzero : ixPtr ≠ 0) (infosNonzero : infosLen = 0 ∨ infosPtr ≠ 0) (len : infosLen ≤ 255)
    (decode : inv = decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens)
    (privileges : cpiPrivilegesValid s.mem inv = true)
    (accounts : cpiAccountInfosValid inv = true)
    (baseline : s.cpiBaselineMem.isSome = true →
      cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId
        s.cpiBaselineSlots = true)
    (mode : cpiModeOf s inv = .committed)
    (writeback : cpiCommittedWritebackOk s.mem (commitCpiCalleeWritable s.mem inv ct) inv = true)
    (lengths : cpiDataLensValid s.mem (commitCpiCalleeWritable s.mem inv ct) inv inv.infos = true)
    (noWrap : s.txDataAllocated ≤ s.txDataAllocated +
      cpiTotalDataIncrease s.mem (commitCpiCalleeWritable s.mem inv ct) inv inv.infos)
    (budget : s.txDataAllocated +
      cpiTotalDataIncrease s.mem (commitCpiCalleeWritable s.mem inv ct) inv inv.infos ≤ MAX_TX_DATA_ALLOC) :
    ∃ t, sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t ∧
      ∀ x, t.mem x =
        if (inv.infos.filterMap
          (cpiWriteWindowOf s.mem (commitCpiCalleeWritable s.mem inv ct) inv · .committed)).any
            (·.contains x)
        then commitCpiCalleeWritable s.mem inv ct x else s.mem x := by
  have call : s.cpiHandler s.mem inv = (0, commitCpiCalleeWritable s.mem inv ct) := by
    rw [handler]
    exact linked_core_deposit_handler_succeeds program resolve marshal run diff
  have success := ConstructiveCpiFwd.sysInvokeSignedC_succeeds
    ixPtr infosPtr infosLen seedsPtr seedsLen s inv (commitCpiCalleeWritable s.mem inv ct)
    ixNonzero infosNonzero len decode privileges accounts baseline call
    (fun _ => writeback) lengths noWrap budget
  refine ⟨_, success, ?_⟩
  intro x
  dsimp only
  rw [mode]

/-- Reassemble the NAV reader from its validation and scan stages. The arithmetic here
    uses the capital and locked-margin words of the actual scan output state. -/
theorem loadFreshPvNav_of_scan_zero
    {vData mCtx slot : Ptr} {pfl perc : AccountView} {s u : SvmState}
    (key : readPubkey s pfl.keyPtr = readPubkey s (vData + PvOff.vaultPortfolio))
    (owner : readPubkey s pfl.ownerPtr = readPubkey s perc.keyPtr)
    (len : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (magic : s.readU32 (pfl.dataPtr + PflOff.magic) = MAGIC_PORTFOLIO)
    (scan : scanPvPflPosPnlLoop pfl.dataPtr mCtx slot 0 0 1 s = .ok 0 u)
    (room : (u.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
      (u.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat < 2 ^ 64) :
    let nav := u.readU64 (pfl.dataPtr + PflOff.capital) +
      u.readU64 (pfl.dataPtr + PflOff.totalLockedMm)
    loadFreshPvNav vData pfl perc mCtx slot 1 s = .ok (nav, nav) u := by
  have pkOk {a b : Ptr} (h : readPubkey s a = readPubkey s b) : pubkeyEq a b s = .ok true s :=
    (pubkeyEq_ok_iff ..).mpr ⟨by simp only [h, decide_true], rfl⟩
  have hLen : AccountView.dataLen pfl s = .ok PflOff.size s := by
    change SvmStep.ok (s.readU64 (pfl + ABI.accDataLenOffset)) s = _
    rw [len]
  have hMag : loadU32 pfl.dataPtr PflOff.magic s = .ok MAGIC_PORTFOLIO s := by
    change SvmStep.ok (s.readU32 (pfl.dataPtr + PflOff.magic)) s = _
    rw [magic]
  unfold loadFreshPvNav
  rw [bind_at (pkOk key), bind_at (require_succeeds true VErr.pflMismatch s rfl),
    bind_at (pkOk owner), bind_at (require_succeeds true Err.illegalOwner s rfl),
    bind_at hLen, bind_at (require_succeeds (PflOff.size == PflOff.size) Err.invalidAccountData s (by decide)),
    bind_at hMag, bind_at (require_succeeds (MAGIC_PORTFOLIO == MAGIC_PORTFOLIO) PErr.invalidMagic s (by decide)),
    bind_at scan]
  dsimp only
  svm_fwd
  all_goals first
    | exact (u.readU64 (pfl.dataPtr + PflOff.capital) + u.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat_lt
    | simp [UInt64.add_zero]
    | assumption

/-- The Core collateral handler writes only the token transfer footprint, two Dex words,
    and the portfolio capital word, in addition to its stack scratch space. -/
theorem core_collateral_nav_frame {input : Ptr} {s t : SvmState}
    {dex pfl owner token mint vault tokProg : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : Core.VaultOps.VaultTransferAccs.unpack input s =
      .ok (dex, pfl, owner, token, mint, vault, tokProg, ix, pid) s)
    (policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler)
    (room : MathSpecs.StackRoom s 376)
    (geo : LeanSVM.Verify.SplTransferAuto.TransferGeometry s tokProg token mint vault owner)
    (tokenDisj : accKey s token ≠ accKey s vault → spansDisjoint token 253 vault 253)
    (run : Core.VaultOps.handleDepositCollateral input s = .ok () t) :
    SymFrame (fun x => AgaveAuto.transferWrites token vault x ∨
      inSpan (dex.dataPtr + Dex.vaultBalanceOff) 8 x ∨
      inSpan (dex.dataPtr + Dex.totalCapitalOff) 8 x ∨
      inSpan (pfl.dataPtr + PflOff.capital) 8 x) s t := by
  unfold Core.VaultOps.handleDepositCollateral at run
  obtain ⟨parsed, u, hp, rest⟩ := (bind_ok_iff ..).mp run
  rw [parse] at hp
  cases hp
  dsimp only at rest
  unfold LeanSVM.Verify.checkOwnedMagic Core.Kernels.checkDexVaultAndMint
    Core.Kernels.checkTokenProg at rest
  clear run
  svm_symexec rest
  all_goals first
    | svm_frame_close
    | exact ⟨geo.tokenLo, geo.tokenEnd, geo.tokenId, geo.srcLo, geo.srcEnd,
        geo.dstLo, geo.dstEnd, geo.mintLo, geo.mintEnd, geo.authorityLo, geo.authorityEnd,
        hkeyNe, tokenDisj hkeyNe⟩

/-- Every portfolio byte other than capital survives the real Core dispatch. This includes
    locked margin, the complete leg array, magic, and every reserved byte. -/
theorem core_dispatch_portfolio_preserved {s t : SvmState} (I : CoreDepositInputs s)
    (handler : s.cpiHandler = defaultCpiHandler)
    (run : Core.dispatch ACC_MEM_LO s = .ok () t) :
    ∀ x, inSpan I.pfl.dataPtr PflOff.size x →
      ¬ inSpan (I.pfl.dataPtr + PflOff.capital) 8 x → t.mem x = s.mem x := by
  have policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler := by
    rw [handler]
    exact defaultCpiHandler_satisfies_cpiPolicyAgave _
  have frame := core_collateral_nav_frame I.unpack policy I.room I.transfer I.tokenDisj
    (core_dispatch_deposit_is_handler I.parseIx I.opcode run)
  intro x hx hc
  apply frame.mem x
  rintro (low | dirty)
  · have above := I.above
    have lower := hx.1
    omega
  · rcases dirty with transfer | vaultBalance | totalCapital | capital
    · exact I.avoid x hx transfer
    · exact not_inSpan_of_spansDisjoint I.disj hx
        (I.dexValid.inSpan_sub (off := Dex.vaultBalanceOff) (by decide) vaultBalance)
    · exact not_inSpan_of_spansDisjoint I.disj hx
        (I.dexValid.inSpan_sub (off := Dex.totalCapitalOff) (by decide) totalCapital)
    · exact hc capital

/-- The byte frame and the exact non-wrapping credit are simultaneous facts about the
    same Core post-state. -/
theorem core_dispatch_portfolio_credit {s t : SvmState} (I : CoreDepositInputs s)
    (handler : s.cpiHandler = defaultCpiHandler)
    (run : Core.dispatch ACC_MEM_LO s = .ok () t) :
    (∀ x, inSpan I.pfl.dataPtr PflOff.size x →
      ¬ inSpan (I.pfl.dataPtr + PflOff.capital) 8 x → t.mem x = s.mem x) ∧
    t.readU64 (I.pfl.dataPtr + PflOff.capital) =
      s.readU64 (I.pfl.dataPtr + PflOff.capital) + s.readU64 (I.ix.ptr + 1) ∧
    (t.readU64 (I.pfl.dataPtr + PflOff.capital)).toNat =
      (s.readU64 (I.pfl.dataPtr + PflOff.capital)).toNat + (s.readU64 (I.ix.ptr + 1)).toNat := by
  have credit := core_dispatch_collateral_credit I handler run
  exact ⟨core_dispatch_portfolio_preserved I handler run, credit.1, credit.2.1⟩

/-- Extend the capital commit geometry to every portfolio data byte. These conditions
    concern only the resolved caller addresses and write permissions. -/
structure PortfolioCommitGeometry (mem : Ptr → UInt8) (inv : CpiInvocation) (pfl : AccountView)
    extends CollateralCommitGeometry mem inv pfl where
  allFit : PflOff.size.toNat ≤ (resolved[1]'index).dataLen.toNat
  selfLamAll : ∀ off : Nat, off < PflOff.size.toNat →
    ¬ inSpan (resolved[1]'index).lamportsPtr 8
      ((resolved[1]'index).dataPtr + UInt64.ofNat off)
  laterAll : ∀ (j : Nat) (hj : j < resolved.length), 1 < j →
    ((cpiCalleeAccSpecs mem inv)[j]'(by
      rw [cpiCalleeAccSpecs_length resolve]
      exact hj)).isDup = false →
    cpiMetaAllowsWrite mem inv (resolved[j]'hj) = true →
    ∀ off : Nat, off < PflOff.size.toNat →
      ¬ inSpanNat (resolved[j]'hj).ownerPtr 32
        ((resolved[1]'index).dataPtr + UInt64.ofNat off) ∧
      ¬ inSpanNat ((resolved[j]'hj).infoPtr + 16) 8
        ((resolved[1]'index).dataPtr + UInt64.ofNat off) ∧
      ¬ inSpanNat ((resolved[j]'hj).lamportsPtr + 8) 8
        ((resolved[1]'index).dataPtr + UInt64.ofNat off) ∧
      ¬ inSpanNat (resolved[j]'hj).dataPtr (resolved[j]'hj).dataLen.toNat
        ((resolved[1]'index).dataPtr + UInt64.ofNat off) ∧
      ¬ inSpan (resolved[j]'hj).lamportsPtr 8
        ((resolved[1]'index).dataPtr + UInt64.ofNat off)

/-- All fitting portfolio bytes, including the leg array, are copied from the callee. -/
theorem PortfolioCommitGeometry.read_byte
    {mem : Ptr → UInt8} {inv : CpiInvocation} {pfl : AccountView}
    (G : PortfolioCommitGeometry mem inv pfl) (t : SvmState)
    (off : Nat) (fit : off < PflOff.size.toNat) :
    commitCpiCalleeWritable mem inv t (pfl.dataPtr + UInt64.ofNat off) =
      t.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + UInt64.ofNat off) := by
  have result := commitCpiCalleeWritable_data_byte mem inv t G.resolve G.index off
    G.nonDup G.writable G.owned G.sourceBound (Nat.lt_of_lt_of_le fit G.allFit)
    (G.selfLamAll off fit) (fun j hj after nd writable => G.laterAll j hj after nd writable off fit)
  simpa only [G.dataPtr] using result

/-- Universal header readback equations for the marshaled portfolio slot.
    These relate arbitrary callee states to caller addresses, independently of execution. -/
structure PortfolioHeaderGeometry (mem : Ptr → UInt8) (inv : CpiInvocation) (pfl : AccountView)
    (pid : Pubkey) : Prop where
  valid : SpanValid (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) 88
  source : ∀ cs, marshalCpiCalleeState pid mem inv = some cs →
    ∀ n : Nat, 40 ≤ n → n < 88 →
      cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1 + UInt64.ofNat n) =
        mem (pfl + UInt64.ofNat n)
  target : ∀ ct : SvmState, ∀ n : Nat, n < 88 →
    commitCpiCalleeWritable mem inv ct (pfl + UInt64.ofNat n) =
      if n < 40 then mem (pfl + UInt64.ofNat n)
      else ct.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1 + UInt64.ofNat n)
  separate : ∀ cs, marshalCpiCalleeState pid mem inv = some cs →
    ∀ I : CoreDepositInputs cs,
    I.pfl = accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1 →
    WireAuto.CpiBufAuto.Avoids I.pfl 88 (fun x => AgaveAuto.transferWrites I.token I.vault x ∨
      inSpan (I.dex.dataPtr + Dex.vaultBalanceOff) 8 x ∨
      inSpan (I.dex.dataPtr + Dex.totalCapitalOff) 8 x ∨
      inSpan (I.pfl.dataPtr + PflOff.capital) 8 x)

/-- Byte readback from the actual committed syscall state, for a resolved writable view. -/
theorem committed_view_byte {s u t : SvmState} {L : CpiBufLayout} {perc pfl : AccountView}
    {ix : LeanSVM.ByteSlice} {reserve : Nat} {amount off : UInt64}
    (I : LinkedCoreDepositInputs s u L perc pfl amount)
    (spec : CpiForwardSpec s u t L.call perc ix L.entries L.views reserve)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (fit : off.toNat < (s.readU64 (pfl + ABI.accDataLenOffset)).toNat) :
    t.mem (pfl.dataPtr + off) = proposal L.call u (pfl.dataPtr + off) := by
  have idxDec : (decodeCpiMetas u.mem (L.call.inv u).metasPtr
      (L.call.inv u).metasLen.toNat)[I.index]? = some (expectedCpiMeta pfl I.w I.sg) := by
    rw [spec.wire.metas, I.idx]
  obtain ⟨info, found, rights⟩ := resolveMeta spec.ok.privileges idxDec
  have lookup := spec.wire.lookup_window hi I.window I.windows I.idx
  rw [I.found, found] at lookup
  obtain rfl := Option.some.inj lookup
  rw [spec.ok.writeback (pfl.dataPtr + off)]
  have writable : cpiAddrWritable u.mem (proposal L.call u) (L.call.inv u)
      (pfl.dataPtr + off) (cpiModeOf u (L.call.inv u)) = true := by
    rw [I.committed]
    apply CpiCommitted.committed_addr_writable rights.member
      (rights.writeAllowed (bne_iff_ne.mpr I.wnz)) I.lenMax
    have sub : pfl.dataPtr + off - pfl.dataPtr = off := by
      apply UInt64.toBitVec_inj.mp
      rw [UInt64.toBitVec_sub, UInt64.toBitVec_add, BitVec.add_comm, BitVec.add_sub_cancel]
    change pfl.dataPtr + off - pfl.dataPtr < s.readU64 (pfl + ABI.accDataLenOffset)
    rw [sub]
    exact UInt64.lt_iff_toNat_lt.mpr fit
  simp only [writable, ite_true]

private theorem portfolio_byte_in_span {base : Ptr} (valid : SpanValid base PflOff.size)
    {off : Nat} (fit : off < PflOff.size.toNat) :
    inSpan base PflOff.size (base + UInt64.ofNat off) := by
  have := valid.2
  unfold inSpan
  u64_arith

private theorem portfolio_byte_outside_capital {base : Ptr} (valid : SpanValid base PflOff.size)
    {off : Nat} (fit : off < PflOff.size.toNat) (outside : off < 88 ∨ 96 ≤ off) :
    ¬ inSpan (base + PflOff.capital) 8 (base + UInt64.ofNat off) := by
  have := valid.2
  intro inside
  unfold inSpan at inside
  simp only [PflOff.capital, PflOff.size] at *
  u64_arith

/-- The linked call's actual committed post-state preserves every non-capital portfolio
    data byte. The proof uses the real Core dispatch and both marshal and commit readback. -/
theorem linked_core_committed_portfolio_preserved
    {s u t : SvmState} {L : CpiBufLayout} {perc pfl : AccountView}
    {ix : LeanSVM.ByteSlice} {reserve : Nat} {amount : UInt64}
    (I : LinkedCoreDepositInputs s u L perc pfl amount)
    (G : PortfolioCommitGeometry u.mem (L.call.inv u) pfl)
    (spec : CpiForwardSpec s u t L.call perc ix L.entries L.views reserve)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (valid : SpanValid pfl.dataPtr PflOff.size)
    (len : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (off : Nat) (fit : off < PflOff.size.toNat) (outside : off < 88 ∨ 96 ≤ off) :
    t.mem (pfl.dataPtr + UInt64.ofNat off) = s.mem (pfl.dataPtr + UInt64.ofNat off) := by
  have success := spec.ok.success
  rw [I.handler] at success
  obtain ⟨cs, ct, marshal, _, run, proposalEq⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok (accKey s perc) Core.dispatch defaultCpiHandler
      u.mem (proposal L.call u) (L.call.inv u) I.program success
  obtain ⟨CI, pflEq, _⟩ := I.inputs cs marshal
  have fields := marshalCpiCalleeState_fields marshal
  have kept := core_dispatch_portfolio_preserved CI fields.2.2.2.2.2 run
    (CI.pfl.dataPtr + UInt64.ofNat off) (portfolio_byte_in_span CI.valid fit)
    (portfolio_byte_outside_capital CI.valid fit outside)
  have before := marshalCpiCalleeState_data_byte marshal G.resolve G.index G.nonDup
    (Nat.lt_of_lt_of_le fit G.allFit)
  simp only [G.dataPtr, ← pflEq] at before
  have offNat : (UInt64.ofNat off).toNat = off := by
    change off % 2 ^ 64 = off
    exact Nat.mod_eq_of_lt (Nat.lt_trans fit (by decide))
  have readback := committed_view_byte I spec hi (off := UInt64.ofNat off) (by
    rw [len, offNat]
    exact fit)
  rw [proposalEq, G.read_byte ct off fit, ← pflEq, kept, before] at readback
  refine readback.trans (spec.wire.above _ ?_)
  have inside := portfolio_byte_in_span valid fit
  exact Nat.le_trans hi (Nat.le_trans valid.1 inside.1)

private theorem tail_header_len {s table : SvmState} {a : AccountView}
    (frame : SymFrame (fun _ => False) s table) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hdr : WireAuto.CpiBufAuto.inAccMem a 88) :
    table.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) :=
  let d := WireAuto.CpiBufAuto.inAccMem_hdr_dataLen hdr
  frame_false_u64 frame (Nat.le_trans hi d.1) (Nat.le_of_lt d.2)

/-- Capital credit and all non-capital portfolio bytes refer to the same staged invocation
    and the same committed post-state. This avoids independently choosing two CPI witnesses. -/
theorem deposit_tail_portfolio_credit {s t : SvmState}
    {pp dex pfl owner token mint vault tp : AccountView} {amount : UInt64} {vData : Ptr}
    (layout : DepositSupplyLayout s vData [dex, pfl, owner, token, mint, vault, tp])
    (valid : SpanValid pfl.dataPtr PflOff.size)
    (len : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (run : depositTransferTail pp dex pfl owner token mint vault tp amount s = .ok () t) :
    ∃ table u,
      let L := depositLayout (table.stackSp - 1208) dex pfl owner token mint vault tp
      CpiForwardSpec table u t L.call pp ⟨table.stackSp - 1208 + 1120, 9⟩ L.entries L.views 1208 ∧
      SymFrame (fun _ => False) s table ∧ MathSpecs.StackStep s table 56 ∧
      SplTransport.TailMeta s table ∧ CpiStaging.CfgKept s table ∧
      CpiStaging.CfgKept table u ∧
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [IxOp.depositCollateral] ++ u64ToLeBytes amount ∧
      (LinkedCoreDepositInputs table u L pp pfl amount →
        PortfolioCommitGeometry u.mem (L.call.inv u) pfl →
        t.readU64 (pfl.dataPtr + PflOff.capital) = s.readU64 (pfl.dataPtr + PflOff.capital) + amount ∧
        (t.readU64 (pfl.dataPtr + PflOff.capital)).toNat =
          (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat + amount.toNat ∧
        ∀ off : Nat, off < PflOff.size.toNat → off < 88 ∨ 96 ≤ off →
          t.mem (pfl.dataPtr + UInt64.ofNat off) = s.mem (pfl.dataPtr + UInt64.ofNat off)) := by
  obtain ⟨table, u, frame, step, tailMeta, cfg, spec, staged, bytes⟩ :=
    deposit_tail_spec layout.room layout.nonzero layout.headers run
  have hi : table.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans step.2 layout.room.2
  have tableLen : table.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size :=
    (tail_header_len frame layout.room.2 (layout.headers pfl (by simp))).trans len
  refine ⟨table, u, spec, frame, step, tailMeta, cfg, staged, bytes, fun I G => ?_⟩
  have credit := I.credit spec hi
  rw [frame_false_u64 frame (Nat.le_trans layout.room.2 I.capitalMem.1) (Nat.le_of_lt I.capitalMem.2)] at credit
  refine ⟨credit.1, credit.2, fun off fit outside =>
    (linked_core_committed_portfolio_preserved I G spec hi valid tableLen off fit outside).trans
      (frame_false_above frame (Nat.le_trans layout.room.2
        (Nat.le_trans valid.1 (portfolio_byte_in_span valid fit).1)))⟩

/-- Compose portfolio byte preservation through the transfer tail's real table allocation
    and staged linked invocation. All extra premises describe the pre-call layout. -/
theorem deposit_tail_portfolio_preserved {s t : SvmState}
    {pp dex pfl owner token mint vault tp : AccountView} {amount : UInt64} {vData : Ptr}
    (layout : DepositSupplyLayout s vData [dex, pfl, owner, token, mint, vault, tp])
    (valid : SpanValid pfl.dataPtr PflOff.size)
    (len : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (run : depositTransferTail pp dex pfl owner token mint vault tp amount s = .ok () t) :
    ∃ table u,
      let L := depositLayout (table.stackSp - 1208) dex pfl owner token mint vault tp
      CpiForwardSpec table u t L.call pp ⟨table.stackSp - 1208 + 1120, 9⟩ L.entries L.views 1208 ∧
      (LinkedCoreDepositInputs table u L pp pfl amount →
        PortfolioCommitGeometry u.mem (L.call.inv u) pfl →
        ∀ off : Nat, off < PflOff.size.toNat → off < 88 ∨ 96 ≤ off →
          t.mem (pfl.dataPtr + UInt64.ofNat off) = s.mem (pfl.dataPtr + UInt64.ofNat off)) := by
  obtain ⟨table, u, spec, _, _, _, _, _, _, h⟩ := deposit_tail_portfolio_credit layout valid len run
  exact ⟨table, u, spec, fun I G => (h I G).2.2⟩

/-- Trailing-market bytes outside all forwarded account windows survive the complete
    transfer tail, including stack staging and the actual syscall writeback. -/
theorem deposit_tail_byte_outside {s t : SvmState}
    {pp dex pfl owner token mint vault tp : AccountView} {amount : UInt64} {vData x : Ptr}
    (layout : DepositSupplyLayout s vData [dex, pfl, owner, token, mint, vault, tp])
    (above : STACK_MEM_HI.toNat ≤ x.toNat)
    (outside : ¬ CpiCommitted.CpiFoot s [dex, pfl, owner, token, mint, vault, tp] x)
    (run : depositTransferTail pp dex pfl owner token mint vault tp amount s = .ok () t) :
    t.mem x = s.mem x := by
  obtain ⟨table, u, frame, step, _, _, spec, _, _⟩ :=
    deposit_tail_spec layout.room layout.nonzero layout.headers run
  have lengths (a : AccountView) (ha : a ∈ [dex, pfl, owner, token, mint, vault, tp]) :=
    tail_header_len frame layout.room.2 (layout.headers a ha)
  have committed : t.mem x = table.mem x := by
    apply CpiCommitted.preserve_outside_cpiFoot spec.wire spec.frame
      (Nat.le_trans step.2 layout.room.2) above layout.headers
    · intro a ha
      rw [lengths a ha]
      exact layout.nowrap a ha
    · intro ⟨a, ha, low, high⟩
      apply outside
      refine ⟨a, ha, low, ?_⟩
      rwa [lengths a ha] at high
  exact committed.trans (frame_false_above frame (Nat.le_trans layout.room.2 above))

/-- Agreement on a valid account-memory span. The direction is post-state to pre-state. -/
structure RegionAgreement (s t : SvmState) (base len : Ptr) : Prop where
  valid : SpanValid base len
  bytes : memEqRange t.mem s.mem base len

namespace RegionAgreement

theorem subspan {s t : SvmState} {base len off width : Ptr}
    (h : RegionAgreement s t base len) (fit : off.toNat + width.toNat ≤ len.toNat) :
    RegionAgreement s t (base + off) width :=
  ⟨h.valid.subspan fit, fun x hx => h.bytes x (h.valid.inSpan_sub fit hx)⟩

theorem readU8 {s t : SvmState} {base len off : Ptr}
    (h : RegionAgreement s t base len) (fit : off.toNat + 1 ≤ len.toNat) :
    t.readU8 (base + off) = s.readU8 (base + off) :=
  readU8_eq_of_memEqRange (h.subspan fit).bytes

theorem readU32 {s t : SvmState} {base len off : Ptr}
    (h : RegionAgreement s t base len) (fit : off.toNat + 4 ≤ len.toNat) :
    t.readU32 (base + off) = s.readU32 (base + off) :=
  readU32_eq_of_memEqRange (h.valid.field_noWrap fit).2.1 (h.subspan fit).bytes

theorem readU64 {s t : SvmState} {base len off : Ptr}
    (h : RegionAgreement s t base len) (fit : off.toNat + 8 ≤ len.toNat) :
    t.readU64 (base + off) = s.readU64 (base + off) :=
  readU64_eq_of_memEqRange (h.valid.field_noWrap fit).2.1 (h.subspan fit).bytes

theorem readKey {s t : SvmState} {base len off : Ptr}
    (h : RegionAgreement s t base len) (fit : off.toNat + 32 ≤ len.toNat) :
    readPubkey t (base + off) = readPubkey s (base + off) :=
  readPubkey_eq_of_memEqRange (h.valid.field_noWrap fit).2.1 (h.subspan fit).bytes

end RegionAgreement

private theorem mem_at_nat_off {s t : SvmState} {base len x : Ptr}
    (valid : SpanValid base len) (hx : inSpan base len x)
    (h : t.mem (base + UInt64.ofNat (x.toNat - base.toNat)) =
      s.mem (base + UInt64.ofNat (x.toNat - base.toNat))) : t.mem x = s.mem x := by
  have addr : base + UInt64.ofNat (x.toNat - base.toNat) = x := by
    have := valid.2
    unfold inSpan at hx
    u64_arith
  rwa [addr] at h

private theorem linked_core_committed_header_preserved
    {s u t : SvmState} {L : CpiBufLayout} {perc pfl : AccountView}
    {ix : LeanSVM.ByteSlice} {reserve : Nat} {amount : UInt64}
    (I : LinkedCoreDepositInputs s u L perc pfl amount)
    (G : PortfolioHeaderGeometry u.mem (L.call.inv u) pfl (accKey s perc))
    (spec : CpiForwardSpec s u t L.call perc ix L.entries L.views reserve)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (valid : SpanValid pfl 88) :
    RegionAgreement s t pfl 88 := by
  have success := spec.ok.success
  rw [I.handler] at success
  obtain ⟨cs, ct, marshal, _, run, proposalEq⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok (accKey s perc) Core.dispatch defaultCpiHandler
      u.mem (proposal L.call u) (L.call.inv u) I.program success
  obtain ⟨CI, pflEq, _⟩ := I.inputs cs marshal
  have fields := marshalCpiCalleeState_fields marshal
  have policy : CpiPolicyAgave (bytesToPubkey cs.callerProgramId) cs.cpiHandler :=
    fields.2.2.2.2.2 ▸ defaultCpiHandler_satisfies_cpiPolicyAgave _
  have frame := core_collateral_nav_frame CI.unpack policy CI.room CI.transfer CI.tokenDisj
    (core_dispatch_deposit_is_handler CI.parseIx CI.opcode run)
  have h88 : (88 : Ptr).toNat = 88 := rfl
  have copied (n : Nat) (fit : n < 88) :
      t.mem (pfl + UInt64.ofNat n) = s.mem (pfl + UInt64.ofNat n) := by
    have addr : (pfl + UInt64.ofNat n).toNat = pfl.toNat + n :=
      u64_add_ofNat_toNat_noWrap (by have := valid.2
                                     omega)
    have orig := spec.wire.above (pfl + UInt64.ofNat n)
      (Nat.le_trans hi (addr ▸ Nat.le_trans valid.1 (Nat.le_add_right _ _)))
    rw [spec.ok.writeback (pfl + UInt64.ofNat n), proposalEq, G.target ct n fit]
    split
    · split
      · exact orig
      · have calleeInside : inSpan CI.pfl 88 (CI.pfl + UInt64.ofNat n) := by
          have := G.valid.2
          rw [pflEq]
          unfold inSpan
          u64_arith
        have kept : ct.mem (CI.pfl + UInt64.ofNat n) = cs.mem (CI.pfl + UInt64.ofNat n) := by
          apply frame.mem
          rintro (low | dirty)
          · have sp := fields.2.2.1
            have lower := calleeInside.1
            have validLo := G.valid.1
            rw [← pflEq] at validLo
            rw [sp] at low
            omega
          · exact G.separate cs marshal CI pflEq _ calleeInside dirty
        rw [← pflEq, kept, pflEq, G.source cs marshal n (by omega) fit]
        exact orig
    · exact orig
  refine ⟨valid, fun x hx => mem_at_nat_off valid hx (copied (x.toNat - pfl.toNat) ?_)⟩
  have := hx.1
  have := hx.2
  omega

/-- Convert the committed byte readback to any fitting region avoiding the capital word. -/
theorem portfolio_noncapital_region {s t : SvmState} {base off width : Ptr}
    (valid : SpanValid base PflOff.size)
    (fit : off.toNat + width.toNat ≤ PflOff.size.toNat)
    (outside : off.toNat + width.toNat ≤ 88 ∨ 96 ≤ off.toNat)
    (kept : ∀ n : Nat, n < PflOff.size.toNat → n < 88 ∨ 96 ≤ n →
      t.mem (base + UInt64.ofNat n) = s.mem (base + UInt64.ofNat n)) :
    RegionAgreement s t (base + off) width := by
  refine ⟨valid.subspan fit, fun x hx => ?_⟩
  have whole := valid.inSpan_sub fit hx
  have field := valid.field_noWrap fit
  have wl := whole.1
  have wu := whole.2
  have xl := hx.1
  have xu := hx.2
  rw [field.1] at xl xu
  exact mem_at_nat_off valid whole (kept (x.toNat - base.toNat) (by omega)
    (outside.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))))

/-- Every leg lies beyond capital, including all reserved bytes in the leg slot. -/
theorem portfolio_leg_region {s t : SvmState} {base j : Ptr}
    (valid : SpanValid base PflOff.size) (index : j.toNat < 8)
    (kept : ∀ n : Nat, n < PflOff.size.toNat → n < 88 ∨ 96 ≤ n →
      t.mem (base + UInt64.ofNat n) = s.mem (base + UInt64.ofNat n)) :
    RegionAgreement s t (base + PflOff.headerSize + j * PflOff.legStride) LegOff.size := by
  have mul : (j * PflOff.legStride).toNat = j.toNat * 104 :=
    toNat_mul_eq (by
      change j.toNat * 104 < 2 ^ 64
      omega)
  have off : (PflOff.headerSize + j * PflOff.legStride).toNat = 144 + j.toNat * 104 := by
    rw [toNat_add_eq, mul]
    · rfl
    · rw [mul]
      change 144 + j.toNat * 104 < 2 ^ 64
      omega
  rw [UInt64.add_assoc]
  exact portfolio_noncapital_region valid (by
    rw [off]
    change 144 + j.toNat * 104 + 104 ≤ 976
    omega)
    (Or.inr (by
      rw [off]
      omega)) kept

open Percolator.Verify.TypedVaultWithdrawFull in
/-- The complete live-market freshness predicate transports across preserved leg and market bytes. -/
theorem leg_market_fresh_preserved {s t : SvmState} {m : AccountView} {lp percKey curSlot : Ptr}
    {mode : UInt8} (header : RegionAgreement s t m 88)
    (market : RegionAgreement s t m.dataPtr MktOff.size)
    (leg : RegionAgreement s t lp LegOff.size) (program : RegionAgreement s t percKey 32)
    (f : LegMarketFresh m lp percKey curSlot mode s) : LegMarketFresh m lp percKey curSlot mode t := by
  have rSide {o1 o2 : Ptr} (h1 : o1.toNat + 8 ≤ MktOff.size.toNat) (h2 : o2.toNat + 8 ≤ MktOff.size.toNat) :
      t.readU64 (AccountView.dataPtr m + (if t.readU8 (lp + LegOff.side) == SIDE_LONG then o1 else o2)) =
      s.readU64 (AccountView.dataPtr m + (if s.readU8 (lp + LegOff.side) == SIDE_LONG then o1 else o2)) := by
    rw [leg.readU8 (off := LegOff.side) (by decide)]
    split
    · exact market.readU64 h1
    · exact market.readU64 h2
  have eOi := rSide (o1 := MktOff.oiLong) (o2 := MktOff.oiShort) (by decide) (by decide)
  have eRawS := rSide (o1 := MktOff.rawBasisLong) (o2 := MktOff.rawBasisShort) (by decide) (by decide)
  have eRaw := leg.readU64 (off := LegOff.rawBasis) (by decide)
  have eMk := market.readU64 (off := MktOff.markPrice) (by decide)
  have eMm := market.readU64 (off := MktOff.mmBps) (by decide)
  have eSt := market.readU8 (off := MktOff.status) (by decide)
  have eSlot := market.readU64 (off := MktOff.lastOracleSlot) (by decide)
  have ePost := leg.readU8 (off := LegOff.postOracle) (by decide)
  have eNd : t.readU8 m = s.readU8 m := by simpa only [UInt64.add_zero] using header.readU8 (off := 0) (by decide)
  have ePKey : readPubkey t percKey = readPubkey s percKey := by
    simpa only [UInt64.add_zero] using program.readKey (off := 0) (by decide)
  refine ⟨eNd ▸ f.nd,
    (header.readKey (off := ABI.accKeyOffset) (by decide)).trans
      (f.key.trans (leg.readKey (off := LegOff.market) (by decide)).symm),
    (header.readKey (off := ABI.accOwnerOffset) (by decide)).trans (f.own.trans ePKey.symm),
    (header.readU64 (off := ABI.accDataLenOffset) (by decide)).trans f.dlen,
    (market.readU32 (off := MktOff.magic) (by decide)).trans f.magic,
    (leg.readU64 (off := LegOff.entryK) (by decide)).trans
      (f.entryK.trans (rSide (o1 := MktOff.kLong) (o2 := MktOff.kShort) (by decide) (by decide)).symm),
    fun hst => by simpa only [eSt, eSlot, ePost] using f.fStrict (eSt ▸ hst),
    fun hlx => by simpa only [eSt, eSlot, ePost] using f.fLax (eSt ▸ hlx),
    by simpa only [eOi, eRawS, eRaw, eMk] using f.fit1,
    by simpa only [eOi, eRawS, eRaw, eMk, eMm] using f.fit2,
    by simpa only [eOi, eRawS, leg.readU64 (off := LegOff.cachedMm) (by decide), eRaw, eMk, eMm,
         market.readU64 (off := MktOff.minMm) (by decide)] using f.cachedMm⟩

open Percolator.Verify.TypedVaultWithdrawFull in
/-- Live freshness transports using precisely the non-capital portfolio and trailing-market bytes. -/
theorem portfolio_fresh_preserved {s t : SvmState} {base percKey slot : Ptr}
    {mkts : List AccountView} (valid : SpanValid base PflOff.size)
    (kept : ∀ n : Nat, n < PflOff.size.toNat → n < 88 ∨ 96 ≤ n →
      t.mem (base + UInt64.ofNat n) = s.mem (base + UInt64.ofNat n))
    (program : RegionAgreement s t percKey 32)
    (headers : ∀ m ∈ mkts, RegionAgreement s t m 88)
    (markets : ∀ m ∈ mkts, RegionAgreement s t m.dataPtr MktOff.size)
    (fresh : PflLegsFresh base percKey slot 1 mkts s) :
    PflLegsFresh base percKey slot 1 mkts t := by
  intro j hj active side
  have leg := portfolio_leg_region valid hj kept
  have ea := leg.readU8 (off := LegOff.active) (by decide)
  have es := leg.readU8 (off := LegOff.side) (by decide)
  rw [ea] at active
  rw [es] at side
  obtain ⟨refresh, bank, found, coherent⟩ := fresh j hj active side
  have er := leg.readU64 (off := LegOff.lastRefreshSlot) (by decide)
  have eb := leg.readU8 (off := LegOff.bankruptMark) (by decide)
  have ek := leg.readKey (off := LegOff.market) (by decide)
  have key (m : AccountView) (hm : m ∈ mkts) : accKey t m = accKey s m :=
    (headers m hm).readKey (off := ABI.accKeyOffset) (by decide)
  refine ⟨er.trans refresh, eb.trans bank, ?_, ?_⟩
  · obtain ⟨m, hm, matchKey⟩ := found
    exact ⟨m, hm, (key m hm).trans (matchKey.trans ek.symm)⟩
  · intro m hm matchKey
    have before : accKey s m = readPubkey s (base + PflOff.headerSize + j * PflOff.legStride +
        LegOff.market) := (key m hm).symm.trans (matchKey.trans ek)
    exact leg_market_fresh_preserved (headers m hm) (markets m hm) leg program (coherent m hm before)

open Percolator.Verify.TypedVaultWithdrawFull in
/-- Non-capital byte preservation also preserves the complete positive-PnL sum. -/
theorem portfolio_pnl_preserved {s t : SvmState} {base : Ptr}
    (valid : SpanValid base PflOff.size)
    (kept : ∀ n : Nat, n < PflOff.size.toNat → n < 88 ∨ 96 ≤ n →
      t.mem (base + UInt64.ofNat n) = s.mem (base + UInt64.ofNat n)) :
    ∀ idx : Nat, posPnlFrom base t idx = posPnlFrom base s idx := by
  intro idx
  by_cases inside : idx < 8
  · rw [posPnlFrom_lt8 base t inside, posPnlFrom_lt8 base s inside]
    have leg := portfolio_leg_region valid (by u64_arith : (UInt64.ofNat idx).toNat < 8) kept
    rw [leg.readU8 (off := LegOff.active) (by decide),
      leg.readU64 (off := LegOff.posPnl) (by decide), portfolio_pnl_preserved valid kept (idx + 1)]
  · rw [posPnlFrom_ge8 base t (by omega), posPnlFrom_ge8 base s (by omega)]
termination_by idx => 8 - idx

/-- Exact NAV reevaluation after a collateral credit. Freshness premises concern the finite
    leg and market reads, rather than assuming that the post-state NAV reader succeeds. -/
theorem loadFreshPvNav_of_fresh_credit
    {s s1 : SvmState} {vData mCtx slot : Ptr} {pfl perc : AccountView}
    {mkts : List AccountView} {navDep amount : UInt64}
    (key : readPubkey s1 pfl.keyPtr = readPubkey s1 (vData + PvOff.vaultPortfolio))
    (owner : readPubkey s1 pfl.ownerPtr = readPubkey s1 perc.keyPtr)
    (len : s1.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (magic : s1.readU32 (pfl.dataPtr + PflOff.magic) = MAGIC_PORTFOLIO)
    (pflMem : WireAuto.CpiBufAuto.inAccMem pfl.dataPtr PflOff.size.toNat)
    (percMem : WireAuto.CpiBufAuto.inAccMem perc.keyPtr 32)
    (headers : ∀ m ∈ mkts, WireAuto.CpiBufAuto.inAccMem m 88)
    (markets : ∀ m ∈ mkts, WireAuto.CpiBufAuto.inAccMem m.dataPtr MktOff.size.toNat)
    (count : mkts.length ≤ 8)
    (ctxBound : mCtx.toNat + 24 ≤ STACK_MEM_HI.toNat)
    (ctxAbove : s1.stackSp.toNat ≤ mCtx.toNat)
    (room : MathSpecs.StackRoom s1 192)
    (ctxStart : s1.readU64 (mCtx + 0) =
      Percolator.Verify.TypedVaultWithdrawFull.trailStartOf mkts)
    (ctxKey : s1.readU64 (mCtx + 8) = perc.keyPtr)
    (ctxCount : s1.readU64 (mCtx + 16) = UInt64.ofNat mkts.length)
    (cursors : Percolator.Verify.TypedVaultWithdrawFull.TrailCursors
      (Percolator.Verify.TypedVaultWithdrawFull.trailStartOf mkts) mkts s1)
    (nondup : ∀ m ∈ mkts, s1.readU8 m = ABI.nonDupMarker)
    (fresh : Percolator.Verify.TypedVaultWithdrawFull.PflLegsFresh
      pfl.dataPtr perc.keyPtr slot 1 mkts s1)
    (pnl : Percolator.Verify.TypedVaultWithdrawFull.posPnlFrom pfl.dataPtr s1 0 = 0)
    (nav : navDep.toNat = (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
      (s.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat)
    (credit : (s1.readU64 (pfl.dataPtr + PflOff.capital)).toNat =
      (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat + amount.toNat)
    (locked : s1.readU64 (pfl.dataPtr + PflOff.totalLockedMm) =
      s.readU64 (pfl.dataPtr + PflOff.totalLockedMm))
    (fit : navDep.toNat + amount.toNat < 2 ^ 64) :
    ∃ t, loadFreshPvNav vData pfl perc mCtx slot 1 s1 =
      .ok (navDep + amount, navDep + amount) t := by
  obtain ⟨t, scan, frame⟩ :=
    Percolator.Verify.TypedVaultWithdrawFull.scanPvPflPosPnlLoop_ok
      pflMem percMem headers markets count ctxBound 8 0 0 s1 rfl ctxAbove room
      ctxStart ctxKey ctxCount cursors nondup fresh (by
        simp only [UInt64.toNat_zero, pnl, Nat.add_zero]
        decide)
  have scanZero : scanPvPflPosPnlLoop pfl.dataPtr mCtx slot 0 0 1 s1 = .ok 0 t := by
    simpa only [pnl, UInt64.toNat_zero, Nat.add_zero, show UInt64.ofNat 0 = (0 : UInt64) from rfl] using scan
  have cap := frame.readU64 (WireAuto.CpiBufAuto.inAccMem_sub pflMem (off := PflOff.capital) (w := 8) (by decide))
  have mm := frame.readU64 (WireAuto.CpiBufAuto.inAccMem_sub pflMem (off := PflOff.totalLockedMm) (w := 8) (by decide))
  have bound : (t.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
      (t.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat < 2 ^ 64 := by
    rw [cap, mm, credit, locked]
    omega
  have value : t.readU64 (pfl.dataPtr + PflOff.capital) +
      t.readU64 (pfl.dataPtr + PflOff.totalLockedMm) = navDep + amount := by
    apply UInt64.toNat_inj.mp
    rw [toNat_add_eq bound, toNat_add_eq fit, cap, mm, credit, locked]
    omega
  exact ⟨t, by simpa only [value] using loadFreshPvNav_of_scan_zero key owner len magic scanZero bound⟩

open Percolator.Verify.TypedVaultWithdrawFull in
/-- Finite account and leg conditions consumed by the strict NAV scan. -/
structure NavScanInputs (s : SvmState) (vData : Ptr) (pfl perc : AccountView)
    (mkts : List AccountView) (slot : Ptr) : Prop where
  key : readPubkey s pfl.keyPtr = readPubkey s (vData + PvOff.vaultPortfolio)
  owner : readPubkey s pfl.ownerPtr = readPubkey s perc.keyPtr
  len : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size
  magic : s.readU32 (pfl.dataPtr + PflOff.magic) = MAGIC_PORTFOLIO
  pflMem : WireAuto.CpiBufAuto.inAccMem pfl.dataPtr PflOff.size.toNat
  percMem : WireAuto.CpiBufAuto.inAccMem perc.keyPtr 32
  headers : ∀ m ∈ mkts, WireAuto.CpiBufAuto.inAccMem m 88
  markets : ∀ m ∈ mkts, WireAuto.CpiBufAuto.inAccMem m.dataPtr MktOff.size.toNat
  count : mkts.length ≤ 8
  nondup : ∀ m ∈ mkts, s.readU8 m = ABI.nonDupMarker
  fresh : PflLegsFresh pfl.dataPtr perc.keyPtr slot 1 mkts s
  pnl : posPnlFrom pfl.dataPtr s 0 = 0

open Percolator.Verify.TypedVaultWithdrawFull in
/-- The initialized market-context words and stack room for a strict NAV call. -/
structure NavContextInputs (s : SvmState) (mCtx : Ptr) (perc : AccountView)
    (mkts : List AccountView) : Prop where
  bound : mCtx.toNat + 24 ≤ STACK_MEM_HI.toNat
  above : s.stackSp.toNat ≤ mCtx.toNat
  room : MathSpecs.StackRoom s 192
  start : s.readU64 (mCtx + 0) = trailStartOf mkts
  key : s.readU64 (mCtx + 8) = perc.keyPtr
  count : s.readU64 (mCtx + 16) = UInt64.ofNat mkts.length
  cursors : TrailCursors (trailStartOf mkts) mkts s

/-- The account bytes needed for replay, deliberately excluding the credited capital word. -/
structure NavByteAgreement (s t : SvmState) (vData : Ptr) (pfl perc : AccountView)
    (mkts : List AccountView) : Prop where
  valid : SpanValid pfl.dataPtr PflOff.size
  portfolio : ∀ n : Nat, n < PflOff.size.toNat → n < 88 ∨ 96 ≤ n →
    t.mem (pfl.dataPtr + UInt64.ofNat n) = s.mem (pfl.dataPtr + UInt64.ofNat n)
  header : RegionAgreement s t pfl 88
  vaultKey : RegionAgreement s t (vData + PvOff.vaultPortfolio) 32
  program : RegionAgreement s t perc.keyPtr 32
  headers : ∀ m ∈ mkts, RegionAgreement s t m 88
  markets : ∀ m ∈ mkts, RegionAgreement s t m.dataPtr MktOff.size

/-- Rebuild all strict scan conditions from the preserved byte regions. -/
theorem NavScanInputs.preserved {s t : SvmState} {vData slot : Ptr}
    {pfl perc : AccountView} {mkts : List AccountView}
    (I : NavScanInputs s vData pfl perc mkts slot)
    (A : NavByteAgreement s t vData pfl perc mkts) : NavScanInputs t vData pfl perc mkts slot := by
  have magic := portfolio_noncapital_region A.valid (off := PflOff.magic) (width := 4)
    (by decide) (Or.inl (by decide)) A.portfolio
  have vk : readPubkey t (vData + PvOff.vaultPortfolio) = readPubkey s (vData + PvOff.vaultPortfolio) := by
    simpa only [UInt64.add_zero] using A.vaultKey.readKey (off := 0) (by decide)
  have pk : readPubkey t perc.keyPtr = readPubkey s perc.keyPtr := by
    simpa only [UInt64.add_zero] using A.program.readKey (off := 0) (by decide)
  have mag : t.readU32 (pfl.dataPtr + PflOff.magic) = s.readU32 (pfl.dataPtr + PflOff.magic) := by
    simpa only [UInt64.add_zero] using magic.readU32 (off := 0) (by decide)
  refine ⟨(A.header.readKey (off := ABI.accKeyOffset) (by decide)).trans (I.key.trans vk.symm),
    (A.header.readKey (off := ABI.accOwnerOffset) (by decide)).trans (I.owner.trans pk.symm),
    (A.header.readU64 (off := ABI.accDataLenOffset) (by decide)).trans I.len, mag.trans I.magic,
    I.pflMem, I.percMem, I.headers, I.markets, I.count, fun m hm => ?_,
    portfolio_fresh_preserved A.valid A.portfolio A.program A.headers A.markets I.fresh,
    (portfolio_pnl_preserved A.valid A.portfolio 0).trans I.pnl⟩
  have rd : t.readU8 m = s.readU8 m := by
    simpa only [UInt64.add_zero] using (A.headers m hm).readU8 (off := 0) (by decide)
  exact rd.trans (I.nondup m hm)

open Percolator.Verify.TypedVaultWithdrawFull in
/-- Allocate and initialize the same three context words used by the deposit pricing prefix. -/
def freshNavContext (perc : AccountView) (mkts : List AccountView) : SolanaM Ptr := do
  let ctx ← stackAlloc 24
  storeU64 ctx 0 (trailStartOf mkts)
  storeU64 ctx 8 perc.keyPtr
  storeU64 ctx 16 (UInt64.ofNat mkts.length)
  pure ctx

/-- A fresh NAV evaluation owns its context, including when the initial stack is empty. -/
def evalFreshPvNav (vData : Ptr) (pfl perc : AccountView) (mkts : List AccountView)
    (slot : UInt64) : SolanaM (UInt64 × UInt64) := do
  let ctx ← freshNavContext perc mkts
  loadFreshPvNav vData pfl perc ctx slot 1

open Percolator.Verify.TypedVaultWithdrawFull in
private theorem freshNavContext_spec {s t : SvmState} {perc : AccountView}
    {mkts : List AccountView} {ctx : Ptr}
    (room : MathSpecs.StackRoom s 216)
    (cursors : TrailCursors (trailStartOf mkts) mkts s)
    (headers : ∀ m ∈ mkts, WireAuto.CpiBufAuto.inAccMem m 88)
    (run : freshNavContext perc mkts s = .ok ctx t) :
    SymFrame (fun _ => False) s t ∧ NavContextInputs t ctx perc mkts := by
  unfold freshNavContext at run
  svm_symexec run
  have frame : SymFrame (fun _ => False) s t := by svm_frame_close
  subst ctx
  have sp : t.stackSp = ctx_1 := by
    rw [hs₄, hs₃, hs₂, hs₁]
    rfl
  have := halloc
  have := room.1
  have := room.2
  refine ⟨frame, by u64_arith, sp ▸ Nat.le_refl _,
    ⟨by rw [sp]
        omega,
     by rw [sp]
        omega⟩,
    by svm_frame_close, by svm_frame_close, by svm_frame_close,
    TrailCursors.mem_frame (frame.to_memStackOr room.2) mkts headers (fun _ _ _ _ h => h) cursors⟩

/-- Stack scratch writes preserve any account region. -/
private theorem stack_region {s t : SvmState} {base len : Ptr}
    (frame : SymFrame (fun _ => False) s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (valid : SpanValid base len) : RegionAgreement s t base len :=
  ⟨valid, fun _ hx => frame_false_above frame (Nat.le_trans hi (Nat.le_trans valid.1 hx.1))⟩

/-- Reevaluate NAV on the actual credited state using byte preservation to replay all
    finite validation and scan conditions. Only capital changes, by the exact deposit amount. -/
theorem loadFreshPvNav_post_deposit
    {s s1 : SvmState} {vData mCtx slot : Ptr} {pfl perc : AccountView}
    {mkts : List AccountView} {navDep amount : UInt64}
    (I : NavScanInputs s vData pfl perc mkts slot)
    (A : NavByteAgreement s s1 vData pfl perc mkts)
    (C : NavContextInputs s1 mCtx perc mkts)
    (nav : navDep.toNat = (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
      (s.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat)
    (credit : (s1.readU64 (pfl.dataPtr + PflOff.capital)).toNat =
      (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat + amount.toNat)
    (fit : navDep.toNat + amount.toNat < 2 ^ 64) :
    ∃ t, loadFreshPvNav vData pfl perc mCtx slot 1 s1 =
      .ok (navDep + amount, navDep + amount) t := by
  have post := I.preserved A
  have region := portfolio_noncapital_region A.valid (off := PflOff.totalLockedMm) (width := 8)
    (by decide) (Or.inl (by decide)) A.portfolio
  have locked : s1.readU64 (pfl.dataPtr + PflOff.totalLockedMm) =
      s.readU64 (pfl.dataPtr + PflOff.totalLockedMm) := by
    simpa only [UInt64.add_zero] using region.readU64 (off := 0) (by decide)
  exact loadFreshPvNav_of_fresh_credit post.key post.owner post.len post.magic
    post.pflMem post.percMem post.headers post.markets post.count C.bound C.above C.room
    C.start C.key C.count C.cursors post.nondup post.fresh post.pnl nav credit locked fit

open Percolator.Verify.TypedVaultWithdrawFull in
/-- Fresh context allocation preserves all validation and finite freshness inputs. -/
theorem evalFreshPvNav_of_scan {s : SvmState} {vData slot : Ptr}
    {pfl perc : AccountView} {mkts : List AccountView} {nav : UInt64}
    (I : NavScanInputs s vData pfl perc mkts slot)
    (header : SpanValid pfl 88)
    (vaultKey : SpanValid (vData + PvOff.vaultPortfolio) 32)
    (room : MathSpecs.StackRoom s 216)
    (cursors : TrailCursors (trailStartOf mkts) mkts s)
    (value : nav.toNat = (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
      (s.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat) :
    ∃ t, evalFreshPvNav vData pfl perc mkts slot s = .ok (nav, nav) t := by
  obtain ⟨ctx, u, run⟩ : ∃ ctx t, freshNavContext perc mkts s = .ok ctx t := ⟨_, _, rfl⟩
  obtain ⟨frame, C⟩ := freshNavContext_spec room cursors I.headers run
  have region : ∀ {base len}, SpanValid base len → RegionAgreement s u base len := stack_region frame room.2
  have valid : SpanValid pfl.dataPtr PflOff.size := I.pflMem
  have A : NavByteAgreement s u vData pfl perc mkts :=
    ⟨valid, fun n hn _ => (region valid).bytes _ (portfolio_byte_in_span valid hn),
      region header, region vaultKey, region I.percMem,
      fun m hm => region (I.headers m hm), fun m hm => region (I.markets m hm)⟩
  have cap := (region valid).readU64 (off := PflOff.capital) (by decide)
  obtain ⟨t, navRun⟩ := loadFreshPvNav_post_deposit (amount := 0) I A C value
    (by simp only [cap, UInt64.toNat_zero, Nat.add_zero])
    (by simpa only [UInt64.toNat_zero, Nat.add_zero] using nav.toNat_lt)
  refine ⟨t, ?_⟩
  unfold evalFreshPvNav
  rw [bind_at run]
  simpa only [UInt64.add_zero] using navRun

private theorem RegionAgreement.nextCursor {s t : SvmState} {a nxt : AccountView}
    (A : RegionAgreement s t a 88) (run : nextCursor a s = .ok nxt s) :
    nextCursor a t = .ok nxt t :=
  LinkedCpiAuto.nextCursor_of_hdr_agree
    (by simpa only [SvmState.readU8, UInt64.add_zero] using A.readU8 (off := 0) (by decide))
    (fun _ => A.readU64 (off := ABI.accDataLenOffset) (by decide)) run

open Percolator.Verify.TypedVaultWithdrawFull in
private theorem trailCursors_preserved {s t : SvmState} {cur : Ptr} {mkts : List AccountView}
    (headers : ∀ m ∈ mkts, RegionAgreement s t m 88)
    (cursors : TrailCursors cur mkts s) : TrailCursors cur mkts t := by
  induction mkts generalizing cur with
  | nil => trivial
  | cons m rest ih =>
    cases rest with
    | nil => exact cursors
    | cons m' tail =>
      refine ⟨cursors.1, (headers m (by simp)).nextCursor cursors.2.1, ?_⟩
      exact ih (fun x hx => headers x (List.mem_cons_of_mem _ hx)) cursors.2.2

open Percolator.OracleAdapter in
private theorem oracle_pure (feed : AccountView) (a b c : Ptr) (ft : UInt8) (p q : Bool) (m cs ct : UInt64) :
    PureM (parseOracleFeed feed a b c ft p q m cs ct) := by
  unfold parseOracleFeed scaleU128ToE6 scaleU64ToE6Ceil scaleU64ToE6 divU128By64Ceil divU128By64
  dsimp only
  repeat'
    first
    | exact SvmPeel.PureOp.pureM
    | refine PureM.bind SvmPeel.PureOp.pureM fun _ => ?_
    | refine PureM.ite _ (fun _ => ?_) fun _ => ?_

private theorem pair_frame {vData ammData : Ptr} {perc mkt feed : AccountView}
    {slot ts : UInt64} {s t : SvmState} (room : 8 ≤ s.stackSp.toNat)
    (h : pvDepositPairAligned vData ammData perc mkt feed slot ts false s = .ok () t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 8 := by
  haveI : ∀ feed key owner fid kind pin stale age slot ts,
      SvmPeel.PureOp (OracleAdapter.parseOracleFeed feed key owner fid kind pin stale age slot ts) :=
    fun f k o i t p st a sl ts => ⟨oracle_pure f k o i t p st a sl ts⟩
  haveI : ∀ d mid idx count, SvmPeel.PureOp (OracleAmmMatcher.findAmmMarketSlotLoop d mid idx count) :=
    fun d m i c => ⟨Percolator.Verify.TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop d m i c⟩
  unfold pvDepositPairAligned at h
  svm_symexec h using [PercolatorVault.requireNonDup]
  exact ⟨by svm_frame_close, hstack⟩

private theorem pairs_frame {vData ammData : Ptr} {perc : AccountView}
    {mc fc rem slot ts : UInt64} {s t : SvmState}
    (room : 8 * rem.toNat ≤ s.stackSp.toNat)
    (h : pvDepositPairsLoop vData ammData perc mc fc rem slot ts false s = .ok () t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t (8 * rem.toNat) := by
  generalize hn : rem.toNat = n at *
  induction n using Nat.strongRecOn generalizing rem mc fc s t with
  | ind n ih =>
    rw [pvDepositPairsLoop] at h
    svm_symexec +split h using [pair_frame]
    all_goals first
      | exact ⟨by svm_frame_close, by simpa only [hpost] using MathSpecs.StackStep.refl s _⟩
      | have hp := UInt64.lt_iff_toNat_lt.mp ‹rem > 0›
        have next : (rem - 1).toNat = rem.toNat - 1 :=
          toNat_sub_eq (by
            change 1 ≤ rem.toNat
            omega)
        obtain ⟨hRF, hRS⟩ := ih _ (by omega) h rfl (by
          have hs := hstack.1
          omega)
        exact ⟨by svm_frame_close, (hstack.trans hRS).mono (by omega)⟩

private theorem skip_pure (cur rem : UInt64) : PureM (pvSkipAccounts cur rem) := by
  intro s result t h
  induction cur, rem using pvSkipAccounts.induct generalizing s result t with
  | case1 cur rem hp ih =>
    rw [pvSkipAccounts] at h
    svm_symexec h
    exact ih nxt s result t h
  | case2 cur rem hp =>
    rw [pvSkipAccounts] at h
    svm_symexec h
    exact hpost

private theorem spot_frame {vData mCtx : Ptr} {pfl perc : AccountView} {s t : SvmState}
    (room : 40 + 8 * (s.readU64 (mCtx + 16)).toNat ≤ s.stackSp.toNat)
    (h : pvCheckDepositSpotAligned vData pfl perc mCtx false s = .ok () t) :
    SymFrame (fun _ => False) s t ∧
      MathSpecs.StackStep s t (40 + 8 * (s.readU64 (mCtx + 16)).toNat) := by
  haveI : ∀ cur rem, SvmPeel.PureOp (pvSkipAccounts cur rem) := fun c r => ⟨skip_pure c r⟩
  unfold pvCheckDepositSpotAligned at h
  svm_symexec +split h using [PercolatorVault.requireNonDup, OracleAdapter.getClockSlotAndTs]
  all_goals first
    | exact ⟨by svm_frame_close, by simpa only [hpost] using MathSpecs.StackStep.refl s _⟩
    | obtain ⟨hRF, hRS⟩ := pairs_frame (by
        have := hstack.1
        omega) h
      exact ⟨by svm_frame_close, (hstack.trans hRS).mono (by omega)⟩

private theorem receipt_frame {vault receipt depositor : AccountView} {magic : UInt32}
    {s t : SvmState} (valid : SpanValid (dataPtr receipt) PvRecOff.size)
    (h : depositReceiptBranch vault receipt depositor magic s = .ok () t) :
    SymFrame (inSpan (dataPtr receipt) PvRecOff.size) s t ∧ MathSpecs.StackStep s t 0 := by
  unfold depositReceiptBranch at h
  svm_symexec +split h using [Percolator.Verify.TypedVaultAmmRewards.pvInitDepositReceipt]
  all_goals
    refine ⟨by svm_frame_close, ?_⟩
    first | exact hstack
          | simpa only [hpost] using MathSpecs.StackStep.refl s 0

private theorem clock_frame {s t : SvmState} {slot : UInt64} (room : 40 ≤ s.stackSp.toNat)
    (h : PercolatorVault.getClockSlot s = .ok slot t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 40 := by
  unfold PercolatorVault.getClockSlot at h
  svm_symexec h
  exact ⟨by svm_frame_close, hstack⟩

private theorem context_frame {s t : SvmState} {n ctx : UInt64} {perc : AccountView}
    (room : 24 ≤ s.stackSp.toNat)
    (h : Percolator.Verify.TypedVaultAmmRewards.pvNavCtx n perc s = .ok ctx t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 24 ∧
      ctx = s.stackSp - 24 ∧ t.stackSp = ctx ∧ t.readU64 (ctx + 16) = n := by
  unfold Percolator.Verify.TypedVaultAmmRewards.pvNavCtx
    Percolator.Verify.TypedVaultAmmRewards.withNavCtx at h
  svm_symexec +split h
  all_goals
    subst ctx
    refine ⟨by svm_frame_close, hstack, hctx_1, ?_, by svm_frame_close⟩
    rw [hs₄, hs₃, hs₂, hs₁]
    rfl

private theorem pricing_prefix_frame
    {s ready sC sM pre navOut aligned : SvmState}
    {vault receipt depositor pfl perc : AccountView} {n nMkts mCtx slot nav : UInt64}
    (layout : DepositReadLayout s vault receipt pfl) (count : nMkts.toNat ≤ 8)
    (hReceipt : depositReceiptBranch vault receipt depositor
      (s.readU32 (dataPtr receipt + PvRecOff.magic)) s = .ok () ready)
    (hClock : PercolatorVault.getClockSlot ready = .ok slot sC)
    (hCount : pvDepositMktCount vault.dataPtr pfl n sC = .ok nMkts sM)
    (hCtx : Percolator.Verify.TypedVaultAmmRewards.pvNavCtx nMkts perc sM = .ok mCtx pre)
    (hNav : loadFreshPvNav vault.dataPtr pfl perc mCtx slot 1 pre = .ok (nav, nav) navOut)
    (hSpot : pvCheckDepositSpotAligned vault.dataPtr pfl perc mCtx false navOut = .ok () aligned) :
    SymFrame (inSpan receipt.dataPtr PvRecOff.size) s aligned := by
  have rm := layout.room
  obtain ⟨rF, rS⟩ := receipt_frame layout.receiptValid hReceipt
  have rSp := rS.1
  obtain ⟨cF, cS⟩ := clock_frame (by omega) hClock
  have cSp := cS.1
  have same : sM = sC := SvmPeel.PureOp.pureM (m := pvDepositMktCount vault.dataPtr pfl n) sC nMkts sM hCount
  subst sM
  obtain ⟨xF, xS, xAddr, xSp, xCount⟩ := context_frame (by omega) hCtx
  have xSp_le := xS.1
  obtain ⟨nF, nS⟩ := nav_frame (by omega) hNav
  have nSp := nS.1
  have navCount : navOut.readU64 (mCtx + 16) = nMkts :=
    (frame_false_u64 nF (by
      rw [xSp]
      u64_arith) (by u64_arith)).trans xCount
  obtain ⟨aF, _⟩ := spot_frame (by
    rw [navCount]
    omega) hSpot
  exact (((rF.trans_false_right cF).trans_false_right xF).trans_false_right nF).trans_false_right aF

structure DepositPricingTrace (input : Ptr) (s : SvmState) where
  n : UInt64
  vault : AccountView
  ix : LeanSVM.ByteSlice
  progId : Ptr
  receipt : AccountView
  (pfl perc depositor token dex mint dexVault tokProg : AccountView)
  (mCtx nMkts slot nav : UInt64)
  (ready clock counted pre navOut aligned : SvmState)
  parse : Input.parseIxOnly input s = .ok (n, vault, ix, progId) s
  cursor : nextCursor vault s = .ok receipt s
  cursor1 : nextCursor receipt s = .ok depositor s
  cursor2 : nextCursor depositor s = .ok token s
  cursor3 : nextCursor token s = .ok dex s
  cursor4 : nextCursor dex s = .ok pfl s
  cursor5 : nextCursor pfl s = .ok mint s
  cursor6 : nextCursor mint s = .ok dexVault s
  cursor7 : nextCursor dexVault s = .ok tokProg s
  cursor8 : nextCursor tokProg s = .ok perc s
  receiptRun : depositReceiptBranch vault receipt depositor
    (s.readU32 (receipt.dataPtr + PvRecOff.magic)) s = .ok () ready
  clockRun : PercolatorVault.getClockSlot ready = .ok slot clock
  countRun : pvDepositMktCount vault.dataPtr pfl n clock = .ok nMkts counted
  contextRun : Percolator.Verify.TypedVaultAmmRewards.pvNavCtx nMkts perc counted = .ok mCtx pre
  navRun : loadFreshPvNav vault.dataPtr pfl perc mCtx slot 1 pre = .ok (nav, nav) navOut
  spotRun : pvCheckDepositSpotAligned vault.dataPtr pfl perc mCtx false navOut = .ok () aligned

/-- Account regions read by fresh NAV outside the portfolio data. -/
def NavExternalByte (vData : Ptr) (_pfl perc : AccountView) (mkts : List AccountView) (x : Ptr) : Prop :=
  inSpan (vData + PvOff.vaultPortfolio) 32 x ∨ inSpan perc.keyPtr 32 x ∨
    ∃ m ∈ mkts, inSpan m 88 x ∨ inSpan m.dataPtr MktOff.size x

/-- Address separation for replay through receipt updates and committed account windows. -/
structure DepositNavGeometry {input : Ptr} {s : SvmState} (T : DepositPricingTrace input s)
    (post : SvmState) (mkts : List AccountView) : Prop where
  header : SpanValid T.pfl 88
  vaultKey : SpanValid (T.vault.dataPtr + PvOff.vaultPortfolio) 32
  receipt : ∀ x, inSpan T.pfl.dataPtr PflOff.size x ∨ inSpan T.pfl 88 x ∨
    NavExternalByte T.vault.dataPtr T.pfl T.perc mkts x → ¬ inSpan T.receipt.dataPtr PvRecOff.size x
  vault : ∀ x, inSpan T.pfl.dataPtr PflOff.size x ∨ inSpan T.pfl 88 x ∨
    NavExternalByte T.vault.dataPtr T.pfl T.perc mkts x →
    ¬ (inSpan (T.vault.dataPtr + PvOff.totalShares) 8 x ∨
      inSpan (T.vault.dataPtr + PvOff.totalDeposited) 8 x)
  forwarded : ∀ x, NavExternalByte T.vault.dataPtr T.pfl T.perc mkts x →
    ¬ CpiCommitted.CpiFoot post [T.dex, T.pfl, T.depositor, T.token, T.mint, T.dexVault, T.tokProg] x

theorem before_transfer_frame {input : Ptr} {s pre post : SvmState}
    (T : DepositPricingTrace input s) (layout : DepositReadLayout s T.vault T.receipt T.pfl)
    (count : T.nMkts.toNat ≤ 8) (room : 8 ≤ T.aligned.stackSp.toNat)
    {amount shares minted total : UInt64}
    (mint : Math.mulDiv64 amount shares T.nav T.aligned = .ok minted pre)
    (applied : pvApplyDepositReceipt T.receipt.dataPtr T.vault.dataPtr
      (s.readU32 (T.receipt.dataPtr + PvRecOff.magic) != 0) T.slot amount minted total pre = .ok () post) :
    SymFrame (fun x => inSpan T.receipt.dataPtr PvRecOff.size x ∨
      inSpan (T.vault.dataPtr + PvOff.totalShares) 8 x ∨
      inSpan (T.vault.dataPtr + PvOff.totalDeposited) 8 x) s post := by
  have pricingFrame := pricing_prefix_frame layout count T.receiptRun T.clockRun T.countRun
    T.contextRun T.navRun T.spotRun
  have mul := SymFrame.of_mulDiv64 room mint
  have hr := layout.receiptValid
  have hv := layout.vaultValid
  have update : SymFrame (fun x => inSpan T.receipt.dataPtr PvRecOff.size x ∨
      inSpan (T.vault.dataPtr + PvOff.totalShares) 8 x ∨
      inSpan (T.vault.dataPtr + PvOff.totalDeposited) 8 x) pre post := by
    unfold pvApplyDepositReceipt at applied
    svm_symexec +split applied using [accruePvReceipt]
    all_goals svm_frame_close
  exact ((pricingFrame.trans_false_right mul).trans update).weaken fun _ h => h.elim Or.inl id

private theorem nav_agreement_of_transfer {input : Ptr} {s post t : SvmState}
    (T : DepositPricingTrace input s) {mkts : List AccountView}
    (layout : DepositReadLayout s T.vault T.receipt T.pfl)
    (supply : DepositSupplyLayout post T.vault.dataPtr
      [T.dex, T.pfl, T.depositor, T.token, T.mint, T.dexVault, T.tokProg])
    (scan : NavScanInputs s T.vault.dataPtr T.pfl T.perc mkts T.slot)
    (geo : DepositNavGeometry T post mkts)
    (beforeRoom : MathSpecs.StackRoom s 216)
    (pricingFrame : SymFrame (fun x => inSpan T.receipt.dataPtr PvRecOff.size x ∨
      inSpan (T.vault.dataPtr + PvOff.totalShares) 8 x ∨
      inSpan (T.vault.dataPtr + PvOff.totalDeposited) 8 x) s post)
    (run : depositTransferTail T.perc T.dex T.pfl T.depositor T.token T.mint T.dexVault T.tokProg
      (s.readU64 (T.ix.ptr + 1)) post = .ok () t)
    (header : RegionAgreement post t T.pfl 88)
    (portfolio : ∀ n : Nat, n < PflOff.size.toNat → n < 88 ∨ 96 ≤ n →
      t.mem (T.pfl.dataPtr + UInt64.ofNat n) = post.mem (T.pfl.dataPtr + UInt64.ofNat n)) :
    NavByteAgreement s t T.vault.dataPtr T.pfl T.perc mkts := by
  have before (x : Ptr) (above : STACK_MEM_HI.toNat ≤ x.toNat)
      (read : inSpan T.pfl.dataPtr PflOff.size x ∨ inSpan T.pfl 88 x ∨
        NavExternalByte T.vault.dataPtr T.pfl T.perc mkts x) : post.mem x = s.mem x := by
    apply pricingFrame.mem x
    rintro (low | receipt | vault)
    · have hi := beforeRoom.2
      have gap : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    · exact geo.receipt x read receipt
    · exact geo.vault x read vault
  have region {base len : Ptr} (valid : SpanValid base len)
      (read : ∀ x, inSpan base len x → NavExternalByte T.vault.dataPtr T.pfl T.perc mkts x) :
      RegionAgreement s t base len :=
    ⟨valid, fun x hx =>
      (deposit_tail_byte_outside supply (Nat.le_trans valid.1 hx.1) (geo.forwarded x (read x hx)) run).trans
        (before x (Nat.le_trans valid.1 hx.1) (Or.inr (Or.inr (read x hx))))⟩
  refine ⟨layout.portfolioValid, fun n fit outside => ?_, ⟨geo.header, fun x hx =>
      (header.bytes x hx).trans (before x (Nat.le_trans geo.header.1 hx.1) (Or.inr (Or.inl hx)))⟩,
    region geo.vaultKey (fun _ h => Or.inl h),
    region ⟨scan.percMem.1, scan.percMem.2⟩ (fun _ h => Or.inr (Or.inl h)),
    fun m hm => region ⟨(scan.headers m hm).1, (scan.headers m hm).2⟩ (fun _ h => Or.inr (Or.inr ⟨m, hm, Or.inl h⟩)),
    fun m hm => region ⟨(scan.markets m hm).1, (scan.markets m hm).2⟩ (fun _ h => Or.inr (Or.inr ⟨m, hm, Or.inr h⟩))⟩
  exact (portfolio n fit outside).trans (before _
    (Nat.le_trans layout.portfolioValid.1 (portfolio_byte_in_span layout.portfolioValid fit).1)
    (Or.inl (portfolio_byte_in_span layout.portfolioValid fit)))

private theorem dispatch_pricing_mint {input : Ptr} {s s1 : SvmState}
    (T : DepositPricingTrace input s)
    (op : s.readU8 (T.ix.ptr + 0) = 2)
    (run : PercolatorVault.dispatch input s = .ok () s1)
    (layout : DepositReadLayout s T.vault T.receipt T.pfl)
    (count : T.nMkts.toNat ≤ 8) (room : 8 ≤ T.aligned.stackSp.toNat) :
    T.aligned.readU64 (T.vault.dataPtr + PvOff.totalShares) =
      s.readU64 (T.vault.dataPtr + PvOff.totalShares) ∧
    ∃ (m total : UInt64) (mintState postState : SvmState),
      pvApplyDepositReceipt T.receipt.dataPtr T.vault.dataPtr
        (s.readU32 (T.receipt.dataPtr + PvRecOff.magic) != 0) T.slot
        (s.readU64 (T.ix.ptr + 1)) m total mintState = .ok () postState ∧
      depositTransferTail T.perc T.dex T.pfl T.depositor T.token T.mint T.dexVault T.tokProg
        (s.readU64 (T.ix.ptr + 1)) postState = .ok () s1 ∧
      postState.readU64 (T.pfl.dataPtr + PflOff.capital) =
        s.readU64 (T.pfl.dataPtr + PflOff.capital) ∧
      (T.aligned.readU64 (T.vault.dataPtr + PvOff.totalShares) ≠ 0 →
        Math.mulDiv64 (s.readU64 (T.ix.ptr + 1))
          (T.aligned.readU64 (T.vault.dataPtr + PvOff.totalShares)) T.nav T.aligned = .ok m mintState ∧
        total.toNat = (s.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat + m.toNat ∧
        m.toNat * T.nav.toNat ≤ (s.readU64 (T.ix.ptr + 1)).toNat *
          (s.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat ∧
        (s.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat *
          (T.nav.toNat + (s.readU64 (T.ix.ptr + 1)).toNat) ≥
          ((s.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat + m.toNat) * T.nav.toNat ∧
        m.toNat * (T.nav.toNat + (s.readU64 (T.ix.ptr + 1)).toNat) ≤
          (s.readU64 (T.ix.ptr + 1)).toNat *
            ((s.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat + m.toNat)) := by
  obtain ⟨_, n, vault, ix, progId, receipt, pfl, perc, depositor, token, dex, mint, dexVault, tokProg,
    mCtx, nMkts, slot, navDep, ready, clock, counted, pre, navOut, aligned, amount, totSh,
    hp, hc, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8,
    hr, hclock, hn, _, hctx, hnav, hspot, _, hreads, ha, hs, hmint⟩ :=
    dispatch_spot_no_dilution T.parse op run
  cases hp.symm.trans T.parse
  cases hc.symm.trans T.cursor
  cases hc1.symm.trans T.cursor1
  cases hc2.symm.trans T.cursor2
  cases hc3.symm.trans T.cursor3
  cases hc4.symm.trans T.cursor4
  cases hc5.symm.trans T.cursor5
  cases hc6.symm.trans T.cursor6
  cases hc7.symm.trans T.cursor7
  cases hc8.symm.trans T.cursor8
  cases hr.symm.trans T.receiptRun
  cases hclock.symm.trans T.clockRun
  cases hn.symm.trans T.countRun
  cases hctx.symm.trans T.contextRun
  cases hnav.symm.trans T.navRun
  cases hspot.symm.trans T.spotRun
  subst amount
  subst totSh
  obtain ⟨m, total, mintState, postState, applied, transferred, kept, _, arithmetic⟩ := hmint room
  have supplyPre := (hreads layout count).2.1
  refine ⟨supplyPre, m, total, mintState, postState, applied, transferred, kept layout count, ?_⟩
  intro shares
  obtain ⟨hmul, _, htotal, noOvermint, incumbent, redemption, _⟩ := arithmetic shares
  rw [supplyPre] at htotal noOvermint incumbent redemption
  exact ⟨hmul, htotal, noOvermint, incumbent, redemption⟩

/-- Compose the dispatch floor-mint result with committed linked-Core capital credit and
    strict NAV replay on the initial and final dispatch states. The trace premises identify
    the actual pricing prefix and transfer, while the remaining premises describe byte geometry. -/
theorem dispatch_spot_no_dilution_final_nav
    {input : Ptr} {s s1 sPre sPost : SvmState}
    (T : DepositPricingTrace input s) {minted : UInt64} {mkts : List AccountView}
    (op : s.readU8 (T.ix.ptr + 0) = 2)
    (run : PercolatorVault.dispatch input s = .ok () s1)
    (layout : DepositReadLayout s T.vault T.receipt T.pfl)
    (count : T.nMkts.toNat ≤ 8) (room : 8 ≤ T.aligned.stackSp.toNat)
    (shares : T.aligned.readU64 (T.vault.dataPtr + PvOff.totalShares) ≠ 0)
    (mul : Math.mulDiv64 (s.readU64 (T.ix.ptr + 1))
      (T.aligned.readU64 (T.vault.dataPtr + PvOff.totalShares)) T.nav T.aligned = .ok minted sPre)
    (applyRun : pvApplyDepositReceipt T.receipt.dataPtr T.vault.dataPtr
      (s.readU32 (T.receipt.dataPtr + PvRecOff.magic) != 0) T.slot
      (s.readU64 (T.ix.ptr + 1)) minted
      (s.readU64 (T.vault.dataPtr + PvOff.totalShares) + minted) sPre = .ok () sPost)
    (supplyLayout : DepositSupplyLayout sPost T.vault.dataPtr
      [T.dex, T.pfl, T.depositor, T.token, T.mint, T.dexVault, T.tokProg])
    (linked : ∀ table u,
      SymFrame (fun _ => False) sPost table → MathSpecs.StackStep sPost table 56 →
      SplTransport.TailMeta sPost table → CpiStaging.CfgKept sPost table →
      CpiStaging.CfgKept table u →
      let L := depositLayout (table.stackSp - 1208)
        T.dex T.pfl T.depositor T.token T.mint T.dexVault T.tokProg
      memReadBytes u.mem (L.call.inv u).dataPtr 9 =
        [IxOp.depositCollateral] ++ u64ToLeBytes (s.readU64 (T.ix.ptr + 1)) →
      CpiInvokeSpec table u L.call T.perc ⟨table.stackSp - 1208 + 1120, 9⟩ L.entries L.views →
      cpiPrivilegesValid u.mem (L.call.inv u) = true →
      ∃ _I : LinkedCoreDepositInputs table u L T.perc T.pfl (s.readU64 (T.ix.ptr + 1)),
        Nonempty (PortfolioCommitGeometry u.mem (L.call.inv u) T.pfl) ∧
        PortfolioHeaderGeometry u.mem (L.call.inv u) T.pfl (accKey table T.perc))
    (geometry : DepositNavGeometry T sPost mkts)
    (scan : NavScanInputs s T.vault.dataPtr T.pfl T.perc mkts T.slot)
    (beforeRoom : MathSpecs.StackRoom s 216)
    (afterRoom : MathSpecs.StackRoom s1 216)
    (cursors : Percolator.Verify.TypedVaultWithdrawFull.TrailCursors
      (Percolator.Verify.TypedVaultWithdrawFull.trailStartOf mkts) mkts s)
    (nav : T.nav.toNat = (s.readU64 (T.pfl.dataPtr + PflOff.capital)).toNat +
      (s.readU64 (T.pfl.dataPtr + PflOff.totalLockedMm)).toNat)
    (fit : T.nav.toNat + (s.readU64 (T.ix.ptr + 1)).toNat < 2 ^ 64) :
    ∃ before after,
      evalFreshPvNav T.vault.dataPtr T.pfl T.perc mkts T.slot s = .ok (T.nav, T.nav) before ∧
      evalFreshPvNav T.vault.dataPtr T.pfl T.perc mkts T.slot s1 =
        .ok (T.nav + s.readU64 (T.ix.ptr + 1), T.nav + s.readU64 (T.ix.ptr + 1)) after ∧
      s1.readU64 (T.vault.dataPtr + PvOff.totalShares) =
        s.readU64 (T.vault.dataPtr + PvOff.totalShares) + minted ∧
      s1.readU64 (T.pfl.dataPtr + PflOff.capital) =
        s.readU64 (T.pfl.dataPtr + PflOff.capital) + s.readU64 (T.ix.ptr + 1) ∧
      minted.toNat * vaultNavNat s T.pfl ≤
        (s.readU64 (T.ix.ptr + 1)).toNat * (s.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat ∧
      (s.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat * vaultNavNat s1 T.pfl ≥
        (s1.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat * vaultNavNat s T.pfl ∧
      minted.toNat * vaultNavNat s1 T.pfl ≤
        (s.readU64 (T.ix.ptr + 1)).toNat * (s1.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat := by
  obtain ⟨_, m, total, mintState, postState, applied, transferred, kept, arithmetic⟩ :=
    dispatch_pricing_mint T op run layout count room
  obtain ⟨hmul, htotal, noOvermint, incumbent, redemption⟩ := arithmetic shares
  cases hmul.symm.trans mul
  have totalEq : total = s.readU64 (T.vault.dataPtr + PvOff.totalShares) + minted :=
    UInt64.toNat_inj.mp (by rw [toNat_add_eq (htotal ▸ total.toNat_lt), htotal])
  rw [totalEq] at applied
  cases applied.symm.trans applyRun
  have supply := (deposit_tail_supply supplyLayout transferred).trans
    (Percolator.Verify.TypedVaultAmmRewards.compiled_pv_applyDeposit_effects
      layout.receiptValid layout.vaultValid layout.receiptVault applyRun).2.2.2.1
  have supplyNat : (s1.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat =
      (s.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat + minted.toNat := by
    rw [supply, toNat_add_eq (htotal ▸ total.toNat_lt)]
  have pricingFrame := before_transfer_frame T layout count room mul applyRun
  have postLen : sPost.readU64 (T.pfl + ABI.accDataLenOffset) = PflOff.size := by
    have field := geometry.header.field_noWrap (off := ABI.accDataLenOffset) (w := 8) (by decide)
    have read := pricingFrame.readU64_preserved
      (Nat.le_trans beforeRoom.2 (field.1 ▸ Nat.le_trans geometry.header.1 (Nat.le_add_right _ _))) field.2.1
      (fun x hx dirty =>
        let rel : inSpan T.pfl.dataPtr PflOff.size x ∨ inSpan T.pfl 88 x ∨
            NavExternalByte T.vault.dataPtr T.pfl T.perc mkts x :=
          Or.inr (Or.inl (geometry.header.inSpan_sub (off := ABI.accDataLenOffset) (by decide) hx))
        dirty.elim (geometry.receipt x rel) (geometry.vault x rel))
    exact read.trans scan.len
  obtain ⟨table, u, spec, frame, step, tailMeta, cfg, staged, bytes, effects⟩ :=
    deposit_tail_portfolio_credit supplyLayout layout.portfolioValid postLen transferred
  obtain ⟨core, ⟨commit⟩, headerGeometry⟩ :=
    linked table u frame step tailMeta cfg staged bytes spec.wire spec.ok.privileges
  obtain ⟨creditWord, creditNat, portfolio⟩ := effects core commit
  have credit := And.intro creditWord creditNat
  rw [kept] at credit
  have tableHi := Nat.le_trans step.2 supplyLayout.room.2
  have header := linked_core_committed_header_preserved core headerGeometry spec tableHi geometry.header
  have postHeader : RegionAgreement sPost s1 T.pfl 88 := ⟨geometry.header, fun x hx =>
    (header.bytes x hx).trans (frame_false_above frame (Nat.le_trans supplyLayout.room.2
      (Nat.le_trans geometry.header.1 hx.1)))⟩
  have agreement := nav_agreement_of_transfer T layout supplyLayout scan geometry beforeRoom
    pricingFrame transferred postHeader portfolio
  obtain ⟨before, preNav⟩ := evalFreshPvNav_of_scan scan agreement.header.valid
    agreement.vaultKey.valid beforeRoom cursors nav
  have navBefore : vaultNavNat s T.pfl = T.nav.toNat := nav.symm
  have locked : s1.readU64 (T.pfl.dataPtr + PflOff.totalLockedMm) =
      s.readU64 (T.pfl.dataPtr + PflOff.totalLockedMm) := by
    simpa only [UInt64.add_zero] using (portfolio_noncapital_region agreement.valid
      (off := PflOff.totalLockedMm) (width := 8) (by decide) (Or.inl (by decide))
      agreement.portfolio).readU64 (off := 0) (by decide)
  have navAfter : vaultNavNat s1 T.pfl = T.nav.toNat + (s.readU64 (T.ix.ptr + 1)).toNat := by
    unfold vaultNavNat
    rw [credit.2, locked, nav]
    omega
  have postValue : (T.nav + s.readU64 (T.ix.ptr + 1)).toNat =
      (s1.readU64 (T.pfl.dataPtr + PflOff.capital)).toNat +
        (s1.readU64 (T.pfl.dataPtr + PflOff.totalLockedMm)).toNat :=
    (toNat_add_eq fit).trans navAfter.symm
  obtain ⟨after, postNav⟩ := evalFreshPvNav_of_scan (scan.preserved agreement)
    agreement.header.valid agreement.vaultKey.valid afterRoom
    (trailCursors_preserved agreement.headers cursors) postValue
  exact ⟨before, after, preNav, postNav, supply, credit.1,
    navBefore ▸ noOvermint, navBefore ▸ navAfter ▸ supplyNat ▸ incumbent,
    navAfter ▸ supplyNat ▸ redemption⟩

private def witData (n : Nat) (u32s : List (Ptr × UInt32)) (u64s : List (Ptr × UInt64))
    (pks : List (Ptr × Pubkey)) (u8s : List (Nat × UInt8) := []) : ByteArray :=
  let cells (off : Nat) (bs : List UInt8) := bs.zipIdx off |>.map fun (b, i) => (i, b)
  let all := u8s ++
    u32s.flatMap (fun (p, v) =>
      cells p.toNat [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]) ++
    u64s.flatMap (fun (p, v) => cells p.toNat (u64ToLeBytes v)) ++
    pks.flatMap (fun (p, k) => cells p.toNat (pubkeyToBytes k))
  ⟨((List.range n).map fun k => (all.lookup k).getD 0).toArray⟩

private def pk (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩

private def witAccounts : List ChainAcct :=
  let a (k o : Pubkey) (d : ByteArray) := WitnessAuto.mkAcct k o 1 d
  let tok (o : Pubkey) := witData 165 [] [(64, 1000)] [(0, pk 7), (32, o)] [(108, 1)]
  [a (pk 1) (pk 200) (witData 304 [(PvOff.magic, MAGIC_PVAULT)]
    [(PvOff.totalShares, 1000), (PvOff.totalDeposited, 1000)]
    [(PvOff.percProg, pk 201), (PvOff.dex, pk 5), (PvOff.allowedMatcherProg, pk 202),
     (PvOff.vaultPortfolio, pk 6)]),
   a (pk 2) (pk 200) (witData 152 [(PvRecOff.magic, MAGIC_PVREC)]
    [(PvRecOff.shares, 1000), (PvRecOff.lastDepositSlot, 100), (PvRecOff.startSlot, 100),
     (PvRecOff.minShares, 1000), (PvRecOff.lastAccrualSlot, 100)]
    [(PvRecOff.vault, pk 1), (PvRecOff.owner, pk 3)]),
   a (pk 3) systemProgId ByteArray.empty, a (pk 4) splTokenProgId (tok (pk 3)),
   a (pk 5) (pk 201) (witData 136 [(0, MAGIC_DEX)] [(88, 1000), (96, 1000)] [(8, pk 7), (40, pk 8)]),
   a (pk 6) (pk 201) (witData 976 [(PflOff.magic, MAGIC_PORTFOLIO)]
    [(PflOff.capital, 1000), (PflOff.totalIm, 1), (192, 1_000_000), (200, K_ZERO), (224, 1), (232, 100)]
    [(PflOff.dex, pk 5), (PflOff.matcherCtx, pk 10), (160, pk 9)]
    [(4, 1), (144, 1), (145, SIDE_LONG), (147, 1)]),
   a (pk 7) splTokenProgId (witData 82 [] [] [] [(45, 1)]), a (pk 8) splTokenProgId (tok (pk 8)),
   a splTokenProgId systemProgId ByteArray.empty, a (pk 201) systemProgId ByteArray.empty,
   a (pk 9) (pk 201) (witData 464 [(MktOff.magic, MAGIC_MARKET)]
    [(MktOff.kLong, K_ZERO), (MktOff.oiLong, 1_000_000), (MktOff.rawBasisLong, 1_000_000),
     (MktOff.markPrice, 1_000_000), (MktOff.lastOracleSlot, 100)]
    [(MktOff.dex, pk 5)] [(MktOff.status.toNat, STATUS_ACTIVE)]),
   a (pk 10) (pk 202) (witData 1856 [(0, MAGIC_MRET)] []
    [(80, pk 6), (112, pk 5), (272, pk 201), (424, pk 11), (456, pk 203), (488, pk 12)]
    [(169, 1), (384, OracleAdapter.FEED_PYTH_V2), (385, 1)]),
   a (pk 11) (pk 203) (witData 133 [(89, 0 - 6)]
    [(0, OracleAdapter.DISC_PYTH_V2), (73, 1_000_000), (125, 100)] [(41, pk 12)] [(40, 1)])]

private def witChain : Chain := WitnessAuto.mkChain 100 witAccounts

private def witMetas : List TxAccMeta :=
  [⟨pk 1, true⟩, ⟨pk 2, true⟩, ⟨pk 3, false⟩, ⟨pk 4, true⟩, ⟨pk 5, true⟩, ⟨pk 6, true⟩, ⟨pk 7, false⟩,
   ⟨pk 8, true⟩, ⟨splTokenProgId, false⟩, ⟨pk 201, false⟩, ⟨pk 9, false⟩, ⟨pk 10, false⟩, ⟨pk 11, false⟩]

private def witState : SvmState :=
  LinkedCpiAuto.serializeTxWithLinkedCpi witChain witMetas [pk 3] (witData 9 [] [(1, 1000)] [] [(0, 2)])
    (pk 200) (calleeLinkedProgramCpiHandler (pk 201) Percolator.Core.dispatch defaultCpiHandler)
    [pubkeyToBytes (pk 201)]

private def witSpecs : List SerializedAccSpec := txAccSpecs witChain witMetas [pk 3]


/-- Fresh NAV replay is satisfiable on the serialized open-spot fixture with an empty stack. -/
theorem fresh_nav_empty_stack_witness :
    witState.stackSp = STACK_MEM_HI ∧
    MathSpecs.StackRoom witState 216 ∧
    (match evalFreshPvNav (dataPtr (accPtr ACC_MEM_LO witSpecs 0))
        (accPtr ACC_MEM_LO witSpecs 5) (accPtr ACC_MEM_LO witSpecs 9)
        [accPtr ACC_MEM_LO witSpecs 10] 100 witState with
     | .ok nav _ => decide (nav = (1000, 1000))
     | .err _ _ => false) = true := by
  refine ⟨rfl, ⟨by decide, by decide⟩, ?_⟩
  decide +kernel

end Percolator.Verify.TypedVaultDepositNavPost

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultDepositNavPost."
