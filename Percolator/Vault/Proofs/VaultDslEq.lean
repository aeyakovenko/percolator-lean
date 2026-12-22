import Percolator.PercolatorVault

/-!
# Percolator.Vault.Proofs.VaultDslEq

Each vault handler with a declarative guard stage equals its hand-written text before the port, for every
input and machine state. The old texts are those of commit `08f9fd01`. The handler proofs rewrite with one
`rfl` lemma per guard stage.
-/
namespace Percolator.PercolatorVault

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator
open LeanSVM.Verify.Query

set_option linter.unusedSimpArgs false

/-- The write stage of `accruePvReceipt` equals its two stores. -/
theorem accruePvReceipt_eq (rData : Ptr) (curSlot : UInt64) : accruePvReceipt rData curSlot = (do
    let shares   ← loadU64 rData PvRecOff.shares
    let pending  ← loadU64 rData PvRecOff.pendingWithdrawShares
    let lastSlot ← loadU64 rData PvRecOff.lastAccrualSlot
    let cum      ← loadU64 rData PvRecOff.cumShareSlots
    let active := if shares >= pending then shares - pending else 0
    let dt     := if curSlot > lastSlot then curSlot - lastSlot else 0
    storeU64 rData PvRecOff.cumShareSlots (satAdd64 cum (satMul64 active dt))
    storeU64 rData PvRecOff.lastAccrualSlot curSlot) := by
  unfold accruePvReceipt
  simp only [LeanSVM.Writes.put, LeanSVM.Writes.nil, bind_pure]
  all_goals rfl

/-- The checks of `initVaultQuery`, as plain code. -/
theorem initVaultQuery_run (p : Cursor InitPos) :
    initVaultQuery.run p = (do
  SolanaM.require (← AccountView.isSigner (p.slot .vault)) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable (p.slot .vault)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr (p.slot .vault)) p.pid) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen (p.slot .vault)) == PvOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr (p.slot .vault)) 0) == 0) Err.accountAlreadyInitialized) := by
  rfl

/-- The checks of `initAccountsQuery`, as plain code. -/
theorem initAccountsQuery_run (p : Cursor InitPos) :
    initAccountsQuery.run p = (do
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr (p.slot .allowedMatcherProg)) (AccountView.keyPtr (p.slot
      .percProg)))) VErr.matcherNotAllowed
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr (p.slot .dex)) (AccountView.keyPtr (p.slot .percProg)))
      Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen (p.slot .dex)) == DexOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr (p.slot .dex)) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
  checkSplTokenOwnerPtr (AccountView.ownerPtr (p.slot .vaultFeeTok))
  SolanaM.require ((← AccountView.dataLen (p.slot .vaultFeeTok)) == 165) VErr.feeTokBad
  let state ← loadU8 (AccountView.dataPtr (p.slot .vaultFeeTok)) 108
  let amount ← loadU64 (AccountView.dataPtr (p.slot .vaultFeeTok)) 64
  SolanaM.require (state == 1 && amount == 0) VErr.feeTokBad
  SolanaM.require (← pubkeyEq (AccountView.dataPtr (p.slot .vaultFeeTok) + 0) (AccountView.dataPtr (p.slot
      .dex) + DexOff.quoteMint)) PErr.mintMismatch
  SolanaM.require (← pubkeyEq (AccountView.dataPtr (p.slot .vaultFeeTok) + 32) (AccountView.keyPtr (p.slot
      .vaultAuthPda))) VErr.feeTokBad
  let delegate ← loadU32 (AccountView.dataPtr (p.slot .vaultFeeTok)) 72
  let closeAuth ← loadU32 (AccountView.dataPtr (p.slot .vaultFeeTok)) 128
  SolanaM.require (delegate == 0 && closeAuth == 0) VErr.feeTokBad
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr (p.slot .vaultFeeTok)) (AccountView.dataPtr (p.slot .dex) +
      DexOff.vaultPda))) PErr.aliasedAccounts) := by
  rfl

/-- The checks of `setMatcherQuery`, as plain code. -/
theorem setMatcherQuery_run (p : Cursor SetMatcherPos) :
    setMatcherQuery.run p = (do
  SolanaM.require (← AccountView.isSigner (p.slot .vault)) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable (p.slot .vault)) Err.invalidAccountData
  checkPvVault (p.slot .vault) p.pid
  SolanaM.require (← pubkeyEq (AccountView.keyPtr (p.slot .percProg)) (AccountView.dataPtr (p.slot .vault) +
      PvOff.percProg)) VErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr (p.slot .vaultPfl)) (AccountView.dataPtr (p.slot .vault) +
      PvOff.vaultPortfolio)) VErr.pflMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr (p.slot .vaultPfl)) (AccountView.keyPtr (p.slot
      .percProg))) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen (p.slot .vaultPfl)) == PflOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr (p.slot .vaultPfl)) PflOff.magic) == MAGIC_PORTFOLIO)
      PErr.invalidMagic) := by
  rfl

/-- The checks of `setMatcherCtxQuery`, as plain code. -/
theorem setMatcherCtxQuery_run (p : Cursor SetMatcherPos) :
    setMatcherCtxQuery.run p = (do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr (p.slot .mc)) (AccountView.dataPtr (p.slot .vault) +
      PvOff.allowedMatcherProg)) VErr.matcherNotAllowed
  SolanaM.require ((← AccountView.dataLen (p.slot .mc)) == OracleAmmMatcher.AmmOff.size) VErr.matcherNotAllowed
  SolanaM.require ((← loadU32 (AccountView.dataPtr (p.slot .mc)) 0) == MAGIC_MRET) VErr.matcherNotAllowed
  SolanaM.require (← pubkeyEq (AccountView.dataPtr (p.slot .mc) + OracleAmmMatcher.AmmOff.percolatorProg)
      (AccountView.dataPtr (p.slot .vault) + PvOff.percProg)) VErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.dataPtr (p.slot .mc) + OracleAmmMatcher.AmmOff.dex)
      (AccountView.dataPtr (p.slot .vault) + PvOff.dex)) PErr.dexMismatch
  SolanaM.require (← pubkeyEq (AccountView.dataPtr (p.slot .mc) + OracleAmmMatcher.AmmOff.lpPfl)
      (AccountView.dataPtr (p.slot .vault) + PvOff.vaultPortfolio)) VErr.pflMismatch) := by
  rfl

/-- The checks of `depositQuery`, as plain code. -/
theorem depositQuery_run (p : Cursor DepositPos) :
    depositQuery.run p = (do
  SolanaM.require (← AccountView.isSigner (p.slot .depositor)) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable (p.slot .vault)) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable (p.slot .receipt)) Err.invalidAccountData
  checkPvVault (p.slot .vault) p.pid
  SolanaM.require (← pubkeyEq (AccountView.keyPtr (p.slot .percProg)) (AccountView.dataPtr (p.slot .vault) +
      PvOff.percProg)) VErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr (p.slot .dex)) (AccountView.dataPtr (p.slot .vault) +
      PvOff.dex)) PErr.dexMismatch
  checkSplTokenProg (p.slot .tokProg)
  let amount ← loadU64 p.ix.ptr 1
  SolanaM.require (amount > 0) PErr.invalidParams
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr (p.slot .receipt)) p.pid) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen (p.slot .receipt)) == PvRecOff.size) Err.invalidAccountData
  return amount) := by
  rfl

/-- The checks of `takeoverQuery`, as plain code. -/
theorem takeoverQuery_run (p : Cursor TakeoverPos) :
    takeoverQuery.run p = (do
  checkPvVault (p.slot .vault) p.pid
  SolanaM.require (← pubkeyEq (AccountView.keyPtr (p.slot .percProg)) (AccountView.dataPtr (p.slot .vault) +
      PvOff.percProg)) VErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr (p.slot .dex)) (AccountView.dataPtr (p.slot .vault) +
      PvOff.dex)) PErr.dexMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr (p.slot .vaultPfl)) (AccountView.dataPtr (p.slot .vault) +
      PvOff.vaultPortfolio)) VErr.pflMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr (p.slot .vaultFeeTok)) (AccountView.dataPtr (p.slot .vault) +
      PvOff.vaultFeeTok)) VErr.feeTokBad
  SolanaM.require ((← AccountView.dataLen (p.slot .vaultFeeTok)) >= 165) VErr.feeTokBad
  checkSplTokenProg (p.slot .tokProg)
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr (p.slot .vaultPfl)) (AccountView.keyPtr (p.slot
      .percProg))) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen (p.slot .vaultPfl)) == PflOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr (p.slot .vaultPfl)) PflOff.magic) == MAGIC_PORTFOLIO)
      PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.keyPtr (p.slot .ammCtx)) (AccountView.dataPtr (p.slot .vaultPfl) +
      PflOff.matcherCtx)) VErr.matcherNotAllowed
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr (p.slot .ammCtx)) (AccountView.dataPtr (p.slot .vault) +
      PvOff.allowedMatcherProg)) VErr.matcherNotAllowed
  SolanaM.require ((← AccountView.dataLen (p.slot .ammCtx)) == OracleAmmMatcher.AmmOff.size)
      VErr.matcherNotAllowed
  SolanaM.require ((← loadU32 (AccountView.dataPtr (p.slot .ammCtx)) 0) == MAGIC_MRET) VErr.matcherNotAllowed
  SolanaM.require (← pubkeyEq (AccountView.dataPtr (p.slot .ammCtx) + OracleAmmMatcher.AmmOff.percolatorProg)
      (AccountView.dataPtr (p.slot .vault) + PvOff.percProg)) VErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.dataPtr (p.slot .ammCtx) + OracleAmmMatcher.AmmOff.dex)
      (AccountView.dataPtr (p.slot .vault) + PvOff.dex)) PErr.dexMismatch
  SolanaM.require ((← loadU8 (AccountView.dataPtr (p.slot .ammCtx)) OracleAmmMatcher.AmmOff.paused) == 1)
      VErr.matcherNotAllowed
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr (p.slot .mkt)) (AccountView.keyPtr (p.slot .percProg)))
      Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen (p.slot .mkt)) == MktOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr (p.slot .mkt)) MktOff.magic) == MAGIC_MARKET)
      PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.dataPtr (p.slot .mkt) + MktOff.dex) (AccountView.dataPtr (p.slot
      .vault) + PvOff.dex)) PErr.dexMismatch) := by
  rfl

/-- The checks of `settleQuery`, as plain code. -/
theorem settleQuery_run (p : Cursor SettlePos) :
    settleQuery.run p = (do
  SolanaM.require (← AccountView.isWritable (p.slot .vault)) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable (p.slot .receipt)) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable (p.slot .owner)) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr (p.slot .receipt)) (AccountView.keyPtr (p.slot .owner))))
      PErr.aliasedAccounts
  checkPvVault (p.slot .vault) p.pid
  SolanaM.require (← pubkeyEq (AccountView.keyPtr (p.slot .percProg)) (AccountView.dataPtr (p.slot .vault) +
      PvOff.percProg)) VErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr (p.slot .dex)) (AccountView.dataPtr (p.slot .vault) +
      PvOff.dex)) PErr.dexMismatch
  checkSplTokenProg (p.slot .tokProg)
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr (p.slot .receipt)) p.pid) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen (p.slot .receipt)) == PvRecOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr (p.slot .receipt)) PvRecOff.magic) == MAGIC_PVREC)
      PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.dataPtr (p.slot .receipt) + PvRecOff.vault) (AccountView.keyPtr
      (p.slot .vault))) VErr.vaultMismatch
  SolanaM.require (← pubkeyEq (AccountView.dataPtr (p.slot .receipt) + PvRecOff.owner) (AccountView.keyPtr
      (p.slot .owner))) PErr.ownerMismatch
  checkSplTokenOwnerPtr (AccountView.ownerPtr (p.slot .destTok))
  SolanaM.require ((← AccountView.dataLen (p.slot .destTok)) >= 165) VErr.feeTokBad
  SolanaM.require ((← loadU8 (AccountView.dataPtr (p.slot .destTok)) 108) == 1) VErr.feeTokBad
  SolanaM.require (← pubkeyEq (AccountView.dataPtr (p.slot .destTok) + 32) (AccountView.dataPtr (p.slot
      .receipt) + PvRecOff.owner)) PErr.ownerMismatch
  SolanaM.require ((← AccountView.dataLen (p.slot .dex)) == DexOff.size) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr (p.slot .destTok) + 0) (AccountView.dataPtr (p.slot .dex) +
      DexOff.quoteMint)) PErr.mintMismatch) := by
  rfl

private theorem nextCursor_nonDup_comm (a b : Ptr) {α} (k : Ptr → SolanaM α) :
    (requireNonDup a >>= fun _ => AccountView.nextCursor b >>= k) =
    (AccountView.nextCursor b >>= fun r => requireNonDup a >>= fun _ => k r) := by
  funext s
  by_cases ha : (s.readU8 a == ABI.nonDupMarker) = true <;>
  by_cases hb : (s.readU8 b == ABI.nonDupMarker) = true <;>
  simp [requireNonDup, rawLoadU8, AccountView.nextCursor, loadU64, rawLoadU64,
    SolanaM.require, SolanaM.fail, SolanaM.bind, Bind.bind, Pure.pure, SolanaM.pure, ha, hb]

private theorem nextCursor_drop (a : Ptr) {α} (k : SolanaM α) :
    (AccountView.nextCursor a >>= fun _ => k) = k := by
  funext s
  by_cases ha : (s.readU8 a == ABI.nonDupMarker) = true <;>
  simp [AccountView.nextCursor, rawLoadU8, loadU64, rawLoadU64,
    SolanaM.bind, Bind.bind, Pure.pure, SolanaM.pure, ha]

private theorem parseVault5_eq (p0 : Ptr) {α}
    (k : AccountView × AccountView × AccountView × AccountView × AccountView → SolanaM α) :
    (unroll_entry_flat (LeanSVM.Verify.DslGenericEntry.parseSlotsFlat 5 p0 PErr.aliasedAccounts
      fun a _ => Pure.pure (a 0, a 1, a 2, a 3, a 4)) >>= k) = (do
      let a1 ← AccountView.nextCursor p0
      let a2 ← AccountView.nextCursor a1
      let a3 ← AccountView.nextCursor a2
      let a4 ← AccountView.nextCursor a3
      requireNonDup p0; requireNonDup a1; requireNonDup a2; requireNonDup a3; requireNonDup a4
      k (p0, a1, a2, a3, a4)) := by
  simp only [LeanSVM.Verify.DslEvent.verifiedBody, bind_assoc, pure_bind]
  change (requireNonDup p0 >>= fun _ => AccountView.nextCursor p0 >>= fun a1 =>
    requireNonDup a1 >>= fun _ => AccountView.nextCursor a1 >>= fun a2 =>
    requireNonDup a2 >>= fun _ => AccountView.nextCursor a2 >>= fun a3 =>
    requireNonDup a3 >>= fun _ => AccountView.nextCursor a3 >>= fun a4 =>
    requireNonDup a4 >>= fun _ => AccountView.nextCursor a4 >>= fun _ =>
    k (p0, a1, a2, a3, a4)) = _
  simp only [nextCursor_drop, nextCursor_nonDup_comm]

private theorem parseVault6_eq (p0 : Ptr) {α}
    (k : AccountView × AccountView × AccountView × AccountView × AccountView × AccountView → SolanaM α) :
    (unroll_entry_flat (LeanSVM.Verify.DslGenericEntry.parseSlotsFlat 6 p0 PErr.aliasedAccounts
      fun a _ => Pure.pure (a 0, a 1, a 2, a 3, a 4, a 5)) >>= k) = (do
      let a1 ← AccountView.nextCursor p0
      let a2 ← AccountView.nextCursor a1
      let a3 ← AccountView.nextCursor a2
      let a4 ← AccountView.nextCursor a3
      let a5 ← AccountView.nextCursor a4
      requireNonDup p0; requireNonDup a1; requireNonDup a2
      requireNonDup a3; requireNonDup a4; requireNonDup a5
      k (p0, a1, a2, a3, a4, a5)) := by
  simp only [LeanSVM.Verify.DslEvent.verifiedBody, bind_assoc, pure_bind]
  change (requireNonDup p0 >>= fun _ => AccountView.nextCursor p0 >>= fun a1 =>
    requireNonDup a1 >>= fun _ => AccountView.nextCursor a1 >>= fun a2 =>
    requireNonDup a2 >>= fun _ => AccountView.nextCursor a2 >>= fun a3 =>
    requireNonDup a3 >>= fun _ => AccountView.nextCursor a3 >>= fun a4 =>
    requireNonDup a4 >>= fun _ => AccountView.nextCursor a4 >>= fun a5 =>
    requireNonDup a5 >>= fun _ => AccountView.nextCursor a5 >>= fun _ =>
    k (p0, a1, a2, a3, a4, a5)) = _
  simp only [nextCursor_drop, nextCursor_nonDup_comm]

private theorem parseVault10_eq (p0 : Ptr) {α}
    (k : AccountView × AccountView × AccountView × AccountView × AccountView ×
      AccountView × AccountView × AccountView × AccountView × AccountView → SolanaM α) :
    (unroll_entry_flat (LeanSVM.Verify.DslGenericEntry.parseSlotsFlat 10 p0 PErr.aliasedAccounts
      fun a _ => Pure.pure (a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9)) >>= k) = (do
      let a1 ← AccountView.nextCursor p0
      let a2 ← AccountView.nextCursor a1
      let a3 ← AccountView.nextCursor a2
      let a4 ← AccountView.nextCursor a3
      let a5 ← AccountView.nextCursor a4
      let a6 ← AccountView.nextCursor a5
      let a7 ← AccountView.nextCursor a6
      let a8 ← AccountView.nextCursor a7
      let a9 ← AccountView.nextCursor a8
      requireNonDup p0; requireNonDup a1; requireNonDup a2; requireNonDup a3; requireNonDup a4
      requireNonDup a5; requireNonDup a6; requireNonDup a7; requireNonDup a8; requireNonDup a9
      k (p0, a1, a2, a3, a4, a5, a6, a7, a8, a9)) := by
  simp only [LeanSVM.Verify.DslEvent.verifiedBody, bind_assoc, pure_bind]
  change (requireNonDup p0 >>= fun _ => AccountView.nextCursor p0 >>= fun a1 =>
    requireNonDup a1 >>= fun _ => AccountView.nextCursor a1 >>= fun a2 =>
    requireNonDup a2 >>= fun _ => AccountView.nextCursor a2 >>= fun a3 =>
    requireNonDup a3 >>= fun _ => AccountView.nextCursor a3 >>= fun a4 =>
    requireNonDup a4 >>= fun _ => AccountView.nextCursor a4 >>= fun a5 =>
    requireNonDup a5 >>= fun _ => AccountView.nextCursor a5 >>= fun a6 =>
    requireNonDup a6 >>= fun _ => AccountView.nextCursor a6 >>= fun a7 =>
    requireNonDup a7 >>= fun _ => AccountView.nextCursor a7 >>= fun a8 =>
    requireNonDup a8 >>= fun _ => AccountView.nextCursor a8 >>= fun a9 =>
    requireNonDup a9 >>= fun _ => AccountView.nextCursor a9 >>= fun _ =>
    k (p0, a1, a2, a3, a4, a5, a6, a7, a8, a9)) = _
  simp only [nextCursor_drop, nextCursor_nonDup_comm]

private theorem parseVault11_eq (p0 : Ptr) {α}
    (k : AccountView × AccountView × AccountView × AccountView × AccountView × AccountView ×
      AccountView × AccountView × AccountView × AccountView × AccountView → SolanaM α) :
    (unroll_entry_flat (LeanSVM.Verify.DslGenericEntry.parseSlotsFlat 11 p0 PErr.aliasedAccounts
      fun a _ => Pure.pure (a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10)) >>= k) = (do
      let a1 ← AccountView.nextCursor p0
      let a2 ← AccountView.nextCursor a1
      let a3 ← AccountView.nextCursor a2
      let a4 ← AccountView.nextCursor a3
      let a5 ← AccountView.nextCursor a4
      let a6 ← AccountView.nextCursor a5
      let a7 ← AccountView.nextCursor a6
      let a8 ← AccountView.nextCursor a7
      let a9 ← AccountView.nextCursor a8
      let a10 ← AccountView.nextCursor a9
      requireNonDup p0; requireNonDup a1; requireNonDup a2; requireNonDup a3; requireNonDup a4
      requireNonDup a5; requireNonDup a6; requireNonDup a7; requireNonDup a8; requireNonDup a9
      requireNonDup a10
      k (p0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10)) := by
  simp only [LeanSVM.Verify.DslEvent.verifiedBody, bind_assoc, pure_bind]
  change (requireNonDup p0 >>= fun _ => AccountView.nextCursor p0 >>= fun a1 =>
    requireNonDup a1 >>= fun _ => AccountView.nextCursor a1 >>= fun a2 =>
    requireNonDup a2 >>= fun _ => AccountView.nextCursor a2 >>= fun a3 =>
    requireNonDup a3 >>= fun _ => AccountView.nextCursor a3 >>= fun a4 =>
    requireNonDup a4 >>= fun _ => AccountView.nextCursor a4 >>= fun a5 =>
    requireNonDup a5 >>= fun _ => AccountView.nextCursor a5 >>= fun a6 =>
    requireNonDup a6 >>= fun _ => AccountView.nextCursor a6 >>= fun a7 =>
    requireNonDup a7 >>= fun _ => AccountView.nextCursor a7 >>= fun a8 =>
    requireNonDup a8 >>= fun _ => AccountView.nextCursor a8 >>= fun a9 =>
    requireNonDup a9 >>= fun _ => AccountView.nextCursor a9 >>= fun a10 =>
    requireNonDup a10 >>= fun _ => AccountView.nextCursor a10 >>= fun _ =>
    k (p0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10)) = _
  simp only [nextCursor_drop, nextCursor_nonDup_comm]

private theorem bind_congr {α β} (m : SolanaM α) (f g : α → SolanaM β) (h : ∀ x, f x = g x) :
    (m >>= f) = (m >>= g) := congrArg (Bind.bind m) (funext h)

private theorem parseIxOnly_first (input : Ptr) {α}
    (k1 k2 : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr → SolanaM α)
    (hk : ∀ n ix pid, k1 (n, firstAccount input, ix, pid) = k2 (n, firstAccount input, ix, pid)) :
    (parseIxOnly input >>= k1) = (parseIxOnly input >>= k2) := by
  funext s
  unfold parseIxOnly
  simp only [numAccounts, SolanaM.bind, Bind.bind, Pure.pure, SolanaM.pure, loadU64, rawLoadU64, UInt64.add_zero]
  cases skipAccounts (firstAccount input) (s.readU64 input) s with
  | err e s' => rfl
  | ok cur s' => exact congrFun (hk _ _ _) s'

private theorem depositReceiptMagicQ_run (p : Cursor DepositPos) :
    depositReceiptMagicQ.run p = loadU32 (AccountView.dataPtr (p.slot .receipt)) PvRecOff.magic := rfl

private theorem depositReceiptSignerQ_run (p : Cursor DepositPos) :
    depositReceiptSignerQ.run p = (do
      SolanaM.require (← AccountView.isSigner (p.slot .receipt)) Err.missingRequiredSignature) := rfl

private theorem depositExistingReceiptQ_run (rMagic : UInt32) (p : Cursor DepositPos) :
    (depositExistingReceiptQ rMagic).run p = (do
      SolanaM.require (rMagic == MAGIC_PVREC) PErr.invalidMagic
      SolanaM.require (← pubkeyEq (AccountView.dataPtr (p.slot .receipt) + PvRecOff.vault)
        (AccountView.keyPtr (p.slot .vault))) VErr.vaultMismatch
      SolanaM.require (← pubkeyEq (AccountView.dataPtr (p.slot .receipt) + PvRecOff.owner)
        (AccountView.keyPtr (p.slot .depositor))) PErr.ownerMismatch
      SolanaM.require ((← loadU64 (AccountView.dataPtr (p.slot .receipt))
        PvRecOff.pendingWithdrawShares) == 0) VErr.withdrawAlreadyPending) := rfl

/-- `handleRequestWithdrawVault` equals its text before the port. -/
theorem handleRequestWithdrawVault_eq (input : Ptr) : handleRequestWithdrawVault input = (do
    let (n, vault, ix, progId) ← parseIxOnly input
    SolanaM.require (n >= 5) Err.invalidInstructionData
    let receipt  ← AccountView.nextCursor vault
    let owner    ← AccountView.nextCursor receipt
    let vaultPfl ← AccountView.nextCursor owner
    let percProg ← AccountView.nextCursor vaultPfl
    requireNonDup vault
    requireNonDup receipt
    requireNonDup owner
    requireNonDup vaultPfl
    requireNonDup percProg
    let slot (i : RequestPos) := match i with
      | .vault => vault
      | .receipt => receipt
      | .owner => owner
      | .vaultPfl => vaultPfl
      | .percProg => percProg
    requestAction.run (requestClock n vault vaultPfl percProg) ⟨slot, ix, progId⟩) := by
  unfold handleRequestWithdrawVault parseVaultAccounts5
  refine parseIxOnly_first input _ _ (fun n ix pid => ?_)
  refine congrArg (Bind.bind _) (funext fun _ => ?_)
  refine (parseVault5_eq (firstAccount input) _).trans ?_
  rfl

/-- `runVaultAmmExit` equals its text before the port. -/
theorem runVaultAmmExit_eq (q : LeanSVM.Verify.Query AmmExitPos 0 UInt8) (op : UInt8)
    (commit : Ptr → SolanaM Unit) (input : Ptr) : runVaultAmmExit q op commit input = (do
    let (n, vault, ix, progId) ← parseIxOnly input
    SolanaM.require (n >= 5) Err.invalidInstructionData
    let vaultPfl     ← AccountView.nextCursor vault
    let vaultAuthPda ← AccountView.nextCursor vaultPfl
    let matcherProg  ← AccountView.nextCursor vaultAuthPda
    let ammCtx       ← AccountView.nextCursor matcherProg
    requireNonDup vault
    requireNonDup vaultPfl
    requireNonDup vaultAuthPda
    requireNonDup matcherProg
    requireNonDup ammCtx
    let slot (i : AmmExitPos) := match i with
      | .vault => vault
      | .vaultPfl => vaultPfl
      | .vaultAuthPda => vaultAuthPda
      | .matcherProg => matcherProg
      | .ammCtx => ammCtx
    let bump ← q.run ⟨slot, ix, progId⟩
    commit (AccountView.dataPtr vault)
    cpiVaultAmmExit matcherProg ammCtx vaultPfl vaultAuthPda
      (AccountView.keyPtr vault) bump op) := by
  unfold runVaultAmmExit parseVaultAccounts5
  refine parseIxOnly_first input _ _ (fun n ix pid => ?_)
  refine congrArg (Bind.bind _) (funext fun _ => ?_)
  refine (parseVault5_eq (firstAccount input) _).trans ?_
  rfl

/-- `handleInitVault` equals its text before the port. -/
theorem handleInitVault_eq (input : Ptr) : handleInitVault input = (do
    let (vault, _payer, dex, vaultPfl, vaultAuthPda, vaultFeeTok, percProg, allowedMatcherProg, ix, progId) ← parseStrict8 input PErr.aliasedAccounts
    SolanaM.require (ix.len >= 36) Err.invalidInstructionData
    SolanaM.require (← AccountView.isSigner vault) Err.missingRequiredSignature
    SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen vault) == PvOff.size) Err.invalidAccountData
    SolanaM.require ((← loadU32 (AccountView.dataPtr vault) 0) == 0) Err.accountAlreadyInitialized

    let pdaBump     ← loadU8  ix.ptr 1
    let nAllowed8   ← loadU8  ix.ptr 2
    let nAllowed    := nAllowed8.toUInt64
    let lockupSlots ← loadU64 ix.ptr 4
    let depositCap  ← loadU64 ix.ptr 12
    let minDeposit  ← loadU64 ix.ptr 20
    SolanaM.require (nAllowed >= 1 && nAllowed <= MAX_LEGS && ix.len >= 28 + nAllowed * 8) PErr.invalidParams
    SolanaM.require (lockupSlots <= MAX_PV_LOCKUP && minDeposit >= MIN_FIRST_PV_DEPOSIT &&
      (depositCap == 0 || minDeposit <= depositCap)) PErr.invalidParams
    -- Optional trailing `withdrawDelaySlots:u64` after the market allowlist (absent = 0 = instant withdraw).
    let withdrawDelaySlots ← OracleAmmMatcher.ammOptIxU64 ix (28 + nAllowed * 8 + 8) (28 + nAllowed * 8)
    SolanaM.require (withdrawDelaySlots <= MAX_PV_WITHDRAW_DELAY) PErr.invalidParams

    -- Issue #13 Bug 1 + S6: forbid top-level signer EOA spoofing; `cpiInitPvPortfolio` (`invoke_signed`
    -- with `["pvlt", vault, pdaBump]`) enforces exact off-curve PDA derivation via Agave runtime!
    SolanaM.require (!(← AccountView.isSigner vaultAuthPda)) PErr.unauthorized

    -- Validate genuine `dex` owned by `percProg`, executable `allowedMatcherProg != percProg`,
    -- and canonical SPL Token `vaultFeeTok` (165B initialized, amount == 0, mint == dex.quoteMint, owner == vaultAuthPda, != dexVault)!
    SolanaM.require (← AccountView.isExecutable allowedMatcherProg) VErr.matcherNotAllowed
    SolanaM.require (!(← pubkeyEq (AccountView.keyPtr allowedMatcherProg) (AccountView.keyPtr percProg))) VErr.matcherNotAllowed
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
    let dData := AccountView.dataPtr dex
    SolanaM.require ((← loadU32 dData DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
    checkSplTokenOwnerPtr (AccountView.ownerPtr vaultFeeTok)
    SolanaM.require ((← AccountView.dataLen vaultFeeTok) == 165) VErr.feeTokBad
    let ftData := AccountView.dataPtr vaultFeeTok
    SolanaM.require ((← loadU8 ftData 108) == 1 && (← loadU64 ftData 64) == 0) VErr.feeTokBad
    SolanaM.require (← pubkeyEq ftData (dData + DexOff.quoteMint)) PErr.mintMismatch
    SolanaM.require (← pubkeyEq (ftData + 32) (AccountView.keyPtr vaultAuthPda)) VErr.feeTokBad
    -- Issue #50 #3: no SPL `delegate` (COption @72) and no `close_authority` (COption @128) may exist on the fee token.
    SolanaM.require ((← loadU32 ftData 72) == 0 && (← loadU32 ftData 128) == 0) VErr.feeTokBad
    SolanaM.require (!(← pubkeyEq (AccountView.keyPtr vaultFeeTok) (dData + DexOff.vaultPda))) PErr.aliasedAccounts

    let vData := AccountView.dataPtr vault
    zeroWords vData 0 (PvOff.size >>> 3)
    storeU32 vData PvOff.magic MAGIC_PVAULT
    storeU8  vData PvOff.pdaBump pdaBump
    storeU8  vData PvOff.allowedCount nAllowed8
    pubkeyCopy (vData + PvOff.percProg)           (AccountView.keyPtr percProg)
    pubkeyCopy (vData + PvOff.dex)                (AccountView.keyPtr dex)
    pubkeyCopy (vData + PvOff.vaultPortfolio)     (AccountView.keyPtr vaultPfl)
    pubkeyCopy (vData + PvOff.vaultFeeTok)        (AccountView.keyPtr vaultFeeTok)
    pubkeyCopy (vData + PvOff.allowedMatcherProg) (AccountView.keyPtr allowedMatcherProg)
    storeU64 vData PvOff.lockupSlots lockupSlots
    storeU64 vData PvOff.depositCap  depositCap
    storeU64 vData PvOff.minDeposit  minDeposit
    storeU64 vData PvOff.withdrawDelaySlots withdrawDelaySlots
    copyPvMarketsLoop (vData + PvOff.allowedMarkets) (ix.ptr + 28) 0 nAllowed

    cpiInitPvPortfolio percProg dex vaultPfl vaultAuthPda (AccountView.keyPtr vault) pdaBump) := by
  unfold handleInitVault
  simp only [initVaultQuery_run, initAccountsQuery_run, initIxArgsQ, initParamChecksScalar,
    initDelayCheckScalar, initAuthNotSignerQ, initVaultFieldsWrites,
    LeanSVM.Verify.DslEvent.verifiedBody,
    argByteAt, arg, signer, check, run_bind, run_pure,
    Scalar.require, Scalar.bind, Scalar.pure,
    LeanSVM.Writes.emit, LeanSVM.Writes.put, LeanSVM.Writes.nil,
    bind_assoc, pure_bind, UInt64.add_zero]
  all_goals rfl

/-- `handleSetVaultMatcher` equals its text before the port. -/
theorem handleSetVaultMatcher_eq (input : Ptr) : handleSetVaultMatcher input = (do
    let (n, vault, _, progId) ← parseIxOnly input
    SolanaM.require (n >= 6) Err.notEnoughAccountKeys
    let payer        ← AccountView.nextCursor vault
    let vaultPfl     ← AccountView.nextCursor payer
    let vaultAuthPda ← AccountView.nextCursor vaultPfl
    let percProg     ← AccountView.nextCursor vaultAuthPda
    let mc           ← AccountView.nextCursor percProg

    requireNonDup vault; requireNonDup payer; requireNonDup vaultPfl
    requireNonDup vaultAuthPda; requireNonDup percProg; requireNonDup mc
    SolanaM.require (← AccountView.isSigner vault) Err.missingRequiredSignature
    SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
    checkPvVault vault progId
    let vData := AccountView.dataPtr vault
    SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (vData + PvOff.percProg))       VErr.progMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr vaultPfl) (vData + PvOff.vaultPortfolio)) VErr.pflMismatch

    -- Strictly ONE-SHOT immutable bind: require `vaultPfl.matcherCtx == 0`!
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr vaultPfl) (AccountView.keyPtr percProg)) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen vaultPfl) == PflOff.size) Err.invalidAccountData
    let fData := AccountView.dataPtr vaultPfl
    SolanaM.require ((← loadU32 fData PflOff.magic) == MAGIC_PORTFOLIO) PErr.invalidMagic
    SolanaM.require (← pvPubkeyIsZero (fData + PflOff.matcherCtx)) PErr.unauthorized

    -- Require `1,792 B` immutable `OracleAmmCtx` ONLY (disallows `272 B` `PropAMM` on vaults!),
    -- owned by `allowedMatcherProg`, `MAGIC_MRET`, `mc.allowedMarkets ⊆ vault.allowedMarkets`,
    -- no `FEED_CUSTOM`, `maxConfBps <= 500`, and safe immutable quoting bounds!
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr mc) (vData + PvOff.allowedMatcherProg)) VErr.matcherNotAllowed
    SolanaM.require ((← AccountView.dataLen mc) == OracleAmmMatcher.AmmOff.size) VErr.matcherNotAllowed
    let mcData := AccountView.dataPtr mc
    SolanaM.require ((← loadU32 mcData 0) == MAGIC_MRET) VErr.matcherNotAllowed
    -- Audit Fix #2 + Cross-DEX collision fix: Pin BOTH `ammCtx.percolatorProg == vault.percProg`
    -- AND `ammCtx.dex == vault.dex` so a matcher initialized on a fake DEX with colliding `marketId`
    -- can NEVER bypass `allowedMarkets` or `OracleAdapter` PDA pinning!
    SolanaM.require (← pubkeyEq (mcData + OracleAmmMatcher.AmmOff.percolatorProg) (vData + PvOff.percProg)) VErr.progMismatch
    SolanaM.require (← pubkeyEq (mcData + OracleAmmMatcher.AmmOff.dex) (vData + PvOff.dex)) PErr.dexMismatch
    -- PR #51: the AMM must quote for THIS vault's own portfolio, never a foreign LP portfolio.
    SolanaM.require (← pubkeyEq (mcData + OracleAmmMatcher.AmmOff.lpPfl) (vData + PvOff.vaultPortfolio))
      VErr.pflMismatch
    let mcCount := (← loadU8 mcData OracleAmmMatcher.AmmOff.allowedCount).toUInt64
    let vCount  := (← loadU8 vData PvOff.allowedCount).toUInt64
    SolanaM.require (mcCount >= 1 && mcCount <= MAX_LEGS && vCount >= 1 && vCount <= MAX_LEGS) VErr.marketNotAllowed
    checkSubsetMarketsLoop vData (mcData + OracleAmmMatcher.AmmOff.allowedMarkets) vCount 0 mcCount
    checkAmmNoCustomFeedLoop mcData 0 mcCount
    let baseSp  ← loadU64 mcData OracleAmmMatcher.AmmOff.baseSpreadBps
    let confM   ← loadU64 mcData OracleAmmMatcher.AmmOff.confMultBps
    let maxUtil ← loadU64 mcData OracleAmmMatcher.AmmOff.maxUtilBps
    SolanaM.require (baseSp >= 1 && confM >= 10_000 && maxUtil >= 1 && maxUtil <= 20_000) VErr.matcherNotAllowed

    let bump ← loadU8 vData PvOff.pdaBump
    let buf ← stackAlloc 336
    let metas := buf + 40
    let infos := buf + 88
    let data  := buf + 256
    let sbuf  := buf + 264
    storeU8 data 0 IxOp.setPortfolioMatcher
    writeMeta metas        vaultPfl     1 0
    writeMeta (metas + 16) vaultAuthPda 0 1
    writeMeta (metas + 32) mc           0 0
    writeAccountInfo infos         vaultPfl
    writeAccountInfo (infos + 56)  vaultAuthPda
    writeAccountInfo (infos + 112) mc
    writeInstruction buf (AccountView.keyPtr percProg) metas 3 data 1
    let signersArr ← writePvPdaSeeds sbuf (AccountView.keyPtr vault) bump
    let rc ← sysInvokeSignedC buf infos 3 signersArr 1
    SolanaM.require (rc == 0) rc) := by
  unfold handleSetVaultMatcher setMatcherAccounts
  refine parseIxOnly_first input _ _ (fun n ix pid => ?_)
  refine congrArg (Bind.bind _) (funext fun _ => ?_)
  refine (parseVault6_eq (firstAccount input) _).trans ?_
  simp only [setMatcherQuery_run, setMatcherCtxQuery_run, setMatcherCountsQ, setMatcherParamsQ,
    byte, word, check, run_bind, run_pure, bind_assoc, pure_bind, UInt64.add_zero]
  all_goals rfl

/-- `handleDepositVault` equals its text before the port. -/
theorem handleDepositVault_eq (input : Ptr) : handleDepositVault input = (do
    let (n, vault, ix, progId) ← parseIxOnly input
    SolanaM.require (n >= 10 && (ix.len == 9 || ix.len >= 17)) Err.invalidInstructionData
    let receipt      ← AccountView.nextCursor vault
    let depositor    ← AccountView.nextCursor receipt
    let depositorTok ← AccountView.nextCursor depositor
    let dex          ← AccountView.nextCursor depositorTok
    let vaultPfl     ← AccountView.nextCursor dex
    let mint         ← AccountView.nextCursor vaultPfl
    let dexVault     ← AccountView.nextCursor mint
    let tokProg      ← AccountView.nextCursor dexVault
    let percProg     ← AccountView.nextCursor tokProg

    requireNonDup vault; requireNonDup receipt; requireNonDup depositor; requireNonDup depositorTok
    requireNonDup dex; requireNonDup vaultPfl; requireNonDup mint
    requireNonDup dexVault; requireNonDup tokProg; requireNonDup percProg
    SolanaM.require (← AccountView.isSigner depositor) Err.missingRequiredSignature
    SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
    checkPvVault vault progId
    let vData := AccountView.dataPtr vault
    SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (vData + PvOff.percProg)) VErr.progMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)      (vData + PvOff.dex))      PErr.dexMismatch
    checkSplTokenProg tokProg

    let amount ← loadU64 ix.ptr 1
    SolanaM.require (amount > 0) PErr.invalidParams

    SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen receipt) == PvRecOff.size) Err.invalidAccountData
    let rData := AccountView.dataPtr receipt
    let rMagic ← loadU32 rData PvRecOff.magic
    if rMagic == 0 then
      SolanaM.require (← AccountView.isSigner receipt) Err.missingRequiredSignature
      zeroWords rData 0 (PvRecOff.size >>> 3)
      storeU32 rData PvRecOff.magic MAGIC_PVREC
      pubkeyCopy (rData + PvRecOff.vault) (AccountView.keyPtr vault)
      pubkeyCopy (rData + PvRecOff.owner) (AccountView.keyPtr depositor)
    else
      SolanaM.require (rMagic == MAGIC_PVREC) PErr.invalidMagic
      SolanaM.require (← pubkeyEq (rData + PvRecOff.vault) (AccountView.keyPtr vault)) VErr.vaultMismatch
      SolanaM.require (← pubkeyEq (rData + PvRecOff.owner) (AccountView.keyPtr depositor)) PErr.ownerMismatch
      SolanaM.require ((← loadU64 rData PvRecOff.pendingWithdrawShares) == 0) VErr.withdrawAlreadyPending

    let minSharesOut ← OracleAmmMatcher.ammOptIxU64 ix 17 9
    let curSlot ← getClockSlot
    let nMkts ← pvDepositMktCount vData vaultPfl n
    let mktStart ← if nMkts > 0 then AccountView.nextCursor percProg else pure 0
    let mCtx ← stackAlloc 24
    storeU64 mCtx 0  mktStart
    storeU64 mCtx 8  (AccountView.keyPtr percProg)
    storeU64 mCtx 16 nMkts
    let (totCap, navDep) ← loadFreshPvNav vData vaultPfl percProg mCtx curSlot 1
    -- Issue #95-C: open-vault deposits must price at exact live spot (`markP == feedP`), never mid-ramp.
    pvCheckDepositSpotAligned vData vaultPfl percProg mCtx
    -- Issue #121 fix (0 ABI change): require symmetric realized NAV (`navDep == totCap`, i.e.,
    -- `Σ posPnl == 0`) on deposits! Prevents newcomers from paying face value for unsettled or
    -- ADL-haircutted `posPnl` that is excluded from withdrawal NAV (`totCap`), while preserving
    -- zero incumbent dilution (`pv_nav_no_dilution_arb` + `pv_deposit_symmetric_no_newcomer_loss`).
    -- On healthy markets, depositors prepend permissionless `RefreshLeg(loser) + RefreshLeg(vault)`
    -- so `posPnl` realizes 1:1 into `totCap`; withdrawals remain 100% open even when `posPnl > 0`.
    SolanaM.require (navDep == totCap) PErr.nonzeroState
    let depCap ← loadU64 vData PvOff.depositCap
    let postNav ← checkedAdd64 navDep amount
    if depCap > 0 then SolanaM.require (postNav <= depCap) VErr.capExceeded

    let totSh ← loadU64 vData PvOff.totalShares
    let (mintSh, newTotSh) ← if totSh == 0 then do
        let minDep ← loadU64 vData PvOff.minDeposit
        SolanaM.require (amount >= minDep && amount > DEAD_PV_SHARES) PErr.invalidParams
        let tot ← checkedAdd64 navDep amount
        pure (amount - DEAD_PV_SHARES, tot)
      else do
        SolanaM.require (navDep > 0) PErr.nonzeroState
        let m ← mulDiv64 amount totSh navDep
        SolanaM.require (m > 0) PErr.invalidParams
        let tot ← checkedAdd64 totSh m
        pure (m, tot)

    -- Optional slippage guard (BEFORE any further state writes or CPI): `mintSh >= minSharesOut`.
    SolanaM.require (mintSh >= minSharesOut) VErr.minSharesNotMet

    pvApplyDepositReceipt rData vData (rMagic != 0) curSlot amount mintSh newTotSh

    let accs7 ← stackAlloc 56
    storeU64 accs7 0  dex
    storeU64 accs7 8  vaultPfl
    storeU64 accs7 16 depositor
    storeU64 accs7 24 depositorTok
    storeU64 accs7 32 mint
    storeU64 accs7 40 dexVault
    storeU64 accs7 48 tokProg
    cpiVaultTransfer7 percProg accs7 IxOp.depositCollateral amount 0 0 0) := by
  unfold handleDepositVault depositAccounts
  refine parseIxOnly_first input _ _ (fun n ix pid => ?_)
  refine congrArg (Bind.bind _) (funext fun _ => ?_)
  refine (parseVault10_eq (firstAccount input) _).trans ?_
  simp only [depositQuery_run, depositReceiptMagicQ_run, depositReceiptSignerQ_run,
    depositExistingReceiptQ_run, bind_assoc, pure_bind, UInt64.add_zero]
  all_goals rfl

/-- `handleVaultTakeoverLiquidate` equals its text before the port. -/
theorem handleVaultTakeoverLiquidate_eq (input : Ptr) : handleVaultTakeoverLiquidate input = (do
    let (n, vault, ix, progId) ← parseIxOnly input
    SolanaM.require (n >= 13 && ix.len >= 9) Err.invalidInstructionData
    let ammCtx       ← AccountView.nextCursor vault
    let dex          ← AccountView.nextCursor ammCtx
    let mkt          ← AccountView.nextCursor dex
    let victimPfl    ← AccountView.nextCursor mkt
    let vaultFeeTok  ← AccountView.nextCursor victimPfl
    let mint         ← AccountView.nextCursor vaultFeeTok
    let dexVault     ← AccountView.nextCursor mint
    let tokProg      ← AccountView.nextCursor dexVault
    let vaultPfl     ← AccountView.nextCursor tokProg
    let vaultAuthPda ← AccountView.nextCursor vaultPfl
    let percProg     ← AccountView.nextCursor vaultAuthPda
    let feedAcc      ← AccountView.nextCursor percProg

    requireNonDup vault; requireNonDup ammCtx; requireNonDup dex; requireNonDup mkt; requireNonDup victimPfl
    requireNonDup vaultFeeTok; requireNonDup mint; requireNonDup dexVault
    requireNonDup tokProg; requireNonDup vaultPfl; requireNonDup vaultAuthPda
    requireNonDup percProg; requireNonDup feedAcc
    checkPvVault vault progId
    let vData := AccountView.dataPtr vault
    SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg)    (vData + PvOff.percProg))       VErr.progMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)         (vData + PvOff.dex))            PErr.dexMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr vaultPfl)    (vData + PvOff.vaultPortfolio)) VErr.pflMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr vaultFeeTok) (vData + PvOff.vaultFeeTok))    VErr.feeTokBad
    SolanaM.require ((← AccountView.dataLen vaultFeeTok) >= 165) VErr.feeTokBad
    checkSplTokenProg tokProg

    -- Validate `vaultPfl` & enforce ON-CHAIN AMM vs Liquidation vault disjointness (`ammCtx.paused == 1` ONLY!):
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr vaultPfl) (AccountView.keyPtr percProg)) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen vaultPfl) == PflOff.size) Err.invalidAccountData
    let fData := AccountView.dataPtr vaultPfl
    SolanaM.require ((← loadU32 fData PflOff.magic) == MAGIC_PORTFOLIO) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (AccountView.keyPtr ammCtx) (fData + PflOff.matcherCtx)) VErr.matcherNotAllowed
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr ammCtx) (vData + PvOff.allowedMatcherProg)) VErr.matcherNotAllowed
    SolanaM.require ((← AccountView.dataLen ammCtx) == OracleAmmMatcher.AmmOff.size) VErr.matcherNotAllowed
    let ammData := AccountView.dataPtr ammCtx
    SolanaM.require ((← loadU32 ammData 0) == MAGIC_MRET) VErr.matcherNotAllowed
    SolanaM.require (← pubkeyEq (ammData + OracleAmmMatcher.AmmOff.percolatorProg) (vData + PvOff.percProg)) VErr.progMismatch
    SolanaM.require (← pubkeyEq (ammData + OracleAmmMatcher.AmmOff.dex) (vData + PvOff.dex)) PErr.dexMismatch
    SolanaM.require ((← loadU8 ammData OracleAmmMatcher.AmmOff.paused) == 1) VErr.matcherNotAllowed

    -- Validate genuine `percolator` market on `vault.dex` in `vault.allowedMarkets` + live same-slot mark!
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
    let mData := AccountView.dataPtr mkt
    SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (mData + MktOff.dex) (vData + PvOff.dex)) PErr.dexMismatch
    let mid ← loadU64 mData MktOff.marketId
    let vCount := (← loadU8 vData PvOff.allowedCount).toUInt64
    checkPvMarketAllowedLoop vData mid 0 vCount

    -- Live-spot EV+ guard via `ammCtx`'s pinned `OracleAdapter` feed slot (same-slot mark + `gap <= maxGap`):
    let gap ← pvTakeoverSpotGap ammData mData feedAcc mid

    let reqQty ← loadU64 ix.ptr 1
    let bump   ← loadU8 vData PvOff.pdaBump
    let preFee ← loadU64 (AccountView.dataPtr vaultFeeTok) 64
    -- Grok R22: Core Op 12 pays `min(maxFee, victim.availCap)`, so measure the REALIZED fee and victim raw delta.
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr victimPfl) (AccountView.keyPtr percProg)) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen victimPfl) == PflOff.size) Err.invalidAccountData
    let victimData := AccountView.dataPtr victimPfl
    let preRaw ← pvLegRawByMid victimData mid 0

    let accs9 ← stackAlloc 72
    storeU64 accs9 0  dex
    storeU64 accs9 8  mkt
    storeU64 accs9 16 victimPfl
    storeU64 accs9 24 vaultFeeTok
    storeU64 accs9 32 mint
    storeU64 accs9 40 dexVault
    storeU64 accs9 48 tokProg
    storeU64 accs9 56 vaultPfl
    storeU64 accs9 64 vaultAuthPda
    let nTrail := n - 13
    let trailStart ← if nTrail > 0 then AccountView.nextCursor feedAcc else pure 0
    cpiTakeoverLiquidateSigned percProg accs9 reqQty (AccountView.keyPtr vault) bump trailStart nTrail

    -- Immediately sweep 100% of keeper liquidation fee into `vaultPfl.capital` for vault depositors!
    let postFee ← pvCheckTakeoverFee vaultFeeTok victimData mid gap preFee preRaw
    if postFee > preFee then
      let gained := postFee - preFee
      let accs7 ← stackAlloc 56
      storeU64 accs7 0  dex
      storeU64 accs7 8  vaultPfl
      storeU64 accs7 16 vaultAuthPda
      storeU64 accs7 24 vaultFeeTok
      storeU64 accs7 32 mint
      storeU64 accs7 40 dexVault
      storeU64 accs7 48 tokProg
      cpiVaultTransfer7 percProg accs7 IxOp.depositCollateral gained (AccountView.keyPtr vault) bump 1

    -- Takeover counters (only when the caller passed `vault` writable; read-only callers keep working unchanged).
    if (← AccountView.isWritable vault) then
      let gained := if postFee > preFee then postFee - preFee else 0
      storeU64 vData PvOff.totalTakeoverCount (satAdd64 (← loadU64 vData PvOff.totalTakeoverCount) 1)
      storeU64 vData PvOff.totalTakeoverFees (satAdd64 (← loadU64 vData PvOff.totalTakeoverFees) gained)

    -- Post-takeover `≤ 10%` IM ENTRY cap (`totalIm <= equity / 10`, overflow-free, Issue #59 hysteresis band):
    let postCap  ← loadU64 fData PflOff.capital
    let postLock ← loadU64 fData PflOff.totalLockedMm
    let postIm   ← loadU64 fData PflOff.totalIm
    let postEq   ← checkedAdd64 postCap postLock
    SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) := by
  unfold handleVaultTakeoverLiquidate
  simp only [takeoverQuery_run, bind_assoc, pure_bind, UInt64.add_zero]
  all_goals rfl

/-- `handleSettleMaturedWithdrawVault` equals its text before the port. -/
theorem handleSettleMaturedWithdrawVault_eq (input : Ptr) : handleSettleMaturedWithdrawVault input = (do
    let (n, vault, ix, progId) ← parseIxOnly input
    SolanaM.require (n >= 11 && ix.len >= 1) Err.invalidInstructionData
    let receipt      ← AccountView.nextCursor vault
    let owner        ← AccountView.nextCursor receipt
    let destTok      ← AccountView.nextCursor owner
    let dex          ← AccountView.nextCursor destTok
    let vaultPfl     ← AccountView.nextCursor dex
    let vaultAuthPda ← AccountView.nextCursor vaultPfl
    let mint         ← AccountView.nextCursor vaultAuthPda
    let dexVault     ← AccountView.nextCursor mint
    let tokProg      ← AccountView.nextCursor dexVault
    let percProg     ← AccountView.nextCursor tokProg

    requireNonDup vault
    requireNonDup receipt
    requireNonDup owner
    requireNonDup destTok
    requireNonDup dex
    requireNonDup vaultPfl
    requireNonDup vaultAuthPda
    requireNonDup mint
    requireNonDup dexVault
    requireNonDup tokProg
    requireNonDup percProg
    SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable owner) Err.invalidAccountData
    SolanaM.require (!(← pubkeyEq (AccountView.keyPtr receipt) (AccountView.keyPtr owner))) PErr.aliasedAccounts
    checkPvVault vault progId
    let vData := AccountView.dataPtr vault
    SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (vData + PvOff.percProg)) VErr.progMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)      (vData + PvOff.dex))      PErr.dexMismatch
    checkSplTokenProg tokProg

    SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen receipt) == PvRecOff.size) Err.invalidAccountData
    let rData := AccountView.dataPtr receipt
    SolanaM.require ((← loadU32 rData PvRecOff.magic) == MAGIC_PVREC) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (rData + PvRecOff.vault) (AccountView.keyPtr vault)) VErr.vaultMismatch
    SolanaM.require (← pubkeyEq (rData + PvRecOff.owner) (AccountView.keyPtr owner)) PErr.ownerMismatch

    -- Issue #194: the payout account is pinned to the REQUEST OWNER (never the caller) and to the vault's
    -- collateral mint (`dex.quoteMint`, `dex` itself pinned by `vault.dex` above).
    checkSplTokenOwnerPtr (AccountView.ownerPtr destTok)
    SolanaM.require ((← AccountView.dataLen destTok) >= 165) VErr.feeTokBad
    let dtData := AccountView.dataPtr destTok
    SolanaM.require ((← loadU8 dtData 108) == 1) VErr.feeTokBad
    SolanaM.require (← pubkeyEq (dtData + 32) (rData + PvRecOff.owner)) PErr.ownerMismatch
    SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
    SolanaM.require (← pubkeyEq dtData (AccountView.dataPtr dex + DexOff.quoteMint)) PErr.mintMismatch

    let curSlot ← getClockSlot
    let unlockSlot ← checkedAdd64 (← loadU64 rData PvRecOff.lastDepositSlot) (← loadU64 vData PvOff.lockupSlots)
    SolanaM.require (curSlot >= unlockSlot) VErr.lockupActive
    SolanaM.require ((← AccountView.dataLen vaultPfl) == PflOff.size) Err.invalidAccountData
    let preIm ← loadU64 (AccountView.dataPtr vaultPfl) PflOff.totalIm
    SolanaM.require (preIm == 0 || curSlot > (← loadU64 rData PvRecOff.lastDepositSlot)) VErr.lockupActive

    -- The whole matured request is settled: a present request (`> 0`) past its unlock slot.
    let burnSh ← loadU64 rData PvRecOff.pendingWithdrawShares
    SolanaM.require (burnSh > 0) VErr.withdrawNotRequested
    SolanaM.require (curSlot >= (← loadU64 rData PvRecOff.withdrawUnlockSlot)) VErr.withdrawTimerActive
    let curPend ← loadU64 vData PvOff.totalPendingShares
    let newPend ← checkedSub64 curPend burnSh
    storeU64 vData PvOff.totalPendingShares newPend

    let nMkts ← pvDepositMktCount vData vaultPfl (n - 1)
    let mktStart ← if n > 11 then AccountView.nextCursor percProg else pure 0
    let mCtx ← stackAlloc 24
    storeU64 mCtx 0  mktStart
    storeU64 mCtx 8  (AccountView.keyPtr percProg)
    storeU64 mCtx 16 nMkts
    let loadedCount ← loadU64 mCtx 16
    SolanaM.require (preIm == 0 || loadedCount <= MAX_LEGS) Err.invalidInstructionData
    let nMkts := if preIm == 0 then n - 11 else loadedCount
    SolanaM.require (n >= 11 + nMkts) Err.notEnoughAccountKeys
    let (cap, _) ← loadFreshPvNav vData vaultPfl percProg mCtx curSlot
    pvCheckDepositSpotAligned vData vaultPfl percProg mCtx true
    let curSh  ← loadU64 rData PvRecOff.shares
    let totSh  ← loadU64 vData PvOff.totalShares
    SolanaM.require (burnSh <= curSh && curSh <= totSh &&
                     totSh - burnSh >= DEAD_PV_SHARES) PErr.insufficientFunds

    let livePayout ← if cap == 0 then pure 0 else mulDiv64 burnSh cap totSh
    let payout ← pvExitCapLimit rData burnSh livePayout curSlot
    accruePvReceipt rData curSlot

    -- Checks-Effects-Interactions: burn shares & auto-close empty receipt BEFORE CPI!
    storeU64 vData PvOff.totalShares (totSh - burnSh)
    pvReleaseArmed vData rData burnSh  -- before the receipt close wipes the epoch stamp (#367)
    pvApplyWithdrawReceipt receipt owner (curSh - burnSh) burnSh

    if payout > 0 then
      let accs7 ← stackAlloc 56
      storeU64 accs7 0  dex
      storeU64 accs7 8  vaultPfl
      storeU64 accs7 16 vaultAuthPda
      storeU64 accs7 24 destTok
      storeU64 accs7 32 mint
      storeU64 accs7 40 dexVault
      storeU64 accs7 48 tokProg
      let bump ← loadU8 vData PvOff.pdaBump
      cpiVaultTransfer7 percProg accs7 IxOp.withdrawCollateral payout (AccountView.keyPtr vault) bump 1 mktStart nMkts

    pvRequireExitGate (AccountView.dataPtr vaultPfl) payout) := by
  unfold handleSettleMaturedWithdrawVault
  simp only [settleQuery_run, bind_assoc, pure_bind, UInt64.add_zero]
  all_goals rfl

/-- `pvApplyWithdrawReceipt` equals its text with plain receipt stores. -/
theorem pvApplyWithdrawReceipt_eq (receipt owner : AccountView) (remSh burnSh : UInt64) :
    pvApplyWithdrawReceipt receipt owner remSh burnSh = (do
      let rData := AccountView.dataPtr receipt
      if remSh == 0 then
        zeroWords rData 0 (PvRecOff.size >>> 3)
        storeU32 rData PvRecOff.magic MAGIC_CLOSED
        let recLam ← AccountView.lamports receipt
        let ownLam ← AccountView.lamports owner
        AccountView.setLamports owner (← checkedAdd64 ownLam recLam)
        AccountView.setLamports receipt 0
      else
        let oldMin ← loadU64 rData PvRecOff.minShares
        storeU64 rData PvRecOff.shares remSh
        storeU64 rData PvRecOff.minShares (if oldMin <= remSh then oldMin else remSh)
        pvCommitExitQueue rData burnSh) := by
  unfold pvApplyWithdrawReceipt
  simp only [LeanSVM.Verify.DslEvent.verifiedBody, bind_assoc, pure_bind]

/-- `pvApplyDepositReceipt` equals its text with plain receipt and vault stores. -/
theorem pvApplyDepositReceipt_eq (rData vData : Ptr) (existing : Bool)
    (curSlot amount mintSh newTotSh : UInt64) :
    pvApplyDepositReceipt rData vData existing curSlot amount mintSh newTotSh = (do
      if existing then accruePvReceipt rData curSlot
      let oldRecSh ← loadU64 rData PvRecOff.shares
      let oldMin   ← loadU64 rData PvRecOff.minShares
      let newRecSh ← checkedAdd64 oldRecSh mintSh
      let newMin := if oldRecSh == 0 then newRecSh else if oldMin <= newRecSh then oldMin else newRecSh
      storeU64 vData PvOff.totalShares newTotSh
      storeU64 rData PvRecOff.shares newRecSh
      storeU64 rData PvRecOff.lastDepositSlot curSlot
      storeU64 rData PvRecOff.startSlot curSlot
      storeU64 rData PvRecOff.lastAccrualSlot curSlot
      storeU64 rData PvRecOff.minShares newMin
      let oldDep ← loadU64 vData PvOff.totalDeposited
      storeU64 vData PvOff.totalDeposited (satAdd64 oldDep amount)) := by
  unfold pvApplyDepositReceipt
  simp only [LeanSVM.Verify.DslEvent.verifiedBody, bind_assoc, pure_bind, bind_pure_unit]

/-- `pvRequireExitGate` equals its straight-line `SolanaM` check. -/
theorem pvRequireExitGate_eq (fData : Ptr) (payout : UInt64) :
    pvRequireExitGate fData payout = (do
      let postIm ← loadU64 fData PflOff.totalIm
      let postEq ← checkedAdd64 (← loadU64 fData PflOff.capital) (← loadU64 fData PflOff.totalLockedMm)
      SolanaM.require (payout == 0 || postIm == 0 || postIm <= postEq / 5) VErr.imCapExceeded) := by
  unfold pvRequireExitGate
  simp only [LeanSVM.Verify.DslEvent.verifiedBody, bind_assoc, pure_bind]

/-- `handleWithdrawVault` equals its pre-`parseSlotsFlat` text. -/
theorem handleWithdrawVault_eq (input : Ptr) : handleWithdrawVault input = (do
    let (n, vault, ix, progId) ← parseIxOnly input
    SolanaM.require (n >= 11) Err.invalidInstructionData
    let receipt      ← AccountView.nextCursor vault
    let owner        ← AccountView.nextCursor receipt
    let destTok      ← AccountView.nextCursor owner
    let dex          ← AccountView.nextCursor destTok
    let vaultPfl     ← AccountView.nextCursor dex
    let vaultAuthPda ← AccountView.nextCursor vaultPfl
    let mint         ← AccountView.nextCursor vaultAuthPda
    let dexVault     ← AccountView.nextCursor mint
    let tokProg      ← AccountView.nextCursor dexVault
    let percProg     ← AccountView.nextCursor tokProg
    requireNonDup vault
    requireNonDup receipt
    requireNonDup owner
    requireNonDup destTok
    requireNonDup dex
    requireNonDup vaultPfl
    requireNonDup vaultAuthPda
    requireNonDup mint
    requireNonDup dexVault
    requireNonDup tokProg
    requireNonDup percProg
    let slot (i : WithdrawPos) := match i with
      | .vault => vault
      | .receipt => receipt
      | .owner => owner
      | .destTok => destTok
      | .dex => dex
      | .vaultPfl => vaultPfl
      | .vaultAuthPda => vaultAuthPda
      | .mint => mint
      | .dexVault => dexVault
      | .tokProg => tokProg
      | .percProg => percProg
    (withdrawAction n).run (withdrawClock n vault vaultPfl percProg) ⟨slot, ix, progId⟩) := by
  unfold handleWithdrawVault withdrawAccounts
  refine parseIxOnly_first input _ _ (fun n ix pid => ?_)
  refine congrArg (Bind.bind _) (funext fun _ => ?_)
  exact parseVault11_eq (firstAccount input) _

end Percolator.PercolatorVault
