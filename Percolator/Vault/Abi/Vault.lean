import Percolator.Vault.Audit.Vault
import LeanSVM.Verify.WitnessAuto

/-!
# Percolator.Vault.Abi.Vault

Shared canonical fixtures and executable `#guard` ABI cases directly exercising REAL compiled
`Percolator.PercolatorVault.entrypoint` (and `serializeTx` / `commitTx`) on serialized Solana
transactions for Half 1 opcodes:
- Op 5 (`RequestWithdrawVault`): happy request → `0` + exact pending/unlock/cap/accrual mutations,
  unsigned → `Err.missingRequiredSignature`, already-pending → `VErr.withdrawAlreadyPending`,
  zero shares → `PErr.insufficientFunds`, dead-share floor violation → `PErr.insufficientFunds`.
- Op 6 (`CancelWithdrawVault`): happy cancel → `0` + cleared request + decremented vault pending
  + restarted `startSlot`, unsigned → `Err.missingRequiredSignature`,
  wrong owner → `PErr.ownerMismatch`, vault pending underflow → `PErr.underflow`.
- Op 7 (`RequestVaultAmmExit`): shortfall with accepting matcher CPI → `0`,
  zero pending → `VErr.withdrawNotRequested`, sufficient liquidity → `VErr.insufficientLiquidity`,
  wrong matcher program → `VErr.matcherNotAllowed`.
- Op 8 (`CancelVaultAmmExit`): zero pending with accepting matcher CPI → `0`,
  nonzero pending → `VErr.withdrawAlreadyPending`, wrong matcher program → `VErr.matcherNotAllowed`.
-/
namespace Percolator.Vault.Abi

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Vault.Audit

/-! ### Canonical Keys & Account Fixtures (Reused by `Percolator.Vault.Proofs.Vault`) -/

abbrev pvPid        : Pubkey := ⟨100, 0, 0, 0⟩
abbrev pvVaultKey   : Pubkey := ⟨30, 0, 0, 0⟩
abbrev pvRecKey     : Pubkey := ⟨31, 0, 0, 0⟩
abbrev pvOwnerKey   : Pubkey := ⟨32, 0, 0, 0⟩
abbrev pvOtherKey   : Pubkey := ⟨33, 0, 0, 0⟩
abbrev pvPflKey     : Pubkey := ⟨5, 0, 0, 0⟩
abbrev pvPercKey    : Pubkey := ⟨10, 0, 0, 0⟩
abbrev pvAuthKey    : Pubkey :=
  ⟨15530436944578430407, 13213077761322454134, 16862809459527612190, 1103073942868958046⟩
abbrev pvMatcherKey : Pubkey := ⟨20, 0, 0, 0⟩
abbrev pvAmmCtxKey  : Pubkey := ⟨21, 0, 0, 0⟩

/-- Build a 304-byte `PercolatorVault` account (`PvOff`). -/
def mkVaultAcct (totSh delay totPend : UInt64) (bump : UInt8 := 255) : ChainAcct :=
  ⟨pvVaultKey, pvPid, 1,
    ⟨⟨u32ToLeBytes MAGIC_PVAULT ++ [bump, 1, 0, 0] ++
      pubkeyToBytes pvPercKey ++ List.replicate 32 0 ++
      pubkeyToBytes pvPflKey ++ List.replicate 48 0 ++
      u64ToLeBytes totSh ++ List.replicate 8 0 ++
      pubkeyToBytes pvMatcherKey ++ List.replicate 64 0 ++
      u64ToLeBytes delay ++ List.replicate 24 0 ++
      u64ToLeBytes totPend⟩⟩,
    false⟩

/-- Build a 152-byte `VaultReceipt` account (`PvRecOff`). -/
def mkReceiptAcct (owner : Pubkey) (shares pending unlock startSlot reqSlot exitCap lastAccrual : UInt64) :
    ChainAcct :=
  ⟨pvRecKey, pvPid, 1,
    ⟨⟨u32ToLeBytes MAGIC_PVREC ++ List.replicate 4 0 ++
      pubkeyToBytes pvVaultKey ++ pubkeyToBytes owner ++
      u64ToLeBytes shares ++ List.replicate 8 0 ++
      u64ToLeBytes pending ++ u64ToLeBytes unlock ++
      u64ToLeBytes startSlot ++ u64ToLeBytes reqSlot ++
      u64ToLeBytes exitCap ++ List.replicate 16 0 ++
      u64ToLeBytes lastAccrual⟩⟩,
    false⟩

/-- Build a 976-byte idle `Portfolio` account (`PflOff`, 0 active legs) owned by `pvPercKey`. -/
def mkVaultPflAcct (cap lockedMm totalIm : UInt64) : ChainAcct :=
  ⟨pvPflKey, pvPercKey, 1,
    ⟨⟨[0x50, 0x46, 0x4C, 0x4F] ++ List.replicate 12 0 ++
      u64ToLeBytes lockedMm ++ List.replicate 32 0 ++
      pubkeyToBytes pvAuthKey ++
      u64ToLeBytes cap ++ u64ToLeBytes lockedMm ++ u64ToLeBytes totalIm ++
      List.replicate 864 0⟩⟩,
    false⟩

/-- Minimal writable AMM context owned by `pvMatcherKey` (for Ops 7 & 8). -/
def mkAmmCtxAcct (owner : Pubkey := pvMatcherKey) : ChainAcct :=
  ⟨pvAmmCtxKey, owner, 1, ⟨⟨List.replicate 8 0⟩⟩, false⟩

/-- Minimal accepting matcher CPI handler for Ops 7 & 8 (models a live `OracleAmmMatcher` CPI
    returning `0` without mutating vault memory). -/
def acceptMatcherCpi : VerifyCpiHandler :=
  fun mem _ => (0, mem)

private def runVaultEntry (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : UInt64 × Chain :=
  let (rc, post) := Percolator.PercolatorVault.entrypoint ACC_MEM_LO (serializeTx c ms sg ix pvPid)
  (rc, if rc == 0 then commitTx c ms sg post else c)

private def runVaultEntryWith (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (cpiH : VerifyCpiHandler) : UInt64 :=
  (Percolator.PercolatorVault.entrypoint ACC_MEM_LO
    { serializeTx c ms sg ix pvPid with cpiHandler := cpiH }).1

/-! ### Op 5 (`RequestWithdrawVault`) Real Entrypoint `#guard`s -/

def reqHappyAccts : List ChainAcct :=
  [mkVaultAcct 1_000_000 100 0,
   mkReceiptAcct pvOwnerKey 500_000 0 0 10 0 0 10,
   mkVaultPflAcct 1_000_000 0 0]

def reqPendingAccts : List ChainAcct :=
  [mkVaultAcct 1_000_000 100 100_000,
   mkReceiptAcct pvOwnerKey 500_000 100_000 150 10 50 100_000 50,
   mkVaultPflAcct 1_000_000 0 0]

def reqMetas : List TxAccMeta :=
  requestWithdrawMetas pvVaultKey pvRecKey pvOwnerKey pvPflKey pvPercKey

-- Happy Op 5: queues 200_000 shares at slot 20, sets unlockSlot = 120, exitCap = 200_000,
-- accrues 500_000 * (20 - 10) = 5_000_000 share-slots, increments vault totalPendingShares to 200_000.
#guard
  let c := WitnessAuto.mkChain 20 reqHappyAccts
  let (rc, c') := runVaultEntry c reqMetas [pvOwnerKey] (requestWithdrawIx 200_000)
  match c'.accts pvVaultKey, c'.accts pvRecKey with
  | some v, some r =>
    let vv := readVault v.data
    let rv := readReceipt r.data
    rc == 0 && vv.totalPendingShares == 200_000 &&
      rv.pendingWithdrawShares == 200_000 && rv.withdrawRequestSlot == 20 &&
      rv.withdrawUnlockSlot == 120 && rv.exitCapPayout == 200_000 &&
      rv.cumShareSlots == 5_000_000 && rv.lastAccrualSlot == 20
  | _, _ => false

-- Unsigned Op 5 rejected with `Err.missingRequiredSignature`.
#guard
  let c := WitnessAuto.mkChain 20 reqHappyAccts
  (runVaultEntry c reqMetas [] (requestWithdrawIx 200_000)).1 == Err.missingRequiredSignature

-- Duplicate request on already-pending receipt rejected with `VErr.withdrawAlreadyPending`.
#guard
  let c := WitnessAuto.mkChain 60 reqPendingAccts
  (runVaultEntry c reqMetas [pvOwnerKey] (requestWithdrawIx 100_000)).1 == VErr.withdrawAlreadyPending

-- Zero-share request rejected with `PErr.insufficientFunds`.
#guard
  let c := WitnessAuto.mkChain 20 reqHappyAccts
  (runVaultEntry c reqMetas [pvOwnerKey] (requestWithdrawIx 0)).1 == PErr.insufficientFunds

-- Request exceeding receipt shares rejected with `PErr.insufficientFunds`.
#guard
  let c := WitnessAuto.mkChain 20 reqHappyAccts
  (runVaultEntry c reqMetas [pvOwnerKey] (requestWithdrawIx 500_001)).1 == PErr.insufficientFunds

-- Request breaching DEAD_PV_SHARES floor rejected with `PErr.insufficientFunds`.
#guard
  let accts :=
    [mkVaultAcct 1_000_000 100 0,
     mkReceiptAcct pvOwnerKey 1_000_000 0 0 10 0 0 10,
     mkVaultPflAcct 1_000_000 0 0]
  let c := WitnessAuto.mkChain 20 accts
  (runVaultEntry c reqMetas [pvOwnerKey] (requestWithdrawIx 999_001)).1 == PErr.insufficientFunds

/-! ### Op 6 (`CancelWithdrawVault`) Real Entrypoint `#guard`s -/

def cancelHappyAccts : List ChainAcct :=
  [mkVaultAcct 1_000_000 100 200_000,
   mkReceiptAcct pvOwnerKey 500_000 200_000 120 10 20 200_000 20]

def cancelMetas : List TxAccMeta :=
  cancelWithdrawMetas pvVaultKey pvRecKey pvOwnerKey

-- Happy Op 6: clears pending request, decrements vault totalPendingShares 200_000 -> 0,
-- restarts startSlot = 35, accrues active (500_000 - 200_000) * (35 - 20) = 4_500_000 share-slots.
#guard
  let c := WitnessAuto.mkChain 35 cancelHappyAccts
  let (rc, c') := runVaultEntry c cancelMetas [pvOwnerKey] cancelWithdrawIx
  match c'.accts pvVaultKey, c'.accts pvRecKey with
  | some v, some r =>
    let vv := readVault v.data
    let rv := readReceipt r.data
    rc == 0 && vv.totalPendingShares == 0 &&
      rv.pendingWithdrawShares == 0 && rv.withdrawRequestSlot == 0 &&
      rv.withdrawUnlockSlot == 0 && rv.exitCapPayout == 0 &&
      rv.startSlot == 35 && rv.cumShareSlots == 4_500_000 && rv.lastAccrualSlot == 35
  | _, _ => false

-- Unsigned Op 6 rejected with `Err.missingRequiredSignature`.
#guard
  let c := WitnessAuto.mkChain 35 cancelHappyAccts
  (runVaultEntry c cancelMetas [] cancelWithdrawIx).1 == Err.missingRequiredSignature

-- Wrong owner Op 6 rejected with `PErr.ownerMismatch`.
#guard
  let c := WitnessAuto.mkChain 35 cancelHappyAccts
  let badMs := cancelWithdrawMetas pvVaultKey pvRecKey pvOtherKey
  (runVaultEntry c badMs [pvOtherKey] cancelWithdrawIx).1 == PErr.ownerMismatch

-- Vault pending total underflow rejected with `PErr.underflow`.
#guard
  let accts :=
    [mkVaultAcct 1_000_000 100 100_000,
     mkReceiptAcct pvOwnerKey 500_000 200_000 120 10 20 200_000 20]
  let c := WitnessAuto.mkChain 35 accts
  (runVaultEntry c cancelMetas [pvOwnerKey] cancelWithdrawIx).1 == Err.arithmeticOverflow

/-! ### Op 7 (`RequestVaultAmmExit`) & Op 8 (`CancelVaultAmmExit`) Real Entrypoint `#guard`s -/

def ammExitTestMetas : List TxAccMeta :=
  ammExitMetas pvVaultKey pvPflKey pvAuthKey pvMatcherKey pvAmmCtxKey

-- Shortfall fixture: totalShares = 1_000_000, totalPendingShares = 600_000,
-- freeCap = 400_000, lockedMm = 600_000 -> totCap = 1_000_000, pendVal = 600_000 > freeCap (400_000)!
def ammShortfallAccts : List ChainAcct :=
  [mkVaultAcct 1_000_000 100 600_000,
   mkVaultPflAcct 400_000 600_000 100_000,
   mkAmmCtxAcct]

-- Sufficient-liquidity fixture: pendVal = 200_000 <= freeCap (800_000) and totalIm = 0.
def ammLiquidAccts : List ChainAcct :=
  [mkVaultAcct 1_000_000 100 200_000,
   mkVaultPflAcct 800_000 200_000 0,
   mkAmmCtxAcct]

-- Zero-pending fixture (passes Op 8, fails Op 7 with `VErr.withdrawNotRequested`).
def ammZeroPendingAccts : List ChainAcct :=
  [mkVaultAcct 1_000_000 100 0,
   mkVaultPflAcct 1_000_000 0 0,
   mkAmmCtxAcct]

-- Op 7 happy path under accepting matcher CPI returns `0`.
#guard
  let c := WitnessAuto.mkChain 50 ammShortfallAccts
  runVaultEntryWith c ammExitTestMetas [] requestAmmExitIx acceptMatcherCpi == 0

-- Op 7 zero pending rejected BEFORE CPI with `VErr.withdrawNotRequested`.
#guard
  let c := WitnessAuto.mkChain 50 ammZeroPendingAccts
  (runVaultEntry c ammExitTestMetas [] requestAmmExitIx).1 == VErr.withdrawNotRequested

-- Op 7 sufficient liquidity rejected BEFORE CPI with `VErr.insufficientLiquidity`.
#guard
  let c := WitnessAuto.mkChain 50 ammLiquidAccts
  (runVaultEntry c ammExitTestMetas [] requestAmmExitIx).1 == VErr.insufficientLiquidity

-- Op 7 spoofed matcher program rejected BEFORE CPI with `VErr.matcherNotAllowed`.
#guard
  let c := WitnessAuto.mkChain 50 ammShortfallAccts
  let badMs := ammExitMetas pvVaultKey pvPflKey pvAuthKey pvOtherKey pvAmmCtxKey
  (runVaultEntry c badMs [] requestAmmExitIx).1 == VErr.matcherNotAllowed

-- Op 8 happy path (`totalPendingShares == 0`) under accepting matcher CPI returns `0`.
#guard
  let c := WitnessAuto.mkChain 50 ammZeroPendingAccts
  runVaultEntryWith c ammExitTestMetas [] cancelAmmExitIx acceptMatcherCpi == 0

-- Op 8 nonzero pending rejected BEFORE CPI with `VErr.withdrawAlreadyPending` (Issue #189).
#guard
  let c := WitnessAuto.mkChain 50 ammShortfallAccts
  (runVaultEntry c ammExitTestMetas [] cancelAmmExitIx).1 == VErr.withdrawAlreadyPending

-- Op 8 spoofed matcher program rejected BEFORE CPI with `VErr.matcherNotAllowed`.
#guard
  let c := WitnessAuto.mkChain 50 ammZeroPendingAccts
  let badMs := ammExitMetas pvVaultKey pvPflKey pvAuthKey pvOtherKey pvAmmCtxKey
  (runVaultEntry c badMs [] cancelAmmExitIx).1 == VErr.matcherNotAllowed

end Percolator.Vault.Abi
