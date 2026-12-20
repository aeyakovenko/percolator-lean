import Percolator.Core.Impl.Core
/-!
# Percolator.Core.Abi.Core

Executable `#guard` Core ABI cases for the C0 anchor ops:
- Op 1 `DepositCollateral`: happy path, bad signer, u64 overflow.
- Op 4 `UpdateOracle`: within clamp, outside clamp, stale publish slot.
- Op 7 `WithdrawCollateral`: faithful 8-leg withdraw ok, margin reject, stale refresh slot,
  stale `cachedIm`, same-slot oracle update without `postOracle = 1` reject, and with
  `postOracle = 1` pass.
-/
namespace Percolator.Core.Abi

open Percolator.AuditSvm
open Percolator.Core.Impl

def kProg : Key := keyOf 10
def kDex : Key := keyOf 11
def kPfl : Key := keyOf 12
def kOwner : Key := keyOf 13
def kUserTok : Key := keyOf 14
def kMint : Key := keyOf 15
def kVault : Key := keyOf 16
def kTok : Key := keyOf TOKEN_PROG
def kMkt : Key := keyOf 17
def kOracle : Key := keyOf 18

def noopWorld : World :=
  fun _ => ⟨fun _ db => .ok db, by
    intro ix db post h
    injection h with hEq
    subst hEq
    intro k
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun hne => False.elim (hne rfl)⟩⟩

def mkDex (vBal tCap tIns : Nat) : Acct :=
  { owner := kProg
    lamports := 0
    data := bytesOf DEX_SIZE
      [ (0, 4, DEX_MAGIC), (6, 1, 6), (8, 32, kMint.toNat), (40, 32, kVault.toNat)
      , (88, 8, vBal), (96, 8, tCap), (104, 8, tIns) ] }

def mkMkt (mark lastSlot maxMove kLong oiL rawL imBps mmBps minMm : Nat) : Acct :=
  { owner := kProg
    lamports := 0
    data := bytesOf MARKET_SIZE
      [ (0, 4, MARKET_MAGIC), (4, 1, 0), (16, 32, kDex.toNat), (48, 32, kOracle.toNat)
      , (80, 8, mark), (88, 8, lastSlot), (128, 8, imBps), (136, 8, mmBps)
      , (160, 8, maxMove), (208, 8, oiL), (224, 8, rawL), (256, 8, kLong), (296, 8, minMm) ] }

def mkPfl (cap lockedMm totalIm rawB entryK cMm cIm rSlot legLock postOr : Nat) : Acct :=
  let b := 144
  { owner := kProg
    lamports := 0
    data := bytesOf PORTFOLIO_SIZE
      [ (0, 4, PORTFOLIO_MAGIC), (16, 8, lockedMm), (24, 32, kDex.toNat)
      , (56, 32, kOwner.toNat), (88, 8, cap), (104, 8, totalIm)
      , (b + 0, 1, 1), (b + 1, 1, 1), (b + 2, 1, 0), (b + 3, 1, postOr)
      , (b + 16, 32, kMkt.toNat), (b + 48, 8, rawB), (b + 56, 8, entryK)
      , (b + 72, 8, cMm), (b + 80, 8, cIm), (b + 88, 8, rSlot), (b + 96, 8, legLock) ] }

def mkTokAcc : Acct :=
  { owner := kTok, lamports := 0, data := bytesOf 165 [] }

def mkDb (dex mkt pfl : Acct) : Db := fun k =>
  if k = kDex then dex
  else if k = kMkt then mkt
  else if k = kPfl then pfl
  else if k = kMint then mkTokAcc
  else if k = kVault then mkTokAcc
  else { owner := 0, lamports := 0, data := ByteArray.empty }

def depIx (amt : Nat) (signed : Bool := true) : Ix :=
  { prog := kProg
    keys := #[kDex, kPfl, kOwner, kUserTok, kMint, kVault, kTok]
    signer := #[false, false, signed, false, false, false, false]
    writable := #[true, true, false, true, false, true, false]
    data := bytesOf 9 [(0, 1, 1), (1, 8, amt)]
    slot := 100 }

def orcIx (px slot : Nat) : Ix :=
  { prog := kProg
    keys := #[kMkt, kOracle]
    signer := #[false, true]
    writable := #[true, false]
    data := bytesOf 18 [(0, 1, 4), (1, 8, px)]
    slot := slot }

def wdIx (amt slot : Nat) : Ix :=
  { prog := kProg
    keys := #[kDex, kPfl, kOwner, kUserTok, kMint, kVault, kTok, kMkt]
    signer := #[false, false, true, false, false, false, false, false]
    writable := #[true, true, false, true, false, true, false, false]
    data := bytesOf 9 [(0, 1, 7), (1, 8, amt)]
    slot := slot }

/-! ### Op 1 (`DepositCollateral`) `#guard`s -/

def baseMkt : Acct := mkMkt 100000000 90 500 5000 1000000 1000000 1000 500 1000
def basePfl : Acct := mkPfl 50000000 5000000 10000000 1000000 5000 5000000 10000000 100 5000000 0
def baseDb : Db := mkDb (mkDex 100000000 80000000 20000000) baseMkt basePfl

#guard match coreModel noopWorld (depIx 25000000) baseDb with
  | .ok post =>
      u64At (post kDex) 88 == 125000000 &&
      u64At (post kDex) 96 == 105000000 &&
      u64At (post kPfl) 88 == 75000000
  | .error _ => false

#guard match coreModel noopWorld (depIx 25000000 false) baseDb with
  | .error e => e == E_SIG
  | .ok _ => false

def overflowDb : Db := mkDb (mkDex (W64 - 1) 0 0) baseMkt basePfl

#guard match coreModel noopWorld (depIx 1) overflowDb with
  | .error e => e == E_OVERFLOW
  | .ok _ => false

/-! ### Op 4 (`UpdateOracle`) `#guard`s -/

#guard match coreModel noopWorld (orcIx 104000000 100) baseDb with
  | .ok post => u64At (post kMkt) 80 == 104000000 && u64At (post kMkt) 88 == 100
  | .error _ => false

#guard match coreModel noopWorld (orcIx 106000000 100) baseDb with
  | .error e => e == E_CLAMP
  | .ok _ => false

#guard match coreModel noopWorld (orcIx 104000000 90) baseDb with
  | .error e => e == E_SAMESLOT
  | .ok _ => false

/-! ### Op 7 (`WithdrawCollateral`) `#guard`s (Faithful 8-Leg Freshness) -/

-- Happy path: cap 50M + lockedMm 5M = 55M >= totalIm 10M, withdraw 45M -> cap 5M + 5M = 10M >= 10M
#guard match coreModel noopWorld (wdIx 45000000 100) baseDb with
  | .ok post =>
      u64At (post kPfl) 88 == 5000000 &&
      u64At (post kDex) 96 == 35000000 &&
      u64At (post kDex) 88 == 55000000
  | .error _ => false

-- Margin reject: withdraw 46M -> cap 4M + lockedMm 5M = 9M < totalIm 10M
#guard match coreModel noopWorld (wdIx 46000000 100) baseDb with
  | .error e => e == E_MARGIN
  | .ok _ => false

-- Stale refresh slot (rSlot = 99 < slot = 100)
def staleSlotDb : Db :=
  mkDb (mkDex 100000000 80000000 20000000) baseMkt
    (mkPfl 50000000 5000000 10000000 1000000 5000 5000000 10000000 99 5000000 0)

#guard match coreModel noopWorld (wdIx 1000000 100) staleSlotDb with
  | .error e => e == E_STALELEG
  | .ok _ => false

-- Stale cachedIm (cachedIm = 9M != expIm = 10M)
def staleImDb : Db :=
  mkDb (mkDex 100000000 80000000 20000000) baseMkt
    (mkPfl 50000000 5000000 9000000 1000000 5000 5000000 9000000 100 5000000 0)

#guard match coreModel noopWorld (wdIx 1000000 100) staleImDb with
  | .error e => e == E_STALELEG
  | .ok _ => false

-- Same-slot oracle update (`lastOracleSlot == 100 == slot`) without `postOracle = 1` rejects
def sameSlotMkt : Acct := mkMkt 100000000 100 500 5000 1000000 1000000 1000 500 1000
def sameSlotNoPostDb : Db := mkDb (mkDex 100000000 80000000 20000000) sameSlotMkt basePfl

#guard match coreModel noopWorld (wdIx 1000000 100) sameSlotNoPostDb with
  | .error e => e == E_STALELEG
  | .ok _ => false

-- Same-slot oracle update WITH `postOracle = 1` passes!
def sameSlotPostOkDb : Db :=
  mkDb (mkDex 100000000 80000000 20000000) sameSlotMkt
    (mkPfl 50000000 5000000 10000000 1000000 5000 5000000 10000000 100 5000000 1)

#guard match coreModel noopWorld (wdIx 1000000 100) sameSlotPostOkDb with
  | .ok post => u64At (post kPfl) 88 == 49000000
  | .error _ => false

end Percolator.Core.Abi
