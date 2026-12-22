import LeanSVM.Math
import LeanSVM.Token2022
import Percolator.Insurance.Impl.Layout

/-!
# Percolator.Insurance.Impl.Helpers

Runtime guards, PDA signer seeds and the outlined CPIs shared by the insurance handlers.
-/

namespace Percolator.InsuranceModule

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

/-! ### Runtime Helpers & Outlined CPIs -/

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

def getClockSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  loadU64 buf 0

/-- Reincarnation guard (Issue #54 #5): the pool's bound `marketId` must equal the live market's `marketId`. -/
def requireMarketId (pData mData : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU64 pData InsPoolOff.marketId) == (← loadU64 mData MktOff.marketId)) PErr.marketMismatch

def checkInsPool (pool : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pool) >= InsPoolOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr pool) InsPoolOff.magic) == MAGIC_INS_POOL) PErr.invalidMagic

/-- PDA seed tag by pool kind: `0` ⇒ `"ins_pool"`, otherwise `"buf_pool"`. -/
def poolTag (kind : UInt8) : UInt64 := if kind == 0 then TAG_INS_POOL else TAG_BUF_POOL
/-- Core opcode a pool kind deposits through (`0` ⇒ Op 8 `DepositInsurance`, else Op 24 `DepositBuffer`). -/
def poolDepositOp (kind : UInt8) : UInt8 := if kind == 0 then IxOp.depositInsurance else IxOp.depositBuffer
/-- Core opcode a pool kind withdraws through (`0` ⇒ Op 9, else Op 25 `WithdrawBuffer`). -/
def poolWithdrawOp (kind : UInt8) : UInt8 := if kind == 0 then IxOp.withdrawInsurance else IxOp.withdrawBuffer
/-- `Market` offset of the pool's cash bucket (`0` ⇒ `insurance`, else `buffer`). -/
def poolCashOff (kind : UInt8) : UInt64 := if kind == 0 then MktOff.insurance else MktOff.buffer
/-- `Market` offset of the pool's pinned authority (`0` ⇒ `insuranceAuth`, else `bufferAuth`). -/
def poolAuthOff (kind : UInt8) : UInt64 := if kind == 0 then MktOff.insuranceAuth else MktOff.bufferAuth

/-- Write PDA signer seeds `["ins_pool"(8B), mktKey(32B), cooldownSlots(8B), bump(1B)]` into `sbuf` (96B). -/
def writeInsPoolPdaSeeds (sbuf : Ptr) (mktKeyPtr : Ptr) (cooldownPtr : Ptr) (bump : UInt8)
    (tag : UInt64 := TAG_INS_POOL) : SolanaM Ptr := do
  let seedsArr   := sbuf + 16
  let signersArr := sbuf + 80
  storeU64 sbuf 0 tag
  storeU8  sbuf 8 bump
  storeU64 seedsArr 0  sbuf
  storeU64 seedsArr 8  8
  storeU64 seedsArr 16 mktKeyPtr
  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 cooldownPtr
  storeU64 seedsArr 40 8
  storeU64 seedsArr 48 (sbuf + 8)
  storeU64 seedsArr 56 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 4
  return signersArr

/-- 5-seed variant `["ins_pool", mktKey, cooldownSlots, withdrawDelaySlots, bump]` for pools with
    `withdrawDelaySlots > 0` (needs 176 B). The signer group sits at `sbuf + 80` exactly like the
    4-seed variant (tag/bump 16 | pad | signers 16 @ 80 | five seeds 80 @ 96). -/
def writeInsPoolPdaSeeds5 (sbuf : Ptr) (mktKeyPtr : Ptr) (cooldownPtr : Ptr) (delayPtr : Ptr)
    (bump : UInt8) (tag : UInt64 := TAG_INS_POOL) : SolanaM Unit := do
  let seedsArr   := sbuf + 96
  let signersArr := sbuf + 80
  storeU64 sbuf 0 tag
  storeU8  sbuf 8 bump
  storeU64 seedsArr 0  sbuf
  storeU64 seedsArr 8  8
  storeU64 seedsArr 16 mktKeyPtr
  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 cooldownPtr
  storeU64 seedsArr 40 8
  storeU64 seedsArr 48 delayPtr
  storeU64 seedsArr 56 8
  storeU64 seedsArr 64 (sbuf + 8)
  storeU64 seedsArr 72 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 5

/-- Seed dispatcher (`sbuf` ≥ 176 B, signer group always at `sbuf + 80`): `withdrawDelaySlots = 0`
    keeps the legacy 4-seed PDA (backward-compatible addresses), `> 0` binds the delay into a
    5-seed PDA (anti-front-run). -/
def writeInsPoolPdaSeedsD (sbuf : Ptr) (mktKeyPtr : Ptr) (cooldownPtr : Ptr) (delayPtr : Ptr)
    (bump : UInt8) (tag : UInt64 := TAG_INS_POOL) : SolanaM Unit := do
  let delayVal ← loadU64 delayPtr 0
  if delayVal == 0 then
    let _ ← writeInsPoolPdaSeeds sbuf mktKeyPtr cooldownPtr bump tag
  else writeInsPoolPdaSeeds5 sbuf mktKeyPtr cooldownPtr delayPtr bump tag

/-- Invoke Solana `SystemProgram::Allocate` (opcode 8u32) with 4-seed PDA signer
    `["ins_pool"(8B), mktKey(32B), cooldownSlots(8B), bump(1B)]` to allocate `space` bytes for `pool`. -/
@[noinline] def systemAllocateInsPoolSigned (sysProg pool : AccountView) (space : UInt64)
    (mktKeyPtr : Ptr) (cooldownPtr : Ptr) (delay : UInt64) (bump : UInt8)
    (tag : UInt64 := TAG_INS_POOL) : SolanaM Unit := do
  let buf ← stackAlloc 312
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  let sbuf  := buf + 128
  let delayPtr := buf + 304
  storeU64 delayPtr 0 delay
  storeU32 data 0 8
  storeU64 data 4 space
  writeMeta metas pool 1 1
  writeAccountInfo infos pool
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 12
  writeInsPoolPdaSeedsD sbuf mktKeyPtr cooldownPtr delayPtr bump tag
  let signersArr := sbuf + 80
  let rc ← sysInvokeSignedC buf infos 1 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Invoke Solana `SystemProgram::Assign` (opcode 1u32) with 4-seed PDA signer
    `["ins_pool"(8B), mktKey(32B), cooldownSlots(8B), bump(1B)]` to assign ownership of `pool` to `newOwnerKeyPtr`. -/
@[noinline] def systemAssignInsPoolSigned (sysProg pool : AccountView) (newOwnerKeyPtr : Ptr)
    (mktKeyPtr : Ptr) (cooldownPtr : Ptr) (delay : UInt64) (bump : UInt8)
    (tag : UInt64 := TAG_INS_POOL) : SolanaM Unit := do
  let buf ← stackAlloc 336
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  let sbuf  := buf + 152
  let delayPtr := buf + 328
  storeU64 delayPtr 0 delay
  storeU32 data 0 1
  pubkeyCopy (data + 4) newOwnerKeyPtr
  writeMeta metas pool 1 1
  writeAccountInfo infos pool
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 36
  writeInsPoolPdaSeedsD sbuf mktKeyPtr cooldownPtr delayPtr bump tag
  let signersArr := sbuf + 80
  let rc ← sysInvokeSignedC buf infos 1 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Outlined 7-account unsigned CPI into Core `Percolator::DepositInsurance` (Op 8),
    forwarding top-level `owner` signature: `[dex(w), mkt(w), owner(s), srcTok(w), mint, vaultPda(w), tokProg]`. -/
@[noinline] def cpiDepositInsurance (percProg : AccountView) (accs7Ptr : Ptr)
    (amount : UInt64) (op : UInt8 := IxOp.depositInsurance) : SolanaM Unit := do
  let dex      ← loadU64 accs7Ptr 0
  let mkt      ← loadU64 accs7Ptr 8
  let owner    ← loadU64 accs7Ptr 16
  let srcTok   ← loadU64 accs7Ptr 24
  let mint     ← loadU64 accs7Ptr 32
  let vaultPda ← loadU64 accs7Ptr 40
  let tokProg  ← loadU64 accs7Ptr 48
  let buf ← stackAlloc 560
  let metas := buf + 40
  let infos := buf + 152
  let data  := buf + 544
  storeU8  data 0 op
  storeU64 data 1 amount
  writeMeta metas        dex      1 0
  writeMeta (metas + 16) mkt      1 0
  writeMeta (metas + 32) owner    0 1
  writeMeta (metas + 48) srcTok   1 0
  writeMeta (metas + 64) mint     0 0
  writeMeta (metas + 80) vaultPda 1 0
  writeMeta (metas + 96) tokProg  0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  mkt
  writeAccountInfo (infos + 112) owner
  writeAccountInfo (infos + 168) srcTok
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) vaultPda
  writeAccountInfo (infos + 336) tokProg
  writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  let rc ← sysInvokeSignedC buf infos 7 0 0
  SolanaM.require (rc == 0) rc

/-- Outlined 7-account PDA-signed CPI into Core `Percolator::WithdrawInsurance` (Op 9),
    signed by `pool` PDA `["ins_pool", mkt.key, cooldownSlots, bump]`:
    `[dex(w), mkt(w), pool(s), destTok(w), mint, vaultPda(w), tokProg]`. -/
@[noinline] def cpiWithdrawInsurance (percProg : AccountView) (accs7Ptr : Ptr)
    (amount : UInt64) (mktKeyPtr : Ptr) (cooldownPtr : Ptr) (delayPtr : Ptr) (bump : UInt8)
    (op : UInt8 := IxOp.withdrawInsurance) (tag : UInt64 := TAG_INS_POOL) : SolanaM Unit := do
  let dex      ← loadU64 accs7Ptr 0
  let mkt      ← loadU64 accs7Ptr 8
  let pool     ← loadU64 accs7Ptr 16
  let destTok  ← loadU64 accs7Ptr 24
  let mint     ← loadU64 accs7Ptr 32
  let vaultPda ← loadU64 accs7Ptr 40
  let tokProg  ← loadU64 accs7Ptr 48
  let buf ← stackAlloc 736
  let metas := buf + 40
  let infos := buf + 152
  let data  := buf + 544
  let sbuf  := buf + 560
  storeU8  data 0 op
  storeU64 data 1 amount
  writeMeta metas        dex      1 0
  writeMeta (metas + 16) mkt      1 0
  writeMeta (metas + 32) pool     0 1
  writeMeta (metas + 48) destTok  1 0
  writeMeta (metas + 64) mint     0 0
  writeMeta (metas + 80) vaultPda 1 0
  writeMeta (metas + 96) tokProg  0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  mkt
  writeAccountInfo (infos + 112) pool
  writeAccountInfo (infos + 168) destTok
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) vaultPda
  writeAccountInfo (infos + 336) tokProg
  writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  writeInsPoolPdaSeedsD sbuf mktKeyPtr cooldownPtr delayPtr bump tag
  let signersArr := sbuf + 80
  let rc ← sysInvokeSignedC buf infos 7 signersArr 1
  SolanaM.require (rc == 0) rc

@[inline] def satAdd64 (a b : UInt64) : UInt64 :=
  if a > 0xFFFFFFFFFFFFFFFF - b then 0xFFFFFFFFFFFFFFFF else a + b

end Percolator.InsuranceModule
