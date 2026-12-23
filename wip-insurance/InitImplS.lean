import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.HandlerMeetsCreate
import Percolator.Core.Proofs.Records
import Percolator.Insurance.Proofs.Records
import Percolator.Insurance.Impl.Helpers

set_option autoImplicit false

namespace Percolator.InsuranceModule
open LeanSVM LeanSVM.Input Percolator
open LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery
open Percolator.InsuranceModule.Rec
open Percolator.Core.Rec (Market)

/-- The two kinds of pool. Each has its own instructions `InitPool` and `Withdraw`, and its own addresses. -/
inductive PoolKind | insurance | buffer
namespace PoolKind
@[inline] def byte : PoolKind → UInt8 | insurance => 0 | buffer => 1
/-- The first seed of the address: "insp" or "bufp". -/
@[inline] def tag : PoolKind → UInt32 | insurance => 0x70736E69 | buffer => 0x70667562
@[inline] def initOp : PoolKind → UInt8 | insurance => 0 | buffer => 7
@[inline] def withdrawOp : PoolKind → UInt8 | insurance => 2 | buffer => 8
/-- Where the market names the account that may take this kind of money out. -/
@[inline] def authOff : PoolKind → UInt64 | insurance => Market.insuranceAuthOff | buffer => Market.bufferAuthOff
end PoolKind

accounts InitPool := pool, payer, mkt, dex, mint, core, sys

/-- What a new pool stores. -/
structure InitView where
  cooldown : UInt64
  delay : UInt64
  marketId : UInt64
  core : Pubkey
  dex : Pubkey
  market : Pubkey
  mint : Pubkey

/-- The pool that the payer pays for, at the one address of its kind, market and waiting times. -/
@[inline] def newPool (kind : PoolKind) : CreateCall (Fin InitPool.count) InitView Unit where
  address := { tag := kind.tag, seed1 := .account InitPool.mkt, seed2 := .u64Ix 1, seed3 := .u64Ix 9,
               account := InitPool.pool }
  payer := InitPool.payer
  system := InitPool.sys
  size := Pool.size
  contents := fun v _ _ bump => Pool.init
    { bump, poolKind := kind.byte, reserved := 0, cooldownSlots := v.cooldown, totalShares := 0,
      percolatorProg := v.core, dex := v.dex, market := v.market, quoteMint := v.mint,
      withdrawDelaySlots := v.delay, marketId := v.marketId }

open InitPool in
/-- The checks of `InitPool`: Core's market and DEX, and the market names this pool.
    Accounts: `pool (W), payer (W, S), mkt, dex, mint, core, sys`. Ix data: `[op, cooldown:u64, delay:u64]`. -/
@[inline] def initPool (kind : PoolKind) (_ : UInt64) : VerifiedHandlerN 0 (Fin InitPool.count) 17 InitView Unit where
  targets := nofun
  specs := [(pool, { writable := true }), (payer, { signer := true, writable := true }),
    (mkt, { owner := .account core, minSize := Market.size, tag := some (0, Market.marker),
            errTag := PErr.invalidMagic }),
    (dex, { owner := .account core, minSize := Dex.size, tag := some (0, MAGIC_DEX), errTag := PErr.invalidMagic })]
  errAlias := PErr.aliasedAccounts
  read := do
    check (← same (Market.q.dex mkt) (.account dex)) IErr.dexMismatch
    check (← same (.field mkt kind.authOff) (.account pool)) IErr.authMismatch
    check (← same (.field dex DexOff.quoteMint) (.account mint)) IErr.mintMismatch
    let cooldown ← arg 1
    check (cooldown <= MAX_COOLDOWN_SLOTS) PErr.invalidParams
    let delay ← arg 9
    check (delay <= MAX_WITHDRAW_DELAY_SLOTS) PErr.invalidParams
    return { cooldown, delay, marketId := ← Market.q.marketId mkt, core := ← readKey core, dex := ← readKey dex
             market := ← readKey mkt, mint := ← readKey mint }
  compute := fun _ _ => return ()
  fields := nofun
  event := fun v _ _ => ⟨EVT_INS_INIT, v.cooldown, v.delay, kind.byte.toUInt64, 0⟩

def initInsuranceEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly InitPool.count (fun input =>
    unroll_entry (Handler.createEntry (newPool .insurance) (initPool .insurance) PErr.aliasedAccounts input)) (input := input)
def initBufferEntry (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly InitPool.count (fun input =>
    unroll_entry (Handler.createEntry (newPool .buffer) (initPool .buffer) PErr.aliasedAccounts input)) (input := input)

theorem initInsurance_eq : initInsuranceEntry = CheckedDispatch.exactly InitPool.count
    (Handler.createEntry (newPool .insurance) (initPool .insurance) PErr.aliasedAccounts) := rfl
theorem initBuffer_eq : initBufferEntry = CheckedDispatch.exactly InitPool.count
    (Handler.createEntry (newPool .buffer) (initPool .buffer) PErr.aliasedAccounts) := rfl

def handlers : PoolKind → Ptr → SolanaM Unit
  | .insurance => initInsuranceEntry
  | .buffer => initBufferEntry
theorem handlers_eq (kind : PoolKind) : handlers kind = CheckedDispatch.exactly InitPool.count
    (Handler.createEntry (newPool kind) (initPool kind) PErr.aliasedAccounts) := by
  cases kind <;> rfl
def rows : CheckedDispatch.OpcodeRows := [(0, initInsuranceEntry), (7, initBufferEntry)]
def dispatch2 (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows PErr.invalidInstruction input)
theorem table : dispatch2 = CheckedDispatch.dispatchRows rows PErr.invalidInstruction := rfl
end Percolator.InsuranceModule
