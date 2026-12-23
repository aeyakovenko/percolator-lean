import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslEvent
import Percolator.Layout

/-!
# Core Op 9 `WithdrawInsurance` and Op 25 `WithdrawBuffer`: the key of a pot takes money out of it

One handler for both; the pot is which key and which sum of the market. The dex is only read.
-/
namespace Percolator.Core.Impl.PotPayout

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPubkeyQuery
open Percolator

/-- One pot of a market: the offsets of its key and of its money, and its opcode. -/
structure PotAt where
  keyOff  : UInt64
  heldOff : UInt64
  op      : UInt8

@[inline, dsl_unroll] def insurance : PotAt := ⟨Market.insuranceAuthOff, Market.insuranceOff, IxOp.withdrawInsurance⟩
@[inline, dsl_unroll] def buffer : PotAt := ⟨Market.bufferAuthOff, Market.bufferOff, IxOp.withdrawBuffer⟩

/-- Only SPL Token: Token-2022 is refused here and nowhere else. -/
@[inline] def isAllowedTokenProgram (program : Pubkey) : Bool := program == splTokenProgId

structure Read where
  amount   : UInt64
  held     : UInt64
  keyHolder : Pubkey
  token    : Pubkey
  decimals : UInt8
  bump     : UInt8

/-! The accounts, in this order. -/
abbrev dex : Fin 7 := 0
abbrev mkt : Fin 7 := 1
abbrev auth : Fin 7 := 2
abbrev dest : Fin 7 := 3
abbrev mint : Fin 7 := 4
abbrev vault : Fin 7 := 5
abbrev tok : Fin 7 := 6

/-- The vault pays `amount` to `dest`. The vault is an address of this program, which signs for it. -/
@[inline] def payment : SplTransferCall (Fin 7) Read UInt64 where
  tokProg  := tok
  src      := vault
  mint     := mint
  dst      := dest
  auth     := .pda vault TAG_DEX_VAULT dex Read.bump
  amount   := fun r _ => r.amount
  decimals := Read.decimals

/-- What is left in the pot. -/
@[inline] def compute (r : Read) : Scalar UInt64 := do
  Scalar.require (isAllowedTokenProgram r.token) PErr.invalidTokenProg
  Scalar.require (!(r.keyHolder == Pubkey.zero)) PErr.unauthorized
  Scalar.require (r.amount <= r.held) PErr.insufficientFunds
  Scalar.sub r.held r.amount

@[inline] def handler (pot : PotAt) : Handler 1 (Fin 7) 9 Read UInt64 where
  targets  := fun _ => mkt
  specs    := [(auth, { signer := true }),
               (dex, { owner := .program, minSize := Dex.size, exactSize := some Dex.size,
                       tag := some (0, MAGIC_DEX), errTag := PErr.invalidMagic }),
               (mkt, { writable := true, owner := .program, minSize := Market.size, exactSize := some Market.size,
                       tag := some (0, MAGIC_MARKET), errTag := PErr.invalidMagic })]
  distinct := [(dest, vault)]
  errAlias := PErr.aliasedAccounts
  read     := do
    Query.check (← Query.same (.field mkt Market.dexOff) (.account dex)) PErr.dexMismatch
    Query.check (← Query.same (.field mkt pot.keyOff) (.account auth)) PErr.unauthorized
    Query.check (← Query.same (.field dex Dex.quoteMintOff) (.account mint)) PErr.mintMismatch
    Query.check (← Query.same (.field dex Dex.vaultPdaOff) (.account vault)) PErr.vaultMismatch
    Query.check (← Query.same (.owner mint) (.account tok)) PErr.invalidTokenProg
    Query.check (← Query.same (.owner vault) (.account tok)) PErr.invalidTokenProg
    let amount ← Query.arg 1
    Query.check (amount > 0) PErr.invalidParams
    let held ← Query.word mkt pot.heldOff
    let keyHolder ← readKey auth
    let token ← readKey tok
    let decimals ← Query.byte dex Dex.decimalsOff
    let bump ← Query.byte dex Dex.vaultBumpOff
    return ⟨amount, held, keyHolder, token, decimals, bump⟩
  compute  := fun r _ => compute r
  fields   := fun _ _ _ left => LeanSVM.Writes.nil.put pot.heldOff left
  event    := fun r _ _ => ⟨pot.op.toUInt64, r.amount, 0, 0, 0⟩
  after    := splAfter payment

def handleWithdrawInsurance (input : Ptr) : SolanaM Unit :=
  unroll_entry_flat [handler, insurance, compute, payment, isAllowedTokenProgram, dex, mkt, auth, dest, mint, vault,
    tok] (Handler.entry (fun _ => handler insurance) getClockSlot PErr.aliasedAccounts input)

def handleWithdrawBuffer (input : Ptr) : SolanaM Unit :=
  unroll_entry_flat [handler, buffer, compute, payment, isAllowedTokenProgram, dex, mkt, auth, dest, mint, vault,
    tok] (Handler.entry (fun _ => handler buffer) getClockSlot PErr.aliasedAccounts input)

end Percolator.Core.Impl.PotPayout
