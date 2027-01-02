import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.Arguments
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.VerifiedCpiHandler
import Percolator.Records
import Percolator.Core.Impl.NewMoney
import Percolator.Core.Impl.Settle

/-!
# Core Ops 6, 8 and 24: somebody pays into a portfolio, or into a pot of a market

One handler for the three; they differ in the record that grows. The dex is only read.
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.Deposit

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open Percolator
open Percolator.Rec (Dex Market Portfolio)

accounts Deposit := dex, goal, payer, source, mint, vault, token

/-- What the instruction reads. -/
structure Seen (ε : Type) where
  (amount held : UInt64)
  (decimals : UInt8)
  /-- What the record needs besides the sum that grows. -/
  more : ε

open Deposit in
/-- `source` pays the amount to the vault of the dex; `payer` signs for it. Only SPL Token: Token-2022 is refused. -/
@[inline] def payment {ε : Type} : SplTransferCall (Fin Deposit.count) (Seen ε) UInt64 where
  tokProg  := token
  src      := source
  mint     := mint
  dst      := vault
  auth     := .signer payer
  amount   := fun v _ => v.amount
  decimals := Seen.decimals
  programs := .classic

/-- The data of ops 6, 8 and 24, after the op. -/
arguments DepositArgs where
  amount : u64

open Deposit in
/-- Ops 6, 8 and 24. `record` is what the account `goal` must be, `dexOfGoal` and `open_`
    ask about it and `held` is the sum that grows.
    `set` writes it, from what `more` read, the amount and the new sum. -/
@[inline] def pay {ε : Type} (op : UInt8) (record : AccountSpec (Fin Deposit.count))
    (dexOfGoal : Query (Fin Deposit.count) DepositArgs.len.toNat Bool)
    (open_ : Query (Fin Deposit.count) DepositArgs.len.toNat Unit)
    (held : Query (Fin Deposit.count) DepositArgs.len.toNat UInt64)
    (more : Query (Fin Deposit.count) DepositArgs.len.toNat ε)
    (set : ε → UInt64 → UInt64 → Writes) (_ : UInt64) :
    Handler 1 (Fin Deposit.count) DepositArgs.len (Seen ε) UInt64 where
  targets  := fun _ => goal
  specs    := [(payer, { signer := true }), (dex, Dex.account {}), (goal, record)]
  errAlias := PErr.aliasedAccounts
  read     := do
    Query.check (← dexOfGoal) PErr.dexMismatch
    open_
    Query.check (← same (Dex.q.quoteMint dex) (.account mint)) PErr.mintMismatch
    Query.check (← same (Dex.q.vaultPda dex) (.account vault)) PErr.vaultMismatch
    -- an account without lamports is gone after the transaction, with its tokens
    requireLamports source
    requireLamports vault
    let amount ← DepositArgs.arg.amount
    Query.check (amount > 0) PErr.invalidParams
    return ⟨amount, ← held, ← Dex.q.decimals dex, ← more⟩
  compute  := fun v _ => Scalar.add v.held v.amount
  fields   := fun _ v _ sum => set v.more v.amount sum
  event    := fun v _ _ => ⟨op.toUInt64, v.amount, 0, 0, 0⟩
  after    := splAfter payment

open Deposit in
/-- A pot of a market is paid into until the market is resolved. -/
@[inline] def notResolved : Query (Fin Deposit.count) DepositArgs.len.toNat Unit := do
  let status ← Market.q.status goal
  Query.check (status == STATUS_ACTIVE || status == STATUS_WINDDOWN) PErr.invalidStatus

open Deposit in
@[inline] def collateral (now : UInt64) : Handler 1 (Fin Deposit.count) DepositArgs.len (Seen Unit) UInt64 :=
  pay IxOp.depositCollateral (Portfolio.accountOf Rec.Portfolio.accountSize { writable := true })
    (same (Portfolio.q.dex goal) (.account dex)) (Pure.pure ()) (Portfolio.q.capital goal)
    (Pure.pure ()) (fun _ _ v => Portfolio.Put.writes (.capital v) (.put 0 Rec.Portfolio.cleanWord .nil)) now

open Deposit in
/-- What a deposit into the cross-margin buffer reads of the new money, and the hour of the clock.
    The buffer and what it has lent stay within one field together, so that the money that counts can be counted. -/
@[inline] def newMoneyNow (hour : UInt64) : Query (Fin Deposit.count) DepositArgs.len.toNat (NewMoney × UInt64) := do
  let lent ← Market.q.crossMarginLent goal
  let buffer ← Market.q.crossMarginBuffer goal
  Query.check ((← DepositArgs.arg.amount) ≤ Settle.excess (Settle.excess Settle.most lent) buffer) PErr.invalidParams
  return (⟨← Market.q.newMoney goal, ← Market.q.newNow goal, ← Market.q.newWindow goal⟩, hour)

open Deposit in
/-- Op 8. What is deposited is new money. -/
@[inline] def crossMarginBuffer (clock : Handler.ClockNow) :
    Handler 1 (Fin Deposit.count) DepositArgs.len (Seen (NewMoney × UInt64)) UInt64 :=
  pay IxOp.depositCrossMarginBuffer (Market.account { writable := true }) (same (Market.q.dex goal) (.account dex))
    notResolved (Market.q.crossMarginBuffer goal) (newMoneyNow (clock.unixTime / 3600))
    (fun n amount sum =>
      let m := (n.1.rolled n.2).add amount
      Market.set [.crossMarginBuffer sum, .newMoney m.money, .newNow m.now, .newWindow m.window])
    clock.slot

open Deposit in
@[inline] def bankruptcyBuffer (now : UInt64) : Handler 1 (Fin Deposit.count) DepositArgs.len (Seen Unit) UInt64 :=
  pay IxOp.depositBankruptcyBuffer (Market.account { writable := true }) (same (Market.q.dex goal) (.account dex))
    notResolved (Market.q.bankruptcyBuffer goal) (Pure.pure ())
    (fun _ _ v => Market.set [.bankruptcyBuffer v]) now

end Percolator.Core.Impl.Deposit
