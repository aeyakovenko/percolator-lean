import ExitImplS
set_option autoImplicit false
namespace Percolator.InsuranceModule
open LeanSVM LeanSVM.Input LeanSVM.CPI Percolator
open LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslBoundCpiExt
open Percolator.InsuranceModule.Rec
open Percolator.Core.Rec (Market)

open Deposit LeanSVM.Verify.Query in
/-- `depositRead`, and Core is the one that the pool names (when landing: a line of `depositRead`). -/
@[inline] def depositReadH : Query (Fin 10) 17 DepositRead := do
  check (← same (Pool.q.percolatorProg pool) (.account core)) IErr.progMismatch
  depositRead

open Deposit in
/-- Op 1 (`Deposit`): deposit `amount` quote tokens for at least `minShares` pool shares.
    Accounts: `pool (W), receipt (W), owner (S), dex (W), mkt (W), src (W), mint, vault (W), token, core`.
    Ix data: `[1, amount:u64, minShares:u64]`. An unused receipt also signs. More than ten accounts are refused. -/
@[inline] def depositH (_ : UInt64) : Handler 2 (Fin Deposit.count) 17 DepositRead DepositPlan where
  targets := fun i => if i = 0 then pool else receipt
  specs := [
    (pool, Pool.account { writable := true }),
    (receipt, { writable := true, owner := .program, minSize := Receipt.size }),
    (owner, { signer := true }),
    (dex, { writable := true }),
    (mkt, { writable := true, owner := .account core, minSize := Market.size,
            tag := some (0, Market.marker), errTag := PErr.invalidMagic }),
    (src, { writable := true }),
    (vault, { writable := true })]
  distinct := [(pool, receipt)]
  errAlias := PErr.aliasedAccounts
  read := depositReadH
  compute := depositPrice
  fields := fun i a slot b => if i = 0 then Pool.set [.totalShares b.newTotal] else
    Receipt.set [.header, .shares b.newShares, .pool a.poolKey, .owner a.ownerKey, .lastDepositSlot slot,
      .startSlot slot, .minShares (if a.shares == 0 || a.oldMin > b.newShares then b.newShares else a.oldMin)]
  after := depositCpi.toAfter
  event := fun a _ b => ⟨EVT_INS_DEPOSIT, a.amount, b.minted, b.newTotal, a.nav⟩

def depositEntryH (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly depositH LeanSVM.getClockSlot PErr.aliasedAccounts input
end Percolator.InsuranceModule
namespace Percolator.InsuranceModule
open LeanSVM LeanSVM.Verify
def rowsD : CheckedDispatch.OpcodeRows := [(1, depositEntryH)]
def dispatchD (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rowsD PErr.invalidInstruction input)
theorem tableD : dispatchD = CheckedDispatch.dispatchRows rowsD PErr.invalidInstruction := rfl
theorem depositEntryH_eq : depositEntryH = CheckedDispatch.exactly 10
    (Handler.entry depositH LeanSVM.getClockSlot PErr.aliasedAccounts) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun e => CheckedDispatch.exactly 10 e Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input
end Percolator.InsuranceModule
