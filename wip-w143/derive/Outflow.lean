import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Audit.Cranks
import Percolator.Core.Audit.PayIn
import Percolator.Core.Audit.Portfolio
import Percolator.Core.Audit.ClearPosition
import Percolator.Core.Audit.Resolve
import Percolator.Core.Audit.OwnerOps
import Percolator.Core.Audit.InitDex
import Percolator.Core.Audit.CreateMarket

/-! Old list "the vault falls only in operations 7, 9, 12, 21, 25" (`core_outflow_ops_exhaustive`,
`typedChainTrace_no_unauthorized_outflow`): every OTHER row of the table does not lower the vault's tokens, from its own
page. Checked on `core-landing` 592cc254. Which rows there are: `Program.OnlyListed`; that the program does
what a row's entry does: `Core.routes`. 12 (the takeover pays no tokens) has no page on that branch: its mode 0 is
`Portfolio`. The paying rows are 7, 9, 21, 25. Not in the table yet: 11, 15
(takeover), 23. -/
set_option autoImplicit false

namespace OldFromNewOutflow
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

/-- Tokens stay where the account is not among those that the call changes. -/
theorem same_tokens {c c' : Chain} {keys : List Pubkey} {vault : Pubkey}
    (frame : ∀ k, k ∉ keys → c'.acctOrEmpty k = c.acctOrEmpty k) (outside : vault ∉ keys) :
    tokens c' vault = tokens c vault := by
  unfold tokens; rw [frame vault outside]

/-- Op 0 makes the vault of the new DEX; the vaults of all others stay. -/
theorem op0 (e : InitDex.NothingElseChanges) (d : InitDex.Call) (ok : d.ok) (v : Pubkey)
    (out : v ∉ [d.dex.key, d.payer.key, d.vault.key]) : tokens d.after v = tokens d.c v :=
  same_tokens (fun _ h => d.after_of_onlyChanges ok (e d ok).1 h) out

theorem op2 (e : CreateMarket.NothingElseChanges) (d : CreateMarket.Call) (ok : d.ok) (v : Pubkey)
    (out : v ∉ [d.dex.key, d.market.key]) : tokens d.after v = tokens d.c v :=
  same_tokens (fun _ h => d.after_of_onlyChanges ok (e d ok).1 h) out

section Cranks
open Percolator.Core.Audit.Cranks

theorem op4 (e : Price.Effect) (d : Price) (ok : d.ok) (v : Pubkey) (out : v ∉ [d.mkt.key]) :
    tokens d.after v = tokens d.c v :=
  same_tokens (fun _ h => d.after_of_onlyChanges ok (e d ok).2.2.2 h) out

theorem op5 (e : NewPfl.Effect) (d : NewPfl) (ok : d.ok) (v : Pubkey) (out : v ∉ [d.pfl.key]) :
    tokens d.after v = tokens d.c v :=
  same_tokens (fun _ h => d.after_of_onlyChanges ok (e d ok).2.2.2.2 h) out

theorem op14 (e : WindDown.Effect) (d : WindDown) (ok : d.ok) (v : Pubkey) (out : v ∉ [d.mkt.key]) :
    tokens d.after v = tokens d.c v :=
  same_tokens (fun _ h => d.after_of_onlyChanges ok (e d ok).2.2.2 h) out

end Cranks

section End
open Percolator.Core.Audit.Resolve

theorem op16 (e : ResolveCall.Effect) (d : ResolveCall) (ok : d.ok) (v : Pubkey) (out : v ∉ [d.mkt.key]) :
    tokens d.after v = tokens d.c v :=
  same_tokens (fun _ h => d.after_of_onlyChanges ok (e d ok).2.2.2 h) out

theorem op17 (e : ClaimCall.Effect) (d : ClaimCall) (ok : d.ok) (v : Pubkey) (out : v ∉ [d.mkt.key, d.pfl.key]) :
    tokens d.after v = tokens d.c v :=
  same_tokens (fun _ h => d.after_of_onlyChanges ok (e d ok).2.2.2.2.2.2.2.2 h) out

end End

section Owner
open Percolator.Core.Audit.OwnerOps

theorem op22 (e : Matcher.Effect) (d : Matcher) (ok : d.ok) (v : Pubkey) (out : v ∉ [d.pfl.key]) :
    tokens d.after v = tokens d.c v :=
  same_tokens (fun _ h => d.after_of_onlyChanges ok (e d ok).2.2.2.2 h) out

theorem op19 (e : ClosePfl.Effect) (d : ClosePfl) (ok : d.ok) (v : Pubkey) (out : v ∉ [d.pfl.key, d.owner.key]) :
    tokens d.after v = tokens d.c v :=
  same_tokens (fun _ h => d.after_of_onlyChanges ok (e d ok).2.2.2 h) out

theorem op26 (e : CloseMkt.Effect) (d : CloseMkt) (ok : d.ok) (v : Pubkey) (out : v ∉ [d.mkt.key, d.dest.key]) :
    tokens d.after v = tokens d.c v :=
  same_tokens (fun _ h => d.after_of_onlyChanges ok (e d ok).2.2.2 h) out

end Owner

/-- Refresh (10) and mode 0 of Liquidate (12). -/
theorem op10_12 (frame : PortfolioText.OnlyTheseAccounts) {op : UInt8} (r : PortfolioText.Call op)
    (which : r.isRefresh ∨ r.isClose) (ok : r.ok) (v : Pubkey)
    (out : v ∉ r.portfolio.key :: r.markets.map (·.key)) : tokens r.after v = tokens r.c v :=
  same_tokens (fun _ h => r.after_of_onlyChanges ok (frame r which ok).1 h) out

theorem op13 (closes : ClearPosition.ClosesOnePosition) (r : ClearPosition.Clear) (v : Pubkey)
    (out : v ∉ [r.mkt.key, r.pfl.key]) : tokens r.after v = tokens r.c v := by
  have frame := (closes r).2.2.2.2.2.1
  unfold tokens Chain.acctOrEmpty
  rw [frame v out]

/-- Deposits (6, 8, 24): the vault only gains (of the chain right after the instruction). -/
theorem op6_8_24 (arrive : PayIn.TokensArrive) (kind : PayIn.Goal) (d : PayIn.Call kind) (ok : d.ok) :
    tokens d.c d.vault.key ≤ tokens d.committed d.vault.key := by
  have t := (arrive kind d ok).2.2.2
  have owner : (d.committed.acctOrEmpty d.vault.key).owner = splTokenProgId :=
    t.destinationBytes.1.trans t.destination.1
  unfold tokens
  simp only [owner, t.destination.1, true_or, ite_true]
  have := t.arrived
  omega

end OldFromNewOutflow
