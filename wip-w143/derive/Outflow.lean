import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Audit.Cranks
import Percolator.Core.Audit.PayIn
import Percolator.Core.Audit.Portfolio
import Percolator.Core.Audit.ClearPosition
import Percolator.Core.Audit.Resolve
import Percolator.Core.Audit.OwnerOps
import Percolator.Core.Audit.InitDex
import Percolator.Core.Audit.CreateMarket
import Percolator.Core.Audit.Takeover
import Percolator.Core.Audit.TradeOp11
import Percolator.Core.Audit.TradeOp23

/-! Old list "the vault falls only in operations 7, 9, 12, 21, 25" (`core_outflow_ops_exhaustive`,
`typedChainTrace_no_unauthorized_outflow`): every OTHER row of the table does not lower the vault's tokens, from its own
page. Which rows there are: `Program.OnlyListed`; that the program does
what a row's entry does: `Core.routes`. The paying rows are 7, 9, 21, 25. The old
liquidation paid its fee in tokens; the new takeover (15) and Op 12 pay none. -/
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

theorem op13 (closes : ClearPosition.ClosesOnePosition) (r : ClearPosition.Call) (h : r.Happened) (v : Pubkey)
    (out : v ∉ [r.mkt.key, r.pfl.key]) : tokens r.after v = tokens r.c v :=
  same_tokens (fun _ k => r.after_of_onlyChanges h.1 (closes r h).2.2.2.2.2.2.1 k) out

/-- The takeover. -/
theorem op15 (frame : TakeoverText.OnlyTheseAccounts) (r : TakeoverText.Call) (h : r.Happened) (v : Pubkey)
    (out : v ∉ [r.hit.market, r.loser.key, r.taker.key]) : tokens r.after v = tokens r.c v :=
  same_tokens (fun _ k => r.after_of_onlyChanges h.1 (frame r h).1 k) out

/-- Both trades. `written` is the matcher's account in Op 23, none in Op 11. -/
theorem deal_tokens (d : TradeText.Deal) (written : List Pubkey) (frame : TradeText.NothingElseChanges d written)
    (v : Pubkey) (out : v ∉ d.a :: d.b :: written ++ d.fills.map (·.market)) : tokens d.after v = tokens d.before v :=
  same_tokens frame.1 out

theorem op11 (does : TradeOp11.WhatItDoes) (t : TradeOp11.Call) (h : t.Happened) (v : Pubkey)
    (out : v ∉ t.buyer.key :: t.seller.key :: t.fills.map (·.market)) : tokens t.after v = tokens t.c v :=
  deal_tokens t.deal [] (does t h).1.2.2.2.2.2.2.2.2.2.2.2.1 v out

theorem op23 (does : TradeOp23.WhatItDoes) (t : TradeOp23.Call) (h : t.Happened) (v : Pubkey)
    (out : v ∉ t.deal.a :: t.deal.b :: [t.ctx.key] ++ t.deal.fills.map (·.market)) :
    tokens t.after v = tokens t.c v :=
  deal_tokens t.deal [t.ctx.key] (does t h).1.2.2.2.2.2.2.2.2.2.2.2.1 v out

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

#print axioms OldFromNewOutflow.same_tokens
#print axioms OldFromNewOutflow.op0
#print axioms OldFromNewOutflow.op2
#print axioms OldFromNewOutflow.op4
#print axioms OldFromNewOutflow.op5
#print axioms OldFromNewOutflow.op14
#print axioms OldFromNewOutflow.op16
#print axioms OldFromNewOutflow.op17
#print axioms OldFromNewOutflow.op22
#print axioms OldFromNewOutflow.op19
#print axioms OldFromNewOutflow.op26
#print axioms OldFromNewOutflow.op10_12
#print axioms OldFromNewOutflow.op13
#print axioms OldFromNewOutflow.op15
#print axioms OldFromNewOutflow.deal_tokens
#print axioms OldFromNewOutflow.op11
#print axioms OldFromNewOutflow.op23
#print axioms OldFromNewOutflow.op6_8_24
