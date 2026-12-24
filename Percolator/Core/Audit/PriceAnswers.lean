import LeanSVM.Verify.CalleeAnswers
import Percolator.Core.Audit.Cranks

/-!
# Percolator.Core.Audit.PriceAnswers

What the page of a program that hands Core a price says about Core: the price is one that Core takes, and Core's call
answers if it would succeed.
-/

set_option autoImplicit false

namespace Percolator.Core.Audit.PriceAnswers

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core.Audit.Cranks

/-- The accounts of a price update, with their writable and signer flags: the market, and the key that signs. -/
def asked (market oracle : Pubkey) : List (Pubkey × Bool × Bool) := [(market, true, false), (oracle, false, true)]

/-- Core would take the price: the market is within Core's limits, as every market is that Core made, and Core's own
`Allowed` of Op 4 holds for the call on the chain `c`. The calling program is not Core itself. -/
def CoreWouldTake (c : Chain) (caller core market oracle : Pubkey) (data : List UInt8) : Prop :=
  core ≠ caller ∧ ∃ d : Price, d.c = c ∧ d.pid = core ∧ d.sg = [oracle] ∧ d.ix = ⟨data.toArray⟩ ∧
    d.metas = metasOf (asked market oracle) ∧ Positions.Limits d.mkt.before ∧ d.Allowed

/-- ASSUMED about Solana: a call of the real Core that would succeed does succeed (`AnswersIfRuns`), on the accounts as
they are when the caller has written `written`. -/
def CoreAnswers (cpi : VerifyCpiHandler) (c : Chain) (caller core market oracle : Pubkey)
    (written : List (Pubkey × Contract.Words)) (data : List UInt8) : Prop :=
  ∀ c₁, Wrote c c₁ caller written →
    AnswersIfRuns cpi caller core Percolator.Core.program data (asked market oracle) c₁

end Percolator.Core.Audit.PriceAnswers
