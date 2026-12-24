import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.TradeSignedDone
import Percolator.Core.Proofs.TradeWithMatcherRun

/-!
The old refusals of the two trade calls, and that an accepted call on a reached chain is one the trade sentences speak
of (`op11_reached`, `op23_reached`). Compiled against core-386-wmain e8d8f3d8 (core-386-wwalk-table does not build).

No condition on the chain: an unsigned or aliased Op 11, and every old refusal of Op 23. No `Sane`, no
`NotATokenProgram`, on every chain. A price above the maximum needs the trade sentences, so it is said of every chain
that Core has reached.

TradeRejectsUnsignedOrAliased: `op11_unsigned_refused`, `op11_price_refused` (weaker: a price above the maximum in a
  market with quantity 0 is ignored; a reached chain and a program id that is no token program)
TradeWithMatcherRejectsUnsignedOrBadMatcher: `op23_refused` (weaker: `executable = false` is not a refusal)
-/
set_option autoImplicit false

namespace OldRefusedRows

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Proofs

theorem op11_read (t : TradeOp11.Call) (ok : t.ok) : ∃ count : 5 ≤ t.metas.length, ∃ a,
    TradeSignedRead.Read (TradeSignedDone.seen t count) a := by
  obtain ⟨count, b, out, before, -⟩ := TradeSignedDone.ran t ok
  obtain ⟨a, read⟩ := TradeSignedDone.before_read before
  exact ⟨count, a, TradeSignedRead.read_ok read⟩

theorem op11_unsigned_refused (t : TradeOp11.Call)
    (bad : ¬ t.buyerOwner.signed ∨ ¬ t.sellerOwner.signed ∨ t.buyer.key = t.seller.key) :
    ¬ t.ok ∧ t.after = t.c := by
  have no : ¬ t.ok := fun ok => by
    obtain ⟨count, a, r⟩ := op11_read t ok
    rcases bad with h | h | h
    · have := r.signed.1
      change decide (t.buyerOwner.key ∈ t.sg) = true at this
      have signed : t.buyerOwner.key ∈ t.sg := of_decide_eq_true this
      exact h signed
    · have := r.signed.2
      change decide (t.sellerOwner.key ∈ t.sg) = true at this
      have signed : t.sellerOwner.key ∈ t.sg := of_decide_eq_true this
      exact h signed
    · exact r.apart h
  exact ⟨no, t.refused no⟩

/-- On a reached chain an accepted call is one that `OldTradeRows.op11_old` speaks of: no `Sane` to trust. -/
theorem op11_reached (dep : Deployment) (t : TradeOp11.Call) (reached : Reached Percolator.Core.program dep t.c)
    (pid : t.pid = dep.progId) (token : NotATokenProgram t.pid) (ok : t.ok) : t.Happened := by
  obtain ⟨count, a, r⟩ := op11_read t ok
  have dex : DexOf t.c t.pid t.dex.key := TradeSignedDone.dex_ok t count r
  refine ⟨ok, ?_, token⟩
  rw [pid] at dex ⊢
  exact (Never.staysSane dep t.c t.dex.key reached dex).1

theorem op23_reached (dep : Deployment) (t : TradeOp23.Call) (reached : Reached Percolator.Core.program dep t.c)
    (pid : t.pid = dep.progId) (token : NotATokenProgram t.pid) (ok : t.ok) : t.Happened := by
  obtain ⟨count, b, c₂, out, before, -⟩ := TradeWithMatcherRun.ran t ok
  obtain ⟨_, pre, -⟩ := (OfferCall.Join.before_iff ..).mp before
  obtain ⟨-, read⟩ := OfferCall.Join.preEval_ok _ pre
  have r := TradeWithMatcherRead.read_ok read
  have dex : DexOf t.c t.pid t.dex.key :=
    TradeWithMatcherRun.dex_ok (TradeChain.from_inputs t.pid t.fits count) rfl r
  refine ⟨ok, ?_, token⟩
  rw [pid] at dex ⊢
  exact (Never.staysSane dep t.c t.dex.key reached dex).1

theorem op11_price_refused (dep : Deployment) (t : TradeOp11.Call)
    (reached : Reached Percolator.Core.program dep t.c) (pid : t.pid = dep.progId) (token : NotATokenProgram t.pid)
    (bad : ∃ f ∈ t.fills, MAX_PRICE.toNat < f.price) : ¬ t.ok ∧ t.after = t.c := by
  have no : ¬ t.ok := fun ok => by
    obtain ⟨-, -, fits, -⟩ := TradeSignedDone.onlyIf t (op11_reached dep t reached pid token ok)
    obtain ⟨f, mem, big⟩ := bad
    exact Nat.not_lt.mpr (fits f mem).2.1 big
  exact ⟨no, t.refused no⟩

theorem op23_refused (t : TradeOp23.Call)
    (bad : ¬ t.takerOwner.signed ∨ t.maker.before.matcherCtx ≠ t.ctx.key ∨
      t.maker.before.matcherCtx = Pubkey.zero ∨ t.ctx.old.owner ≠ t.matcher.key ∨ t.matcher.key = t.pid ∨
      t.taker.key = t.maker.key) : ¬ t.ok ∧ t.after = t.c := by
  have no : ¬ t.ok := fun ok => by
    obtain ⟨count, b, c₂, out, before, other, -⟩ := TradeWithMatcherRun.ran t ok
    obtain ⟨_, pre, -⟩ := (OfferCall.Join.before_iff ..).mp before
    obtain ⟨-, read⟩ := OfferCall.Join.preEval_ok _ pre
    have r := TradeWithMatcherRead.read_ok read
    have signed : t.takerOwner.key ∈ t.sg := by
      have := r.signed
      change decide (t.takerOwner.key ∈ t.sg) = true at this
      exact of_decide_eq_true this
    have chosen : t.maker.before.matcherCtx = t.ctx.key ∧ t.ctx.key ≠ Pubkey.zero :=
      ⟨r.matcher.1, r.matcher.2.1⟩
    have owner : t.ctx.old.owner = t.matcher.key := r.matcher.2.2.1
    rcases bad with h | h | h | h | h | h
    · exact h signed
    · exact h chosen.1
    · exact chosen.2 (chosen.1.symm.trans h)
    · exact h owner
    · exact other h
    · exact r.apart h
  exact ⟨no, t.refused no⟩

end OldRefusedRows

#print axioms OldRefusedRows.op11_unsigned_refused
#print axioms OldRefusedRows.op11_price_refused
#print axioms OldRefusedRows.op23_refused
#print axioms OldRefusedRows.op11_reached
#print axioms OldRefusedRows.op23_reached
