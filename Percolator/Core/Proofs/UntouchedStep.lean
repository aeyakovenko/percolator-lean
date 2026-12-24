import Percolator.Core.Proofs.PaysStep

/-!
# `Untouched` (2a of the headline page) over the rows of the table

Each operation owes: without the signature of a portfolio's owner, and when the portfolio names no matcher, a call
that names no market of the portfolio leaves its positions and takes no money.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Untouch

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- The positions of `p` stay, and it has no less money. -/
def Left (c c' : Chain) (p : Pubkey) : Prop := positions c' p = positions c p ∧ money c p ≤ money c' p

/-- What the call may not contain: the owner's signature, and a market of the portfolio. Only Op 23 asks that the
portfolio has no matcher. -/
def Stranger (op : UInt8) (c : Chain) (p : Pubkey) (metas : List TxAccMeta) (sg : List Pubkey) : Prop :=
  (portfolioAt c p).owner ∉ sg ∧ (op = IxOp.tradeWithMatcher → (portfolioAt c p).matcherCtx = Pubkey.zero) ∧
  ∀ k ∈ marketKeys c p, ∀ m ∈ metas, m.key ≠ k

/-- One for each `IxOp`. -/
def UntouchedOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg data calls,
  dep.entrypoint = Percolator.Core.program → Sane c dep.progId dex → byteArrayRead data 0 = op →
  EntryStep dep c (.ours metas sg data calls) c' → PortfolioOf c dep.progId dex p → Stranger op c p metas sg →
  Left c c' p

theorem of_handler {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → ∀ dex p, Sane d.c d.pid dex → PortfolioOf d.c d.pid dex p →
      Stranger op d.c p d.metas d.sg → Left d.c d.committed p) :
    UntouchedOpStep op := by
  intro dep dex p c c' metas sg data calls entry sane byte step is stranger
  refine Pays.of_call routed (Q := fun b => Left c b p) entry byte step (fun d ok pid same ms sgs => ?_)
  have := each d ok dex p (by rw [pid, same]; exact sane) (by rw [pid, same]; exact is)
    (by rw [same, ms, sgs]; exact stranger)
  rwa [same] at this

/-- An operation that leaves every portfolio's positions, and takes none of its money, whoever calls it. -/
def SameOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg data calls,
  dep.entrypoint = Percolator.Core.program → Sane c dep.progId dex → byteArrayRead data 0 = op →
  EntryStep dep c (.ours metas sg data calls) c' → PortfolioOf c dep.progId dex p → Left c c' p

theorem same_of_handler {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → ∀ dex p, Sane d.c d.pid dex → PortfolioOf d.c d.pid dex p →
      Left d.c d.committed p) :
    SameOpStep op := by
  intro dep dex p c c' metas sg data calls entry sane byte step is
  refine Pays.of_call routed (Q := fun b => Left c b p) entry byte step (fun d ok pid same _ _ => ?_)
  have := each d ok dex p (by rw [pid, same]; exact sane) (by rw [pid, same]; exact is)
  rwa [same] at this

theorem SameOpStep.untouched {op : UInt8} (same : SameOpStep op) : UntouchedOpStep op :=
  fun dep dex p c c' metas sg data calls entry sane byte step is _ =>
    same dep dex p c c' metas sg data calls entry sane byte step is

/-- **2a of the headline page.** -/
theorem untouched (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, UntouchedOpStep op) : Untouched := by
  intro dep dex p c c' metas sg ⟨entry, sane, data, calls, step⟩ is unsigned none apart
  obtain ⟨bounds, ran⟩ := step.ran
  rw [entry] at ran
  have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
  exact each _ listed dep dex p c c' metas sg data calls entry sane rfl step is ⟨unsigned, fun _ => none, apart⟩

/-- The data of an account decides its positions and its money. -/
theorem same_data {c c' : Chain} {p : Pubkey} (data : (c'.acctOrEmpty p).data = (c.acctOrEmpty p).data) :
    Left c c' p := by
  have held : positions c' p = positions c p := by
    unfold positions
    rw [data]
  have paid : money c' p = money c p := by
    unfold money portfolioAt
    rw [data]
  exact ⟨held, Nat.le_of_eq paid.symm⟩

end Percolator.Core.Proofs.Untouch
