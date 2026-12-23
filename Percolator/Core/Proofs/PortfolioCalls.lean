import Percolator.Core.Proofs.PortfolioSteps

/-!
# A successful refresh or mode 0 as a call of the portfolio page, with the same accounts and signers
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.PortfolioCalls

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Never
open Percolator.Core.Impl
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
open Percolator.Core.Audit.PortfolioText Percolator.Core.Proofs.PortfolioSane in
open Percolator.Core.Audit.PortfolioText Percolator.Core.Proofs.PortfolioSane in

theorem refresh (d : Attempt Impl.PortfolioProgram.refresh.entry IxOp.refreshLeg 0) (ok : d.ok) :
    ∃ r : PortfolioText.Call IxOp.refreshLeg,
      r.ok ∧ r.c = d.c ∧ r.pid = d.pid ∧ r.metas = d.metas ∧ r.sg = d.sg ∧ r.committed = d.committed := by
  have ran := Eq.subst (motive := fun e => RanCalling e d.c d.metas d.sg d.ix d.pid d.committed d.calls)
    Impl.PortfolioProgram.refresh.entry_eq (d.ran ok)
  obtain ⟨st, post, same, stack, now, -, -, -, -, -, -, -, -, run, done, -⟩ := ran
  obtain ⟨count, -⟩ := Impl.PortfolioWalk.refresh.ran Impl.PortfolioProgram.refresh.wellFormed d.fits
    ⟨st, post, same, stack, now, run, done⟩
  let r : PortfolioText.Call IxOp.refreshLeg :=
    ⟨d.c, d.pid, d.sg, d.ix, d.metas, d.cpi, d.linked, d.returns, count, d.fits, d.opcode, d.policy, d.unlinked⟩
  have entry : Impl.PortfolioProgram.Program.entry ACC_MEM_LO r.start =
      Impl.PortfolioProgram.refresh.entry ACC_MEM_LO d.start :=
    PortfolioRan.refresh_start.trans
      (congrFun (congrFun Impl.PortfolioProgram.refresh.entry_eq.symm ACC_MEM_LO) d.start)
  obtain ⟨end_, finished⟩ := ok
  have fine : r.ok := ⟨end_, entry.trans finished⟩
  have committed : r.committed = d.committed := by
    unfold Attempt.committed
    rw [entry, finished]
  exact ⟨r, fine, rfl, rfl, rfl, rfl, committed⟩

theorem close (d : Attempt Impl.PortfolioProgram.closeBroken.entry IxOp.liquidate 0) (ok : d.ok) :
    ∃ r : PortfolioText.Call IxOp.liquidate,
      r.ok ∧ r.c = d.c ∧ r.pid = d.pid ∧ r.metas = d.metas ∧ r.sg = d.sg ∧ r.committed = d.committed
      ∧ r.isClose := by
  have ran := Eq.subst (motive := fun e => RanCalling e d.c d.metas d.sg d.ix d.pid d.committed d.calls)
    Impl.PortfolioProgram.closeBroken.entry_eq (d.ran ok)
  obtain ⟨st, post, same, stack, now, -, -, -, -, -, -, -, -, run, done, -⟩ := ran
  obtain ⟨count, -⟩ := Impl.PortfolioWalk.closeBroken.ran Impl.PortfolioProgram.closeBroken.wellFormed d.fits
    ⟨st, post, same, stack, now, run, done⟩
  let r : PortfolioText.Call IxOp.liquidate :=
    ⟨d.c, d.pid, d.sg, d.ix, d.metas, d.cpi, d.linked, d.returns, count, d.fits, d.opcode, d.policy, d.unlinked⟩
  have entry : Impl.PortfolioProgram.Program.entry ACC_MEM_LO r.start =
      Impl.PortfolioProgram.closeBroken.entry ACC_MEM_LO d.start :=
    PortfolioRan.close_start.trans
      (congrFun (congrFun Impl.PortfolioProgram.closeBroken.entry_eq.symm ACC_MEM_LO) d.start)
  obtain ⟨end_, finished⟩ := ok
  have fine : r.ok := ⟨end_, entry.trans finished⟩
  have committed : r.committed = d.committed := by
    unfold Attempt.committed
    rw [entry, finished]
  exact ⟨r, fine, rfl, rfl, rfl, rfl, committed,
    ⟨rfl, show byteArrayRead r.ix 1 = 0 by rw [PortfolioRan.close_data fine]; rfl⟩⟩

end Percolator.Core.Proofs.PortfolioCalls
