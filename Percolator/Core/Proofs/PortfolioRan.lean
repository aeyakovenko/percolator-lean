import Percolator.Core.Audit.Portfolio
import Percolator.Core.Proofs.PortfolioAttempt
import Percolator.Core.Proofs.Program

/-! # Refresh and mode 0: which calls succeed, and with which accounts -/
namespace Percolator.Core.Proofs.PortfolioRan
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.PortfolioText
open Percolator.Core.Proofs.PortfolioAttempt

/-! ### The sentences -/
open Percolator.Core.Impl.PortfolioProgram

theorem refresh_routed : Attempt.Routes Program.entry IxOp.refreshLeg refresh.entry :=
  .of_rows (rows := Impl.PortfolioProgram.rows) (bad := Err.invalidInstructionData) (by rfl) (List.mem_cons_self ..)

theorem close_routed : Attempt.Routes Program.entry IxOp.liquidate closeBroken.entry :=
  .of_rows (rows := Impl.PortfolioProgram.rows) (bad := Err.invalidInstructionData) (by rfl)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-! Core's table has the same two entries. So what is shown of the small table holds of Core. -/

private theorem of_both {op : UInt8} {run : Ptr → SolanaM Unit} (core : Attempt.Routes Percolator.Core.program op run)
    (small : Attempt.Routes Program.entry op run) : Attempt.Routes Percolator.Core.program op Program.entry :=
  fun _ _ _ _ _ _ bounds same long byte =>
    (core _ _ _ _ _ _ bounds same long byte).trans (small _ _ _ _ _ _ bounds same long byte).symm

theorem refresh_row : Attempt.Routes Percolator.Core.program IxOp.refreshLeg Program.entry :=
  of_both (Percolator.Core.routes (by simp [Percolator.Core.rows])) refresh_routed

theorem close_row : Attempt.Routes Percolator.Core.program IxOp.liquidate Program.entry :=
  of_both (Percolator.Core.routes (by simp [Percolator.Core.rows])) close_routed

theorem refresh_ran {n : Nat} {d : Attempt Program.entry IxOp.refreshLeg n} (h : d.ok) :
    RanCalling (Percolator.Core.Impl.PortfolioWalk.refresh.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed
      d.calls :=
  refresh.entry_eq ▸ d.ran_routed refresh_routed h

theorem close_ran {n : Nat} {d : Attempt Program.entry IxOp.liquidate n} (h : d.ok) :
    RanCalling (Percolator.Core.Impl.PortfolioWalk.closeBroken.entry getClockSlot) d.c d.metas d.sg d.ix d.pid
      d.committed d.calls :=
  closeBroken.entry_eq ▸ d.ran_routed close_routed h

/-- A call that succeeded has the dex and the portfolio. -/
theorem refresh_count {n : Nat} {d : Attempt Program.entry IxOp.refreshLeg n} (h : d.ok) :
    Accounts.count ≤ d.metas.length := by
  obtain ⟨st, post, same, stack, now, -, -, -, -, -, -, -, -, run, done, -⟩ := refresh_ran h
  exact (Impl.PortfolioWalk.refresh.ran refresh.wellFormed d.fits ⟨st, post, same, stack, now, run, done⟩).1

theorem close_count {n : Nat} {d : Attempt Program.entry IxOp.liquidate n} (h : d.ok) :
    Accounts.count ≤ d.metas.length := by
  obtain ⟨st, post, same, stack, now, -, -, -, -, -, -, -, -, run, done, -⟩ := close_ran h
  exact (Impl.PortfolioWalk.closeBroken.ran closeBroken.wellFormed d.fits ⟨st, post, same, stack, now, run, done⟩).1

theorem refresh_start {d : Call IxOp.refreshLeg} : Program.entry ACC_MEM_LO d.start =
    Percolator.Core.Impl.PortfolioWalk.refresh.entry getClockSlot ACC_MEM_LO d.start :=
  (d.at_start refresh_routed).trans (by rw [refresh.entry_eq])

theorem close_start {d : Call IxOp.liquidate} : Program.entry ACC_MEM_LO d.start =
    Percolator.Core.Impl.PortfolioWalk.closeBroken.entry getClockSlot ACC_MEM_LO d.start :=
  (d.at_start close_routed).trans (by rw [closeBroken.entry_eq])

theorem ix_small {op : UInt8} (r : Call op) : r.ix.size < 2 ^ 64 := by
  have := r.fits.2.2
  omega

theorem bytes_eq {a b : ByteArray} (size : a.size = b.size)
    (each : ∀ i < b.size, byteArrayRead a i = byteArrayRead b i) :
    a = b := by
  refine ByteArray.ext (Array.ext size fun i h h' => ?_)
  have := each i h'
  unfold byteArrayRead at this
  rw [dite_eq_left (show i < a.size from h), dite_eq_left (show i < b.size from h')] at this
  exact this

/-- A successful call of byte 12 to this handler is `[12, 0]`. -/
theorem close_data {r : Call IxOp.liquidate} (ok : r.ok) : r.ix = ⟨#[IxOp.liquidate, 0]⟩ := by
  obtain ⟨-, data⟩ := facts closeBroken.wellFormed r (close_ran ok)
  simp only [query_bind] at data
  obtain ⟨_, isLen, _, len, byte, isByte, mode⟩ := data
  cases isLen
  cases isByte
  have size : r.ix.size = 2 := by
    refine size_eq (n := 2) (ix_small r) ?_
    simp only [Query.check] at len
    split at len
    · next two => exact beq_iff_eq.mp two
    · cases len
  refine bytes_eq size fun i h => ?_
  simp only [Query.check] at mode
  split at mode
  case isFalse => cases mode
  next zero =>
  rcases i with _ | _ | i
  · exact r.opcode.2
  · exact beq_iff_eq.mp zero
  · exact absurd h (by change ¬ i + 1 + 1 < 2; omega)

theorem is_close {r : Call IxOp.liquidate} (ok : r.ok) : r.isClose :=
  ⟨rfl, by rw [close_data ok]; rfl⟩

theorem onlyTheseCalls : OnlyTheseCalls := by
  intro op r ok
  refine ⟨fun h => ?_, fun h => .inl ?_⟩
  · cases h
    obtain ⟨-, data⟩ := facts refresh.wellFormed r (refresh_ran ok)
    have size : UInt64.ofNat r.ix.size = 1 := by
      by_cases one : UInt64.ofNat r.ix.size = 1
      · exact one
      · simp [Query.check, Query.ixLen, query_bind] at data
        exact data
    refine bytes_eq (size_eq (ix_small r) size) fun i h => ?_
    have zero : i = 0 := Nat.lt_one_iff.mp h
    exact zero ▸ r.opcode.2
  · rw [r.opcode.2] at h
    cases h
    exact close_data ok

theorem wholePortfolio : WholePortfolio := by
  intro op r which happened
  obtain ⟨ok, sane⟩ := happened
  rcases which with h | ⟨h, -⟩
  · cases h
    obtain ⟨f, -⟩ := facts refresh.wellFormed r (refresh_ran ok)
    exact ⟨f.dex, f.pfl, markets_perm refresh.wellFormed r (refresh_ran ok) sane, f.rising,
      fun a m => ⟨(f.market a m).1.1, (f.market a m).1.2.2.2⟩⟩
  · cases h
    obtain ⟨f, -⟩ := facts closeBroken.wellFormed r (close_ran ok)
    exact ⟨f.dex, f.pfl, markets_perm closeBroken.wellFormed r (close_ran ok) sane, f.rising,
      fun a m => ⟨(f.market a m).1.1, (f.market a m).1.2.2.2⟩⟩

theorem onlyTheseAccounts : OnlyTheseAccounts := by
  intro op r which ok
  rcases which with h | ⟨h, -⟩
  · cases h
    exact only_these refresh.wellFormed r (refresh_ran ok) ok
  · cases h
    exact only_these closeBroken.wellFormed r (close_ran ok) ok

theorem onlyTheStateDecides : OnlyTheStateDecides := by
  intro op r s which hr hs _ pfl _ chain
  rcases which with h | ⟨h, -⟩
  · cases h
    exact state_decides refresh.wellFormed r s (refresh_ran hr.1) (refresh_ran hs.1) hr.2 hs.2 chain pfl hr.1 hs.1
  · cases h
    exact state_decides closeBroken.wellFormed r s (close_ran hr.1) (close_ran hs.1) hr.2 hs.2 chain pfl hr.1 hs.1

end Percolator.Core.Proofs.PortfolioRan
