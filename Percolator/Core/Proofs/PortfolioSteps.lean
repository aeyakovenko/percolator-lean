import Percolator.Core.Proofs.NeverStep
import Percolator.Core.Proofs.Program
import Percolator.Core.Proofs.WithdrawSane
import Percolator.Core.Proofs.ClearPositionWorks

/-!
# Ops 10, 12 (mode 0) and 13: their step of a history

These need what is always true (`Sane`), so it is a premise here, and each theorem gives it back for the chain
afterwards. It is said for every address, so that an induction over a history can carry it.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Never
open Percolator.Core.Impl
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler

/-! ### `Sane` of a chain after a call -/

/-- A market or portfolio belongs to one DEX. -/
theorem one_dex {c : Chain} {pid a b k : Pubkey} (first : MarketOf c pid a k ∨ PortfolioOf c pid a k)
    (second : MarketOf c pid b k ∨ PortfolioOf c pid b k) : a = b := by
  have sizes : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
  rcases first with m | p
  all_goals rcases second with m' | p'
  · exact m.2.2.2.symm.trans m'.2.2.2
  · exact absurd (m.2.1.symm.trans p'.2.1) sizes
  · exact absurd (m'.2.1.symm.trans p.2.1) sizes
  · exact p.2.2.2.symm.trans p'.2.2.2

/-- A call that changes only records of one DEX, which stay records of it, keeps every other DEX sane. -/
private theorem sane_elsewhere {c c' : Chain} {pid dex other : Pubkey} {keys : List Pubkey}
    (sane : Sane c pid other) (ne : other ≠ dex)
    (changed : ∀ k ∈ keys, (MarketOf c pid dex k ∨ PortfolioOf c pid dex k) ∧
      (MarketOf c' pid dex k ∨ PortfolioOf c' pid dex k))
    (only : ∀ k ∉ keys, c'.acctOrEmpty k = c.acctOrEmpty k) : Sane c' pid other := by
  refine Withdraw.sane_records sane fun k is => only k fun member => ne ?_
  obtain ⟨before, after⟩ := changed k member
  rcases is with h | h | h | h
  · exact one_dex (.inl h) before
  · exact one_dex (.inr h) before
  · exact one_dex (.inl h) after
  · exact one_dex (.inr h) after

/-- Accounts that keep their SOL are not removed when the transaction ends. -/
private theorem committed_after {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n)
    (ok : d.ok) {keys : List Pubkey} (only : d.OnlyChanges keys)
    (rich : ∀ k ∈ keys, (d.after.acctOrEmpty k).lamports ≠ 0) (k : Pubkey) :
    d.committed.acctOrEmpty k = d.after.acctOrEmpty k := by
  have now := d.after_eq ok
  cases get : d.committed.accts k with
  | none =>
    have none_ : d.after.accts k = none := by
      rw [now]
      simp [removeEmptied, get]
    simp [Chain.acctOrEmpty, get, none_]
  | some a =>
    have stays : d.after.accts k = some a := by
      rw [now]
      simp only [removeEmptied, get]
      refine ite_eq_right fun gone => ?_
      by_cases member : k ∈ keys
      · refine rich k member ?_
        have removed : d.after.accts k = none := by
          rw [now]
          simp only [removeEmptied, get, ite_eq_left gone]
        simp [Chain.acctOrEmpty, removed]
      · refine gone.2 ?_
        rw [only k member]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp [Chain.acctOrEmpty, get, stays]

/-! ### Ops 10 and 12 (mode 0) -/

open Percolator.Core.Audit.PortfolioText Percolator.Core.Proofs.PortfolioSane in
/-- The accounts that a portfolio call may change are records of its DEX, before and after. -/
theorem portfolio_records {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (h : r.Happened) :
    ∀ k ∈ r.portfolio.key :: r.markets.map (·.key),
      (MarketOf r.c r.pid r.dex.key k ∨ PortfolioOf r.c r.pid r.dex.key k) ∧
      (MarketOf r.after r.pid r.dex.key k ∨ PortfolioOf r.after r.pid r.dex.key k) := by
  have isP := PortfolioThen.is_portfolio which h
  have market : ∀ k ∈ r.markets.map (·.key), MarketOf r.c r.pid r.dex.key k := by
    intro k member
    obtain ⟨-, -, perm, -⟩ := PortfolioRan.wholePortfolio r which h
    obtain ⟨l, m, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp member)
    exact ((h.2.2.1 _ isP).2.2.2 l m).1
  intro k member
  rcases List.mem_cons.mp member with rfl | listed
  · exact ⟨.inr isP, .inr ((portfolio_iff which h _).mpr isP)⟩
  · exact ⟨.inl (market k listed), .inl ((market_iff which h k).mpr (market k listed))⟩

open Percolator.Core.Audit.PortfolioText Percolator.Core.Proofs.PortfolioSane in
/-- A successful portfolio call in a sane DEX: a step, and every DEX is sane afterwards. -/
theorem portfolio_step {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (numbered : Numbered r.c r.pid) (sane : ∀ dex, Sane r.c r.pid dex) :
    Step r.pid r.c r.committed ∧ ∀ dex, Sane r.committed r.pid dex := by
  have h : r.Happened := ⟨ok, sane _⟩
  have isP := PortfolioThen.is_portfolio which h
  obtain ⟨only, mine, markets⟩ := PortfolioRan.onlyTheseAccounts r which ok
  have records := portfolio_records r which h
  have funded : ∀ k ∈ r.portfolio.key :: r.markets.map (·.key), (r.c.acctOrEmpty k).lamports ≠ 0 :=
    fun k member => h.2.2.2.2 k (records k member).1
  have rich : ∀ k ∈ r.portfolio.key :: r.markets.map (·.key), (r.after.acctOrEmpty k).lamports ≠ 0 := by
    intro k member
    rcases List.mem_cons.mp member with rfl | listed
    · change r.portfolio.new.lamports ≠ 0
      rw [mine.2.1]
      exact funded _ member
    · obtain ⟨a, is, rfl⟩ := List.mem_map.mp listed
      have shown : a.new = r.after.acctOrEmpty a.key := by
        obtain ⟨m, -, rfl⟩ := List.mem_map.mp (show a ∈ (r.metas.drop _).map _ from is)
        rfl
      have old : a.old = r.c.acctOrEmpty a.key := by
        obtain ⟨m, -, rfl⟩ := List.mem_map.mp (show a ∈ (r.metas.drop _).map _ from is)
        rfl
      rw [← shown, (markets a is).2.1]
      change a.old.lamports ≠ 0
      rw [old]
      exact funded _ member
  have same := committed_after r ok only rich
  refine ⟨step_of_call r ok (portfolio_kept r which h funded)
    (noRemains_of r ok only fun k member => .inl (rich k member)) (numbered.portfolios _ _ isP), fun dex => ?_⟩
  by_cases here : dex = r.dex.key
  · subst here
    exact Withdraw.sane_records (sane_after which h) fun k _ => same k
  refine sane_elsewhere (sane dex) here (fun k member => ⟨(records k member).1, ?_⟩) only
  unfold MarketOf PortfolioOf marketAt portfolioAt
  rw [same k]
  exact (records k member).2

/-- The call that the promises speak of, from a successful attempt of one handler alone. -/
private theorem lift {op : UInt8} {run : Ptr → SolanaM Unit} (d : Attempt run op 0) (ok : d.ok)
    (count : PortfolioText.Accounts.count ≤ d.metas.length)
    (table : ∀ r : PortfolioText.Call op, PortfolioProgram.Program.entry ACC_MEM_LO r.start =
      run ACC_MEM_LO r.start) :
    ∃ r : PortfolioText.Call op,
      r.ok ∧ r.c = d.c ∧ r.pid = d.pid ∧ r.after = d.after ∧ r.committed = d.committed := by
  let r : PortfolioText.Call op :=
    ⟨d.c, d.pid, d.sg, d.ix, d.metas, d.cpi, d.linked, d.returns, count, d.fits, d.opcode, d.policy, d.unlinked⟩
  have entry : PortfolioProgram.Program.entry ACC_MEM_LO r.start = run ACC_MEM_LO d.start := table r
  obtain ⟨end_, done⟩ := ok
  have fine : r.ok := ⟨end_, entry.trans done⟩
  have committed : r.committed = d.committed := by
    unfold Attempt.committed
    rw [entry, done]
  refine ⟨r, fine, rfl, rfl, ?_, committed⟩
  rw [r.after_eq fine, d.after_eq ⟨end_, done⟩, committed]

/-- A successful Op 10 is a call that the promises speak of. -/
theorem refresh_call (d : Attempt PortfolioProgram.refresh.entry IxOp.refreshLeg 0) (ok : d.ok) :
    ∃ r : PortfolioText.Call IxOp.refreshLeg,
      r.ok ∧ r.c = d.c ∧ r.pid = d.pid ∧ r.after = d.after ∧ r.committed = d.committed := by
  have ran := Eq.subst (motive := fun e => RanCalling e d.c d.metas d.sg d.ix d.pid d.committed d.calls)
    PortfolioProgram.refresh.entry_eq (d.ran ok)
  obtain ⟨st, post, same, stack, now, -, -, -, -, -, -, -, -, run, done, -⟩ := ran
  obtain ⟨count, -⟩ := PortfolioWalk.refresh.ran PortfolioProgram.refresh.wellFormed d.fits
    ⟨st, post, same, stack, now, run, done⟩
  exact lift d ok count fun _ => PortfolioRan.refresh_start.trans (by rw [PortfolioProgram.refresh.entry_eq])

/-- A successful Op 12 by the handler of mode 0 is a call that the promises speak of. -/
theorem closeBroken_call (d : Attempt PortfolioProgram.closeBroken.entry IxOp.liquidate 0) (ok : d.ok) :
    ∃ r : PortfolioText.Call IxOp.liquidate,
      r.isClose ∧ r.ok ∧ r.c = d.c ∧ r.pid = d.pid ∧ r.after = d.after ∧ r.committed = d.committed := by
  have ran := Eq.subst (motive := fun e => RanCalling e d.c d.metas d.sg d.ix d.pid d.committed d.calls)
    PortfolioProgram.closeBroken.entry_eq (d.ran ok)
  obtain ⟨st, post, same, stack, now, -, -, -, -, -, -, -, -, run, done, -⟩ := ran
  obtain ⟨count, -⟩ := PortfolioWalk.closeBroken.ran PortfolioProgram.closeBroken.wellFormed d.fits
    ⟨st, post, same, stack, now, run, done⟩
  obtain ⟨r, fine, c, pid, after, committed⟩ := lift d ok count fun _ =>
    PortfolioRan.close_start.trans (by rw [PortfolioProgram.closeBroken.entry_eq])
  have mode : byteArrayRead r.ix 1 = 0 := by rw [PortfolioRan.close_data fine]; rfl
  exact ⟨r, ⟨rfl, mode⟩, fine, c, pid, after, committed⟩

/-- Op 10, over a history. -/
theorem refresh_step (d : Attempt PortfolioProgram.refresh.entry IxOp.refreshLeg 0) (ok : d.ok)
    (numbered : Numbered d.c d.pid) (sane : ∀ dex, Sane d.c d.pid dex) :
    Step d.pid d.c d.committed ∧ ∀ dex, Sane d.committed d.pid dex := by
  obtain ⟨r, fine, c, pid, -, committed⟩ := refresh_call d ok
  rw [← c, ← pid, ← committed]
  rw [← c, ← pid] at numbered sane
  exact portfolio_step r (.inl rfl) fine numbered sane

/-- Op 12, mode 0, over a history. -/
theorem closeBroken_step (d : Attempt PortfolioProgram.closeBroken.entry IxOp.liquidate 0) (ok : d.ok)
    (numbered : Numbered d.c d.pid) (sane : ∀ dex, Sane d.c d.pid dex) :
    Step d.pid d.c d.committed ∧ ∀ dex, Sane d.committed d.pid dex := by
  obtain ⟨r, isClose, fine, c, pid, -, committed⟩ := closeBroken_call d ok
  rw [← c, ← pid, ← committed]
  rw [← c, ← pid] at numbered sane
  exact portfolio_step r (.inr isClose) fine numbered sane

/-! ### Op 13 -/

/-- Two chains that the same writes made from the same chain. -/
private theorem wrote_same {c c1 c2 : Chain} {pid : Pubkey} {writes : List (Pubkey × Contract.Words)}
    (first : WroteBut c c1 pid writes []) (second : WroteBut c c2 pid writes [])
    (there : ∀ p ∈ writes, ∃ a, c.accts p.1 = some a) (k : Pubkey) : c1.acctOrEmpty k = c2.acctOrEmpty k := by
  by_cases listed : k ∈ writes.map Prod.fst
  · obtain ⟨p, member, rfl⟩ := List.mem_map.mp listed
    obtain ⟨a, get⟩ := there p member
    unfold Chain.acctOrEmpty
    rw [first.written p member List.not_mem_nil a get, second.written p member List.not_mem_nil a get]
  · exact (first.others k listed List.not_mem_nil).trans (second.others k listed List.not_mem_nil).symm

/-- Two successful runs of the handler, whatever called programs would do, leave the same accounts. -/
private theorem same_run {c c1 c2 : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {calls1 calls2} (bounds : AgaveTxBounds c ms sg ix)
    (first : RanCalling ClearPosition.clearEntry c ms sg ix pid c1 calls1)
    (second : RanCalling ClearPosition.clearEntry c ms sg ix pid c2 calls2) (k : Pubkey) :
    c1.acctOrEmpty k = c2.acctOrEmpty k := by
  rw [ClearPosition.entry_eq] at first second
  obtain ⟨_, first⟩ := RanCalling.exactly bounds first (show 2 < 2 ^ 64 by decide)
  obtain ⟨_, second⟩ := RanCalling.exactly bounds second (show 2 < 2 ^ 64 by decide)
  obtain ⟨_, v, new, saw, sat, read, computed, -, -, wrote⟩ :=
    Handler.ran_quiet ClearPosition.clear (Proofs.ClearPosition.safe _) (Proofs.ClearPosition.bounded _)
      (fun _ _ _ _ => rfl) bounds first (show 2 < 2 ^ 64 by decide)
  obtain ⟨_, v', new', -, -, read', computed', -, -, wrote'⟩ :=
    Handler.ran_quiet ClearPosition.clear (Proofs.ClearPosition.safe _) (Proofs.ClearPosition.bounded _)
      (fun _ _ _ _ => rfl) bounds second (show 2 < 2 ^ 64 by decide)
  obtain rfl : v = v' := Except.ok.inj (read.symm.trans read')
  obtain rfl : new = new' := Except.ok.inj (computed.symm.trans computed')
  obtain ⟨a, geta, -⟩ := saw.account (sat (ClearPosition.Clear.mkt, Rec.Market.account { writable := true })
    (List.Mem.head _)) rfl
  obtain ⟨b, getb, -⟩ := saw.account (sat (ClearPosition.Clear.pfl,
    Rec.Portfolio.accountOf Rec.Portfolio.accountSize { writable := true }) (List.Mem.tail _ (List.Mem.head _))) rfl
  refine wrote_same wrote wrote' (fun p listed => ?_) k
  rcases List.mem_cons.mp listed with rfl | listed
  · exact ⟨a, geta⟩
  obtain rfl := List.mem_singleton.mp listed
  exact ⟨b, getb⟩

/-- Both accounts of a successful run are writable. -/
private theorem run_writable {c c' : Chain} {pid : Pubkey} {mkt pfl : TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {calls} (bounds : AgaveTxBounds c [mkt, pfl] sg ix)
    (ran : RanCalling ClearPosition.clearEntry c [mkt, pfl] sg ix pid c' calls) :
    ∀ k ∈ [mkt.key, pfl.key], metaIsWritable [mkt, pfl] k = true := by
  rw [ClearPosition.entry_eq] at ran
  obtain ⟨_, ran⟩ := RanCalling.exactly bounds ran (show 2 < 2 ^ 64 by decide)
  obtain ⟨_, v, new, saw, sat, -⟩ :=
    Handler.ran_quiet ClearPosition.clear (Proofs.ClearPosition.safe _) (Proofs.ClearPosition.bounded _)
      (fun _ _ _ _ => rfl) bounds ran (show 2 < 2 ^ 64 by decide)
  have keys := saw.keys
  simp only [List.take, List.map, List.ofFn_succ, List.ofFn_zero, List.cons.injEq] at keys
  intro k mine
  rcases List.mem_cons.mp mine with rfl | mine
  · refine (congrArg (metaIsWritable [mkt, pfl]) keys.1).trans ((saw.writable ClearPosition.Clear.mkt).symm.trans ?_)
    exact (sat (ClearPosition.Clear.mkt, Rec.Market.account { writable := true }) (List.Mem.head _)).writable rfl
  obtain rfl := List.mem_singleton.mp mine
  refine (congrArg (metaIsWritable [mkt, pfl]) keys.2.1).trans ((saw.writable ClearPosition.Clear.pfl).symm.trans ?_)
  exact (sat (ClearPosition.Clear.pfl, Rec.Portfolio.accountOf Rec.Portfolio.accountSize { writable := true })
    (List.Mem.tail _ (List.Mem.head _))).writable rfl

/-- The call that the promises speak of has the handler's writes, so it leaves the same accounts. -/
theorem clear_same {c' : Chain} {calls} (r : Audit.ClearPosition.Clear)
    (ran : RanCalling ClearPosition.clearEntry r.c [r.mkt, r.pfl] r.sg r.ix r.pid c' calls) (k : Pubkey) :
    c'.acctOrEmpty k = r.after.acctOrEmpty k := by
  obtain ⟨c1, calls1, ran1, writable, others, -⟩ := Proofs.ClearPosition.ran_of_ok r.ok
  refine (same_run r.bounds ran ran1 k).trans ?_
  obtain ⟨⟨l, only, -⟩, -, -, -, lamports, rest, -⟩ := Proofs.ClearPosition.closesOnePosition r
  by_cases mine : ¬ k ∈ [r.mkt.key, r.pfl.key]
  · have kept : r.after.acctOrEmpty k = r.c.acctOrEmpty k := by
      unfold Chain.acctOrEmpty
      rw [rest k mine]
    have run : RanCalling ClearPosition.clearEntry r.c [r.mkt, r.pfl] r.sg r.ix r.pid c1 calls1 := ran1
    rw [ClearPosition.entry_eq] at run
    obtain ⟨_, run⟩ := RanCalling.exactly r.bounds run (show 2 < 2 ^ 64 by decide)
    obtain ⟨_, v, new, saw, -, -, -, -, -, wrote⟩ :=
      Handler.ran_quiet ClearPosition.clear (Proofs.ClearPosition.safe _) (Proofs.ClearPosition.bounded _)
        (fun _ _ _ _ => rfl) r.bounds run (show 2 < 2 ^ 64 by decide)
    have keys := saw.keys
    simp only [List.take, List.map, List.ofFn_succ, List.ofFn_zero, List.cons.injEq] at keys
    rw [kept]
    refine wrote.others k (fun member => mine ?_) List.not_mem_nil
    rcases List.mem_cons.mp member with rfl | member
    · exact List.mem_cons.mpr (.inl keys.1.symm)
    exact List.mem_cons_of_mem _ (List.mem_singleton.mpr
      ((List.mem_singleton.mp member).trans keys.2.1.symm))
  have mine := Decidable.of_not_not mine
  have funded : (r.c.acctOrEmpty k).lamports ≠ 0 := by
    refine r.sane.2.2.2 k ?_
    rcases List.mem_cons.mp mine with rfl | mine
    · exact .inl only.2.1
    obtain rfl := List.mem_singleton.mp mine
    exact .inr r.ours
  have now : (r.after.acctOrEmpty k).lamports ≠ 0 := by rwa [lamports k mine]
  have reaped := writable k (run_writable r.bounds ran1 k mine)
  cases get : c1.accts k with
  | none =>
    have gone : r.after.accts k = none := by
      change (Audit.ClearPosition.runClear r.c r.pid [r.mkt, r.pfl] r.sg r.ix).accts k = none
      rw [reaped]
      simp [reapZeroLamportAccounts, get]
    exact absurd (by simp [Chain.acctOrEmpty, gone]) now
  | some a =>
    by_cases empty : a.lamports = 0
    · have gone : r.after.accts k = none := by
        change (Audit.ClearPosition.runClear r.c r.pid [r.mkt, r.pfl] r.sg r.ix).accts k = none
        rw [reaped]
        simp [reapZeroLamportAccounts, get, empty]
      exact absurd (by simp [Chain.acctOrEmpty, gone]) now
    · have stays : r.after.accts k = some a := by
        change (Audit.ClearPosition.runClear r.c r.pid [r.mkt, r.pfl] r.sg r.ix).accts k = some a
        rw [reaped]
        simp [reapZeroLamportAccounts, get, empty]
      simp [Chain.acctOrEmpty, get, stays]

/-- Op 13, over a history. -/
theorem clear_step (d : Attempt ClearPosition.clearEntry IxOp.clearDeadLeg 0) (ok : d.ok)
    (numbered : Numbered d.c d.pid) (sane : ∀ dex, Sane d.c d.pid dex) :
    Step d.pid d.c d.committed ∧ ∀ dex, Sane d.committed d.pid dex := by
  have ran := d.ran ok
  have allowed := Proofs.ClearPosition.ok_of_ran d.fits ran
  obtain ⟨mkt, pfl, shape, -, ⟨dex, isPfl⟩, -⟩ :=
    (Proofs.ClearPosition.refusedChangesNothing d.c d.pid d.metas d.sg d.ix d.fits).2 allowed
  rw [shape] at ran allowed
  have bounds : AgaveTxBounds d.c [mkt, pfl] d.sg d.ix := shape ▸ d.fits
  let r : Audit.ClearPosition.Clear :=
    ⟨d.c, d.pid, dex, d.sg, d.ix, mkt, pfl, bounds, d.opcode.2, allowed, sane dex, isPfl⟩
  have same : ∀ k, d.committed.acctOrEmpty k = r.after.acctOrEmpty k := clear_same r ran
  obtain ⟨⟨l, only, -⟩, -, market, portfolio, lamports, rest, -⟩ := Proofs.ClearPosition.closesOnePosition r
  have out : ∀ k ∉ [mkt.key, pfl.key], d.committed.acctOrEmpty k = d.c.acctOrEmpty k := fun k not => by
    rw [same]
    unfold Chain.acctOrEmpty
    rw [rest k not]
  have records : ∀ k ∈ [mkt.key, pfl.key], (MarketOf d.c d.pid dex k ∨ PortfolioOf d.c d.pid dex k) ∧
      (MarketOf r.after d.pid dex k ∨ PortfolioOf r.after d.pid dex k) := by
    intro k mine
    rcases List.mem_cons.mp mine with rfl | mine
    · exact ⟨.inl only.2.1, .inl market⟩
    obtain rfl := List.mem_singleton.mp mine
    exact ⟨.inr isPfl, .inr portfolio⟩
  have rich : ∀ k, (d.committed.acctOrEmpty k).lamports = 0 → SameAcct (d.committed.acctOrEmpty k)
      (d.c.acctOrEmpty k) := by
    intro k empty
    by_cases mine : k ∈ [mkt.key, pfl.key]
    · refine absurd ?_ ((sane dex).2.2.2 k ((records k mine).1.imp id id))
      rw [← lamports k mine, ← same]
      exact empty
    rw [out k mine]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have clean : NoRemains d.c d.committed := fun k empty => .inl (rich k empty)
  have left : ∀ k, (removeEmptied d.c d.committed).acctOrEmpty k = d.committed.acctOrEmpty k := by
    intro k
    cases get : d.committed.accts k with
    | none => simp [removeEmptied, Chain.acctOrEmpty, get]
    | some a =>
      simp only [removeEmptied, Chain.acctOrEmpty, get]
      rw [ite_eq_right fun gone => gone.2 (by
        have is := rich k (by simp [Chain.acctOrEmpty, get, gone.1])
        simpa [Chain.acctOrEmpty, get] using is)]
  have kept : Kept d.pid dex d.sg d.c (removeEmptied d.c d.committed) := by
    intro k
    rw [left, same]
    exact clear_kept r k
  refine ⟨step_of_kept kept clean (numbered.portfolios _ _ isPfl), fun other => ?_⟩
  by_cases here : other = dex
  · subst here
    have after : Sane r.after d.pid other := by
      obtain ⟨-, -, -, -, -, -, all⟩ := Proofs.ClearPosition.closesOnePosition r
      exact all
    exact Withdraw.sane_records after fun k _ => same k
  refine sane_elsewhere (sane other) here (fun k mine => ⟨(records k mine).1, ?_⟩) out
  unfold MarketOf PortfolioOf marketAt portfolioAt
  rw [same]
  exact (records k mine).2

/-! ### The three, as the induction over histories takes them -/

theorem saneOpStep_refresh : SaneOpStep IxOp.refreshLeg :=
  saneOpStep_of_handler (routes (by simp [rows] : (IxOp.refreshLeg, PortfolioProgram.refresh.entry) ∈ rows))
    fun _ d ok _ _ numbered sane => refresh_step d ok numbered sane

theorem saneOpStep_liquidate : SaneOpStep IxOp.liquidate :=
  saneOpStep_of_handler (routes (by simp [rows] : (IxOp.liquidate, PortfolioProgram.closeBroken.entry) ∈ rows))
    fun _ d ok _ _ numbered sane => closeBroken_step d ok numbered sane

theorem saneOpStep_clearDeadLeg : SaneOpStep IxOp.clearDeadLeg :=
  saneOpStep_of_handler (routes (by simp [rows] : (IxOp.clearDeadLeg, ClearPosition.clearEntry) ∈ rows))
    fun _ d ok _ _ numbered sane => clear_step d ok numbered sane

end Percolator.Core.Proofs.Never
