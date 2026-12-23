import Percolator.Core.Audit.Never
import Percolator.Core.Proofs.InitPortfolio
import Percolator.Core.Proofs.Claim
import Percolator.Core.Proofs.Resolve

/-!
# What one operation does to the records, for the page of what never happens

`Changed` says what can happen to one account. `Kept pid dex c c'` says it of every account: the operation worked for
`dex`. Each finished operation has one lemma here, over its own call. Sentences 2a, 2b, 2c and 4 then follow from
`Kept` alone, so a later operation only adds its lemma.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit.Never Percolator.Core.Audit.Resolve

inductive Changed (pid dex : Pubkey) (a a' : ChainAcct) : Prop where
  | same (eq : a' = a)
  /-- Without lamports: removed. -/
  | removed (empty : a.lamports = 0) (gone : a'.data.size = 0)
  | market (was : MarketAt a pid) (now : MarketAt a' pid) (mine : (Rec.Market.readBytes a.data).dex = dex)
      (rules : OnlyMarketCounters (Rec.Market.readBytes a.data) (Rec.Market.readBytes a'.data))
  | portfolio (was : PortfolioAt a pid) (now : PortfolioAt a' pid) (mine : (Rec.Portfolio.readBytes a.data).dex = dex)
      (stays : (Rec.Portfolio.readBytes a'.data).dex = dex)
  /-- An unused account of the program becomes a portfolio. -/
  | opened (owned : a.owner = pid) (size : a.data.size = PflOff.size.toNat) (unused : byteArrayReadU32 a.data 0 = 0)
      (now : PortfolioAt a' pid) (mine : (Rec.Portfolio.readBytes a'.data).dex = dex)

def Kept (pid dex : Pubkey) (c c' : Chain) : Prop := ∀ k, Changed pid dex (c.acctOrEmpty k) (c'.acctOrEmpty k)

/-! ### What follows for any such operation -/

variable {pid dex : Pubkey} {c c' : Chain} {k : Pubkey}

private theorem sizes : PflOff.size.toNat ≠ Rec.Market.size.toNat ∧ Dex.size.toNat ≠ Rec.Market.size.toNat ∧
    Dex.size.toNat ≠ PflOff.size.toNat ∧ Rec.Market.size.toNat ≠ 0 := by decide

/-- 2a: a market keeps its rules. -/
theorem Kept.rules (h : Kept pid dex c c') (was : MarketAt (c.acctOrEmpty k) pid) :
    OnlyMarketCounters (Rec.Market.readBytes (c.acctOrEmpty k).data)
      (Rec.Market.readBytes (c'.acctOrEmpty k).data) := by
  cases h k with
  | same eq =>
    rw [eq]
    rfl
  | removed empty _ => exact absurd empty was.1
  | market _ _ _ rules => exact rules
  | portfolio p _ _ _ => exact absurd (p.2.2.1.symm.trans was.2.2.1) sizes.1
  | opened _ size _ _ _ => exact absurd (size.symm.trans was.2.2.1) sizes.1

/-- 2c: no market appears. -/
theorem Kept.no_new_market (h : Kept pid dex c c') (is : MarketAt (c'.acctOrEmpty k) pid) :
    MarketAt (c.acctOrEmpty k) pid := by
  cases h k with
  | same eq => rwa [eq] at is
  | removed _ gone => exact absurd (is.2.2.1.symm.trans gone) sizes.2.2.2
  | market was _ _ _ => exact was
  | portfolio _ p _ _ => exact absurd (p.2.2.1.symm.trans is.2.2.1) sizes.1
  | opened _ _ _ p _ => exact absurd (p.2.2.1.symm.trans is.2.2.1) sizes.1

/-- 2b: a DEX is not touched. -/
theorem Kept.dex_same (h : Kept pid dex c c') (size : (c.acctOrEmpty k).data.size = Dex.size.toNat)
    (funded : (c.acctOrEmpty k).lamports ≠ 0) : c'.acctOrEmpty k = c.acctOrEmpty k := by
  cases h k with
  | same eq => exact eq
  | removed empty _ => exact absurd empty funded
  | market was _ _ _ => exact absurd (size.symm.trans was.2.2.1) sizes.2.1
  | portfolio was _ _ _ => exact absurd (size.symm.trans was.2.2.1) sizes.2.2.1
  | opened _ pfl _ _ _ => exact absurd (size.symm.trans pfl) sizes.2.2.1

/-- 4, token accounts: an account that the program does not own is not touched. -/
theorem Kept.foreign (h : Kept pid dex c c') (other : (c.acctOrEmpty k).owner ≠ pid)
    (funded : (c.acctOrEmpty k).lamports ≠ 0) : c'.acctOrEmpty k = c.acctOrEmpty k := by
  cases h k with
  | same eq => exact eq
  | removed empty _ => exact absurd empty funded
  | market was _ _ _ => exact absurd was.2.1 other
  | portfolio was _ _ _ => exact absurd was.2.1 other
  | opened owned _ _ _ _ => exact absurd owned other

/-- 4, records: a market of another DEX is not touched. -/
theorem Kept.other_market (h : Kept pid dex c c') (was : MarketAt (c.acctOrEmpty k) pid)
    (other : (Rec.Market.readBytes (c.acctOrEmpty k).data).dex ≠ dex) : c'.acctOrEmpty k = c.acctOrEmpty k := by
  cases h k with
  | same eq => exact eq
  | removed empty _ => exact absurd empty was.1
  | market _ _ mine _ => exact absurd mine other
  | portfolio p _ _ _ => exact absurd (p.2.2.1.symm.trans was.2.2.1) sizes.1
  | opened _ size _ _ _ => exact absurd (size.symm.trans was.2.2.1) sizes.1

/-- 4, records: a portfolio of another DEX is not touched. -/
theorem Kept.other_portfolio (h : Kept pid dex c c') (was : PortfolioAt (c.acctOrEmpty k) pid)
    (other : (Rec.Portfolio.readBytes (c.acctOrEmpty k).data).dex ≠ dex) : c'.acctOrEmpty k = c.acctOrEmpty k := by
  cases h k with
  | same eq => exact eq
  | removed empty _ => exact absurd empty was.1
  | market m _ _ _ => exact absurd (was.2.2.1.symm.trans m.2.2.1) sizes.1
  | portfolio _ _ mine _ => exact absurd mine other
  | opened _ _ unused _ _ =>
    have marker : Rec.Portfolio.marker ≠ 0 := by decide
    exact absurd (was.2.2.2.symm.trans unused) marker

/-! ### One lemma per operation -/

/-- Op 16. -/
theorem resolve_kept (d : ResolveCall) (ok : d.ok) : Kept d.pid d.mkt.before.dex d.c d.after := by
  intro k
  obtain ⟨_, _, _, was, _⟩ := resolve_onlyIf d ok
  obtain ⟨after, _, is, only⟩ := resolve_effect d ok
  by_cases mine : k = d.mkt.key
  · subst mine
    refine .market was is rfl ?_
    change OnlyMarketCounters d.mkt.before d.mkt.after
    rw [after]
    unfold settled handOn ResolveCall.resolved
    split
    · split <;> rfl
    · rfl
  · exact .same (d.after_of_onlyChanges ok only (by simpa using mine))

/-- Op 17. -/
theorem claim_kept (d : ClaimCall) (ok : d.ok) : Kept d.pid d.mkt.before.dex d.c d.after := by
  intro k
  obtain ⟨_, _, _, _, _, was, pflWas, same, _⟩ := claim_onlyIf d ok
  obtain ⟨pflAfter, after, _, _, _, _, is, pflIs, only⟩ := claim_effect d ok
  by_cases mkt : k = d.mkt.key
  · subst mkt
    refine .market was is rfl ?_
    change OnlyMarketCounters d.mkt.before d.mkt.after
    rw [after]
    unfold settled handOn ClaimCall.paid
    split
    · split <;> rfl
    · rfl
  by_cases pfl : k = d.pfl.key
  · subst pfl
    refine .portfolio pflWas pflIs same ?_
    change d.pfl.after.dex = d.mkt.before.dex
    rw [pflAfter]
    exact same
  exact .same (d.after_of_onlyChanges ok only (by simp [mkt, pfl]))

/-- Op 5. The portfolio account holds lamports. -/
theorem initPortfolio_kept (d : Audit.InitPortfolio.Call) (ok : d.ok) (funded : d.funded) :
    Kept d.pid d.dex.key d.c d.after := by
  intro k
  by_cases mine : k = d.pfl.key
  · subst mine
    have S := InitPortfolio.setup_ok d ok
    obtain ⟨fs, ev, ran⟩ := (InitPortfolio.ok_iff d S).mp ok
    obtain ⟨sat, _, size, _⟩ := (InitPortfolio.eval_iff d S fs ev).mp ran
    have owned : (d.c.acctOrEmpty d.pfl.key).owner = d.pid :=
      (sat _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).owner
    have size : (d.c.acctOrEmpty d.pfl.key).data.size = PflOff.size.toNat := by
      have bound := d.fits.2.1 d.pfl (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have same := congrArg UInt64.toNat size
      rwa [UInt64.toNat_ofNat_of_lt' (show (d.c.acctOrEmpty d.pfl.key).data.size < 2 ^ 64 by omega)] at same
    have now := (InitPortfolio.exactlyAnEmptyPortfolio d ok).1
    have record := (InitPortfolio.exactlyAnEmptyPortfolio d ok).2.1
    have lamports := (InitPortfolio.nothingElseChanges d ok).2
    refine .opened owned size (InitPortfolio.neverOverwrites d ok) ⟨?_, now.1, now.2.1, now.2.2.1⟩ ?_
    · rw [lamports]
      exact funded
    · exact congrArg PortfolioHeader.dex record
  · rcases (InitPortfolio.nothingElseChanges d ok).1 k mine with same | ⟨gone, empty⟩
    · refine .same ?_
      unfold Chain.acctOrEmpty
      rw [same]
    · refine .removed empty ?_
      unfold Chain.acctOrEmpty
      rw [gone]
      rfl

end Percolator.Core.Proofs.Never
