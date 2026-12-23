import Percolator.Core.Proofs.PaysStep
import Percolator.Core.Proofs.MarketRows
import Percolator.Core.Proofs.PortfolioRan
import Percolator.Core.Proofs.ClearPosition
import Percolator.Core.Proofs.HistoryOps

/-! # Every row of the table pays only its own (`PaysOpStep`) -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Pays

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- The row of the table for `IxOp.op`. -/
local macro "row " op:ident e:term : term =>
  `(Percolator.Core.routes (by simp [Percolator.Core.rows] : ($op, $e) ∈ Percolator.Core.rows))

/-- What a market holds. -/
def pots (m : Rec.Market) : Nat :=
  m.realizedPool.toNat + m.insurance.toNat + m.rewardAccrued.toNat + m.buffer.toNat

theorem owed_market {c : Chain} {pid dex k : Pubkey} (is : MarketOf c pid dex k) :
    owedBy c pid dex k = pots (marketAt c k) := by
  unfold owedBy pots
  simp only [ite_eq_left is]

/-- The data and the owner decide what an account records. -/
theorem owed_same {c c' : Chain} {pid dex k : Pubkey} (data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data)
    (owner : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner) : owedBy c' pid dex k = owedBy c pid dex k := by
  have market : marketAt c' k = marketAt c k := by
    unfold marketAt
    rw [data]
  have portfolio : portfolioAt c' k = portfolioAt c k := by
    unfold portfolioAt
    rw [data]
  have isM : MarketOf c' pid dex k = MarketOf c pid dex k := by
    unfold MarketOf
    rw [market, data, owner]
  have isP : PortfolioOf c' pid dex k = PortfolioOf c pid dex k := by
    unfold PortfolioOf
    rw [portfolio, data, owner]
  unfold owedBy
  simp only [market, portfolio, isM, isP]

/-- A market that keeps its kind and its DEX, and holds no less. -/
theorem owed_le {c c' : Chain} {pid dex k : Pubkey} (was : MarketOf c pid dex k)
    (owner : (c'.acctOrEmpty k).owner = pid) (size : (c'.acctOrEmpty k).data.size = Rec.Market.size.toNat)
    (marker : byteArrayReadU32 (c'.acctOrEmpty k).data 0 = Rec.Market.marker)
    (dex' : (marketAt c' k).dex = (marketAt c k).dex) (more : pots (marketAt c k) ≤ pots (marketAt c' k)) :
    owedBy c pid dex k ≤ owedBy c' pid dex k := by
  rw [owed_market was, owed_market (c := c') ⟨owner, size, marker, dex'.trans was.2.2.2⟩]
  exact more

/-- An account that still has data is not removed. -/
theorem committed_after {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {k : Pubkey} (long : (d.after.acctOrEmpty k).data.size ≠ 0) :
    d.committed.acctOrEmpty k = d.after.acctOrEmpty k := by
  rw [d.after_eq ok] at long ⊢
  rcases InitDex.emptied d.c d.committed k with same | gone
  · exact same.symm
  · exact absurd gone long

private theorem no_market {c : Chain} {pid dex k : Pubkey} (is : MarketOf c pid dex k) {n : Nat}
    (size : (c.acctOrEmpty k).data.size = n) (other : n ≠ Rec.Market.size.toNat) : False :=
  other (size.symm.trans is.2.1)

/-- A market that the instruction leaves at its place with no less money. -/
private theorem kept_le {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {dex k : Pubkey} (was : MarketOf d.c d.pid dex k) (owner : (d.after.acctOrEmpty k).owner = d.pid)
    (size : (d.after.acctOrEmpty k).data.size = Rec.Market.size.toNat)
    (marker : byteArrayReadU32 (d.after.acctOrEmpty k).data 0 = Rec.Market.marker)
    (dex' : (marketAt d.after k).dex = (marketAt d.c k).dex)
    (more : pots (marketAt d.c k) ≤ pots (marketAt d.after k)) :
    owedBy d.c d.pid dex k ≤ owedBy d.committed d.pid dex k := by
  have eq := committed_after ok (k := k) (by rw [size]; decide)
  refine Nat.le_trans (owed_le was owner size marker dex' more) (Nat.le_of_eq ?_)
  exact owed_same (by rw [eq]) (by rw [eq])

/-- Only the accounts in `keys` change, and each market among them is paid for or holds no less. -/
private theorem of_keys {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n}
    {dex k : Pubkey} (keys : List Pubkey) (rest : d.OnlyChanges keys)
    (falls : owedBy d.committed d.pid dex k < owedBy d.c d.pid dex k)
    (each : k ∈ keys → owedBy d.c d.pid dex k ≤ owedBy d.committed d.pid dex k ∨
      Payee d.c d.pid dex k d.metas d.sg) : Payee d.c d.pid dex k d.metas d.sg := by
  by_cases mine : k ∈ keys
  · exact (each mine).elim (fun le => absurd falls (Nat.not_lt.mpr le)) id
  · have eq : d.committed.acctOrEmpty k = d.c.acctOrEmpty k := rest k mine
    have kept := owed_same (c := d.c) (c' := d.committed) (pid := d.pid) (dex := dex) (k := k) (by rw [eq])
      (by rw [eq])
    omega

/-! ### Rows that move no market's money down -/

theorem initDex_pays : PaysOpStep IxOp.initDex :=
  of_handler (row IxOp.initDex Impl.initDexEntry) fun d ok dex k sane is falls => by
    let call : Audit.InitDex.Call := { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm }
    have done : call.ok := ok
    rcases Proofs.InitDex.untouched call done k with same | ⟨before, -⟩
    · have data : (d.after.acctOrEmpty k).data = (d.c.acctOrEmpty k).data := congrArg (·.data) same
      have eq := committed_after ok (k := k) (by rw [data, is.2.1]; decide)
      have owner : (d.after.acctOrEmpty k).owner = (d.c.acctOrEmpty k).owner := congrArg (·.owner) same
      have kept := owed_same (c := d.c) (c' := d.committed) (pid := d.pid) (dex := dex) (k := k)
        (by rw [eq, data]) (by rw [eq, owner])
      omega
    · exact absurd is.2.1 before.not_record.1

open Percolator.Core.Audit.CreateMarket in
theorem createMarket_pays : PaysOpStep IxOp.createMarket :=
  of_handler (row IxOp.createMarket Impl.CreateMarket.createEntry) fun d ok dex k sane is falls => by
    let call : Audit.CreateMarket.Call := { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, isDex, -, unused, -⟩ := (Proofs.CreateMarket.works call).mp done
    obtain ⟨only, -⟩ := Proofs.CreateMarket.nothingElseChanges call done
    refine of_keys (d := d) [call.dex.key, call.market.key] only falls fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact (no_market is isDex.2.2.1 (by decide)).elim
    · have zero : (0 : UInt32) = Rec.Market.marker := unused.2.2.2.symm.trans is.2.2.1
      exact absurd zero (by decide)

open Percolator.Core.Audit.Cranks in
theorem price_pays : PaysOpStep IxOp.updateOracle :=
  of_handler (row IxOp.updateOracle Impl.NewPrice.priceEntry) fun d ok dex k sane is falls => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Price := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨now, -, after, only⟩ := price_effect call done
    refine of_keys (d := d) [call.mkt.key] only falls fun m => .inl ?_
    obtain rfl := List.mem_singleton.mp m
    have eq : marketAt d.after call.mkt.key = call.mkt.after := rfl
    have before : marketAt d.c call.mkt.key = call.mkt.before := rfl
    refine kept_le ok is after.2.1 after.2.2.1 after.2.2.2 ?_ (Nat.le_of_eq ?_) <;> rw [eq, before, now]
    rfl

open Percolator.Core.Audit.Cranks in
theorem windDown_pays : PaysOpStep IxOp.startWindDown :=
  of_handler (row IxOp.startWindDown Impl.StartWindDown.windDownEntry) fun d ok dex k sane is falls => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨now, -, after, only⟩ := windDown_effect call done
    refine of_keys (d := d) [call.mkt.key] only falls fun m => .inl ?_
    obtain rfl := List.mem_singleton.mp m
    have eq : marketAt d.after call.mkt.key = call.mkt.after := rfl
    have before : marketAt d.c call.mkt.key = call.mkt.before := rfl
    refine kept_le ok is after.2.1 after.2.2.1 after.2.2.2 ?_ (Nat.le_of_eq ?_) <;> rw [eq, before, now]
    rfl

open Percolator.Core.Audit.Resolve in
theorem resolve_pays : PaysOpStep IxOp.resolveMarket :=
  of_handler (row IxOp.resolveMarket Impl.Resolve.resolveEntry) fun d ok dex k sane is falls => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have room := (resolve_onlyIf call done).2.2.2.2.2.2.2.2.2.2
    obtain ⟨now, -, after, only⟩ := resolve_effect call done
    refine of_keys (d := d) [call.mkt.key] only falls fun m => .inl ?_
    obtain rfl := List.mem_singleton.mp m
    have eq : marketAt d.after call.mkt.key = call.mkt.after := rfl
    have before : marketAt d.c call.mkt.key = call.mkt.before := rfl
    have moved : call.mkt.after.dex = call.mkt.before.dex := by
      rw [now]
      unfold settled handOn ResolveCall.resolved
      split <;> (try split) <;> rfl
    refine kept_le ok is after.2.1 after.2.2.1 after.2.2.2 (by rw [eq, before]; exact moved) (Nat.le_of_eq ?_)
    rw [eq, before, now]
    exact (settled_sum call.resolved room).symm

open Percolator.Core.Audit.Resolve in
theorem claim_pays : PaysOpStep IxOp.claimResolved :=
  of_handler (row IxOp.claimResolved Impl.Claim.claimEntry) fun d ok dex k sane is falls => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, oldP, sameDex, -, within, active, market, -⟩ := claim_onlyIf call done
    obtain ⟨-, -, -, -, -, -, -, -, only⟩ := claim_effect call done
    refine of_keys (d := d) [call.mkt.key, call.pfl.key] only falls fun m => .inr ?_
    rcases List.mem_cons.mp m with first | m
    · -- the gain of a position of the portfolio in the call
      have mktDex : call.mkt.before.dex = dex := by
        rw [first] at is
        exact is.2.2.2
      have held : call.mkt.key ∈ marketKeys d.c call.pfl.key := by
        refine List.mem_map.mpr ⟨call.leg, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨call.index, ?_, rfl⟩, ?_⟩, market⟩
        · exact List.mem_range.mpr within
        · exact decide_eq_true active
      have second : 1 < d.metas.length := by
        rw [count]
        decide
      have isP : PortfolioOf d.c d.pid dex call.pfl.key :=
        ⟨oldP.2.1, oldP.2.2.1, oldP.2.2.2, sameDex.trans mktDex⟩
      exact .inl ⟨d.metas[1], List.getElem_mem second, isP, first ▸ held⟩
    · rw [List.mem_singleton.mp m] at is
      exact (no_market is oldP.2.2.1 (by decide)).elim

/-! ### Calls about portfolios only -/

open Percolator.Core.Audit.Cranks in
theorem newPfl_pays : PaysOpStep IxOp.initPortfolio :=
  of_handler (row IxOp.initPortfolio Impl.NewPortfolio.initEntry) fun d ok dex k sane is falls => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, -, -, -, unused⟩ := (init_works call).mp done
    obtain ⟨-, -, -, -, only⟩ := init_effect call done
    refine of_keys (d := d) [call.pfl.key] only falls fun m => ?_
    obtain rfl := List.mem_singleton.mp m
    have zero : (0 : UInt32) = Rec.Market.marker := unused.symm.trans is.2.2.1
    exact absurd zero (by decide)

open Percolator.Core.Audit.OwnerOps in
theorem matcher_pays : PaysOpStep IxOp.setPortfolioMatcher :=
  of_handler (row IxOp.setPortfolioMatcher Impl.SetMatcher.setMatcherEntry) fun d ok dex k sane is falls => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (matcher_onlyIf call done).2.2.2.2.2.1
    obtain ⟨-, -, -, -, only⟩ := matcher_effect call done
    refine of_keys (d := d) [call.pfl.key] only falls fun m => ?_
    obtain rfl := List.mem_singleton.mp m
    exact (no_market is old.2.2.1 (by decide)).elim

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio_pays : PaysOpStep IxOp.closeAccount :=
  of_handler (row IxOp.closeAccount Impl.ClosePortfolio.closePortfolioEntry) fun d ok dex k sane is falls => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (portfolio_onlyIf call done).2.2.2.2.2.2.1
    obtain ⟨-, paid, -, only⟩ := portfolio_closed call done
    refine of_keys (d := d) [call.pfl.key, call.owner.key] only falls fun m => .inl ?_
    rcases List.mem_cons.mp m with first | m
    · rw [first] at is
      exact (no_market is old.2.2.1 (by decide)).elim
    · rw [List.mem_singleton.mp m] at is ⊢
      have data : (d.after.acctOrEmpty call.owner.key).data = (d.c.acctOrEmpty call.owner.key).data :=
        congrArg (·.data) paid
      have eq := committed_after ok (k := call.owner.key) (by rw [data, is.2.1]; decide)
      have owner : (d.after.acctOrEmpty call.owner.key).owner = (d.c.acctOrEmpty call.owner.key).owner :=
        congrArg (·.owner) paid
      exact Nat.le_of_eq (owed_same (c := d.c) (by rw [eq, data]) (by rw [eq, owner])).symm

open Percolator.Core.Audit.OwnerOps in
/-- Only a market with nothing in it closes. -/
theorem closeMarket_pays : PaysOpStep IxOp.closeMarket :=
  of_handler (row IxOp.closeMarket Impl.CloseMarket.closeMarketEntry) fun d ok dex k sane is falls => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseMkt := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, -, -, -, pool, ins, buf, reward, -⟩ := market_onlyIf call done
    obtain ⟨-, paid, -, only⟩ := market_closed call done
    refine of_keys (d := d) [call.mkt.key, call.dest.key] only falls fun m => .inl ?_
    rcases List.mem_cons.mp m with first | m
    · rw [first] at is ⊢
      rw [owed_market is]
      have p : (marketAt d.c call.mkt.key).realizedPool = 0 := pool
      have i : (marketAt d.c call.mkt.key).insurance = 0 := ins
      have b : (marketAt d.c call.mkt.key).buffer = 0 := buf
      have r : (marketAt d.c call.mkt.key).rewardAccrued = 0 := reward
      unfold pots
      rw [p, i, b, r]
      exact Nat.zero_le _
    · rw [List.mem_singleton.mp m] at is ⊢
      have data : (d.after.acctOrEmpty call.dest.key).data = (d.c.acctOrEmpty call.dest.key).data :=
        congrArg (·.data) paid
      have eq := committed_after ok (k := call.dest.key) (by rw [data, is.2.1]; decide)
      have owner : (d.after.acctOrEmpty call.dest.key).owner = (d.c.acctOrEmpty call.dest.key).owner :=
        congrArg (·.owner) paid
      exact Nat.le_of_eq (owed_same (c := d.c) (by rw [eq, data]) (by rw [eq, owner])).symm

/-! ### Clearing a dead position -/

theorem clear_pays : PaysOpStep IxOp.clearDeadLeg :=
  of_handler (row IxOp.clearDeadLeg Impl.ClearPosition.clearEntry) fun d ok dex k sane is falls => by
    have ran := d.ran ok
    have allowed := Proofs.ClearPosition.ok_of_ran d.fits ran
    obtain ⟨mkt, pfl, shape, -, ⟨dx, isPfl⟩, -⟩ :=
      (Proofs.ClearPosition.refusedChangesNothing d.c d.pid d.metas d.sg d.ix d.fits).2 allowed
    obtain ⟨mkt', pfl', x, j, new, ms, -, -, -, -, -, -, -, wrote⟩ := Proofs.ClearPosition.did d.fits ran
    obtain ⟨rfl, rfl⟩ : mkt = mkt' ∧ pfl = pfl' := by simpa using shape.symm.trans ms
    refine of_keys (d := d) [mkt.key, pfl.key] (fun q out => wrote.others q out (by simp)) falls fun m => .inl ?_
    rcases List.mem_cons.mp m with first | m
    · rw [first] at is ⊢
      -- the words written are not the market's money
      have long : (d.c.acctOrEmpty mkt.key).data.size = 424 := is.2.1
      cases get : d.c.accts mkt.key with
      | none =>
        simp only [Chain.acctOrEmpty, get] at long
        exact absurd (show (0 : Nat) = 424 from long) (by decide)
      | some a =>
        have before : d.c.acctOrEmpty mkt.key = a := by simp only [Chain.acctOrEmpty, get]
        have written := wrote.written _ List.mem_cons_self (by simp) a get
        rw [TypedRecord.afterWrites_eq] at written
        have after : d.committed.acctOrEmpty mkt.key = { a with
            data := DslLifecycle.applyWordsBytes a.data (Proofs.ClearPosition.marketPuts new).words } := by
          simp only [Chain.acctOrEmpty, written]
        rw [before] at long
        have size : (d.committed.acctOrEmpty mkt.key).data.size = Rec.Market.size.toNat := by
          rw [after]
          exact (DslLifecycle.applyWordsBytes_size _ _).trans long
        have marker : byteArrayReadU32 (d.committed.acctOrEmpty mkt.key).data 0 = Rec.Market.marker := by
          rw [after]
          have old := is.2.2.1
          rw [before] at old
          exact Rec.Market.set_marker a.data _ (by omega) old
        have owner : (d.committed.acctOrEmpty mkt.key).owner = d.pid := by
          rw [after]
          have old := is.1
          rwa [before] at old
        have now : marketAt d.committed mkt.key = { marketAt d.c mkt.key with
            oiLong := new.oiLong, oiShort := new.oiShort, rawBasisLong := new.rawLong,
            rawBasisShort := new.rawShort, activeLegs := new.activeLegs } := by
          unfold marketAt
          rw [after, before]
          dsimp only
          rw [Proofs.ClearPosition.marketPuts, Rec.Market.readBytes_set _ _ (by omega)]
          rfl
        refine owed_le is owner size marker (by rw [now]) (Nat.le_of_eq ?_)
        rw [now]
        rfl
    · rw [List.mem_singleton.mp m] at is
      exact (no_market is isPfl.2.1 (by decide)).elim

/-! ### Payments -/

theorem deposit_pays (kind : Audit.PayIn.Goal)
    (routed : Attempt.Routes Percolator.Core.program kind.op kind.entry) : PaysOpStep kind.op :=
  of_handler routed fun d ok dex k sane is falls => by
    let call : Audit.PayIn.Call kind := { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm }
    have done : call.ok := ok
    have allowed := Audit.PayIn.onlyIf.1 kind call done
    obtain ⟨-, -, -, -, -, -, -, takes, -, -, -, -, -, -, -, fits⟩ := allowed
    obtain ⟨got, -, after, -⟩ := Audit.PayIn.goalGetsIt kind call done
    obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind call done
    obtain ⟨-, -, -, moves⟩ := Audit.PayIn.tokensArrive kind call done
    refine of_keys (d := d) [call.goal.key, call.source.key, call.vault.key] only falls fun m => .inl ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with first | rfl | rfl
    · rw [first] at is ⊢
      cases kind with
      | portfolio => exact (no_market is takes.1.2.2.1 (by decide)).elim
      | insurance =>
        have gained : marketAt d.after call.goal.key = { marketAt d.c call.goal.key with
            insurance := (marketAt d.c call.goal.key).insurance + call.amount } := got
        have room : (marketAt d.c call.goal.key).insurance.toNat + call.amount.toNat < 2 ^ 64 := fits
        refine kept_le ok is after.1.2.1 after.1.2.2.1 after.1.2.2.2 (by rw [gained]) ?_
        rw [gained]
        unfold pots
        dsimp only
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt room]
        omega
      | buffer =>
        have gained : marketAt d.after call.goal.key = { marketAt d.c call.goal.key with
            buffer := (marketAt d.c call.goal.key).buffer + call.amount } := got
        have room : (marketAt d.c call.goal.key).buffer.toNat + call.amount.toNat < 2 ^ 64 := fits
        refine kept_le ok is after.1.2.1 after.1.2.2.1 after.1.2.2.2 (by rw [gained]) ?_
        rw [gained]
        unfold pots
        dsimp only
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt room]
        omega
    · exact (no_market is moves.source.2.1 (by decide)).elim
    · exact (no_market is moves.destination.2.1 (by decide)).elim

open Percolator.Core.Audit.Withdraw in
theorem withdraw_pays : PaysOpStep IxOp.withdrawCollateral :=
  of_handler (row IxOp.withdrawCollateral Impl.Withdraw.withdrawEntry) fun d ok dex k sane is falls => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    have done : call.ok := ok
    have p := Proofs.Withdraw.did done
    refine of_keys (d := d) [call.pfl.key, call.dest.key, call.vault.key] p.only falls fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact (no_market is p.isPortfolio.2.2.1 (by decide)).elim
    · exact (no_market is p.paid.destination.2.1 (by decide)).elim
    · exact (no_market is p.paid.source.2.1 (by decide)).elim

open Percolator.Core.Audit.PotPayout in
theorem potPayout_pays (pot : Audit.PotPayout.Pot)
    (routed : Attempt.Routes Percolator.Core.program pot.op pot.entry) : PaysOpStep pot.op :=
  of_handler routed fun d ok dex k sane is falls => by
    let call : Audit.PotPayout.Call pot :=
      { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, -, -, key, signed, -⟩ := Audit.PotPayout.onlyIf.1 pot call done
    obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot call done
    have moves := (Audit.PotPayout.tokensArrive pot call done).2.2
    refine of_keys (d := d) [call.mkt.key, call.dest.key, call.vault.key] only falls fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with first | rfl | rfl
    · refine .inr ?_
      rw [first]
      cases pot with
      | insurance =>
        have named : (marketAt d.c call.mkt.key).insuranceAuth = call.auth.key := key
        refine .inr (.inl ?_)
        rw [named]
        exact signed
      | buffer =>
        have named : (marketAt d.c call.mkt.key).bufferAuth = call.auth.key := key
        refine .inr (.inr (.inl ?_))
        rw [named]
        exact signed
    · exact (no_market is moves.destination.2.1 (by decide)).elim
    · exact (no_market is moves.source.2.1 (by decide)).elim

open Percolator.Core.Audit.ClaimReward in
theorem claimReward_pays : PaysOpStep IxOp.claimReward :=
  of_handler (row IxOp.claimReward Impl.ClaimReward.claimEntry) fun d ok dex k sane is falls => by
    let call : Audit.ClaimReward.Call := { d with enough := Nat.le_of_eq (Audit.ClaimReward.exactCount d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, -, -, key, signed, -⟩ := Audit.ClaimReward.onlyIf.1 call done
    obtain ⟨only, -⟩ := Audit.ClaimReward.nothingElseChanges call done
    have moves := (Audit.ClaimReward.tokensArrive call done).2.2
    refine of_keys (d := d) [call.mkt.key, call.dest.key, call.vault.key] only falls fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with first | rfl | rfl
    · have named : (marketAt d.c call.mkt.key).rewardRecipient = call.auth.key := key
      rw [first]
      refine .inr (.inr (.inr (.inr ?_)))
      rw [named]
      exact signed
    · exact (no_market is moves.destination.2.1 (by decide)).elim
    · exact (no_market is moves.source.2.1 (by decide)).elim

/-! ### The refresh and mode 0: whatever moves in a market is for the portfolio in the call -/

/-- A market that the call was given is one of a position of its portfolio. The DEX of the portfolio is the
    market's, so the sanity of that DEX is all that is needed. -/
theorem portfolio_payee {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (dex k : Pubkey) (sane : Sane r.c r.pid dex) (is : MarketOf r.c r.pid dex k)
    (falls : owedBy r.committed r.pid dex k < owedBy r.c r.pid dex k) :
    Payee r.c r.pid dex k r.metas r.sg := by
  obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  have facts : PortfolioOf r.c r.pid r.dex.key r.portfolio.key ∧
      ∀ a ∈ r.markets, (marketAt r.c a.key).dex = r.dex.key := by
    rcases which with h | ⟨h, -⟩
    · cases h
      obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts Impl.PortfolioProgram.refresh.wellFormed r
        (Proofs.PortfolioRan.refresh_ran ok)
      exact ⟨f.pfl, fun a m => (f.market a m).1.2.2.2⟩
    · cases h
      obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts Impl.PortfolioProgram.closeBroken.wellFormed r
        (Proofs.PortfolioRan.close_ran ok)
      exact ⟨f.pfl, fun a m => (f.market a m).1.2.2.2⟩
  refine of_keys (d := r) (r.portfolio.key :: r.markets.map (·.key)) only falls fun m => .inr ?_
  rcases List.mem_cons.mp m with first | listed
  · rw [first] at is
    exact (no_market is facts.1.2.1 (by decide)).elim
  obtain ⟨a, inside, rfl⟩ := List.mem_map.mp listed
  have same : r.dex.key = dex := (facts.2 a inside).symm.trans is.2.2.2
  have happ : r.Happened := ⟨ok, same ▸ sane⟩
  have whole := Proofs.PortfolioRan.wholePortfolio r which happ
  have held : a.key ∈ marketKeys r.c r.portfolio.key := whole.2.2.1.mem_iff.mp listed
  have long : 1 < r.metas.length := by
    exact Nat.lt_of_lt_of_le (show 1 < PortfolioText.Accounts.count by decide) r.enough
  exact .inl ⟨r.metas[1], List.getElem_mem long, same ▸ facts.1, held⟩

theorem refresh_pays : PaysOpStep IxOp.refreshLeg :=
  of_handler (row IxOp.refreshLeg Impl.PortfolioProgram.refresh.entry) fun d ok dex k sane is falls => by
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
    rw [← committed] at falls
    exact portfolio_payee r (.inl rfl) fine dex k sane is falls

theorem liquidate_pays : PaysOpStep IxOp.liquidate :=
  of_handler (row IxOp.liquidate Impl.PortfolioProgram.closeBroken.entry) fun d ok dex k sane is falls => by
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
    have isClose : r.isClose := ⟨rfl, show byteArrayRead r.ix 1 = 0 by rw [PortfolioRan.close_data fine]; rfl⟩
    rw [← committed] at falls
    exact portfolio_payee r (.inr isClose) fine dex k sane is falls

/-! ### Every row -/

/-- A new row of the table makes this fail until it has its own. -/
theorem paysOpSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, PaysOpStep op := by
  intro op listed
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp listed
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals first
    | exact initDex_pays
    | exact createMarket_pays
    | exact price_pays
    | exact newPfl_pays
    | exact deposit_pays .portfolio (row IxOp.depositCollateral Impl.Deposit.collateralEntry)
    | exact withdraw_pays
    | exact deposit_pays .insurance (row IxOp.depositInsurance Impl.Deposit.insuranceEntry)
    | exact potPayout_pays .insurance (row IxOp.withdrawInsurance Impl.PotPayout.insuranceEntry)
    | exact refresh_pays
    | exact liquidate_pays
    | exact clear_pays
    | exact windDown_pays
    | exact resolve_pays
    | exact claim_pays
    | exact closePortfolio_pays
    | exact claimReward_pays
    | exact matcher_pays
    | exact deposit_pays .buffer (row IxOp.depositBuffer Impl.Deposit.bufferEntry)
    | exact potPayout_pays .buffer (row IxOp.withdrawBuffer Impl.PotPayout.bufferEntry)
    | exact closeMarket_pays

/-- 2b of the headline page, for the table as it is. -/
theorem paysOnlyItsOwn_holds : PaysOnlyItsOwn := paysOnlyItsOwn paysOpSteps

end Percolator.Core.Proofs.Pays
