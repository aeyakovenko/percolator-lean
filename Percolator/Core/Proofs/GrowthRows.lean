import Percolator.Core.Proofs.TakeoverRow
import Percolator.Core.Proofs.TradeSignedRow
import Percolator.Core.Proofs.TradeWithMatcherRow
import Percolator.Core.Proofs.GrowthStep
import Percolator.Core.Proofs.MarketHistory
import Percolator.Core.Proofs.MarketRows

/-! # No row of the table without trades grows a position (`GrowthOpStep`) -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Growth

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.Never

/-- The row of the table for `IxOp.op`. -/
local macro "row " op:ident e:term : term =>
  `(Percolator.Core.routes (by simp [Percolator.Core.rows] : ($op, $e) ∈ Percolator.Core.rows))

/-- One account: each position with units that it has afterwards, it had, on the same side, with no fewer units. -/
def Shrunk (c c' : Chain) (pid k : Pubkey) : Prop := ∀ dex, PortfolioOf c' pid dex k →
  ∀ l' ∈ positions c' k, l'.side ≠ SIDE_FLAT → PortfolioOf c pid dex k ∧
    ∃ l ∈ positions c k, l.market = l'.market ∧ l.marketId = l'.marketId ∧ l.side = l'.side ∧
      l'.rawBasis.toNat ≤ l.rawBasis.toNat

theorem allowed_of {c c' : Chain} {pid : Pubkey} {e : TxEntry} (each : ∀ k, Shrunk c c' pid k) :
    GrowthAllowed pid c c' e := by
  intro dex p is ⟨l', mem, side, fresh⟩
  exact absurd (each p dex is l' mem side).2 fresh

/-- The data and the owner are what they were. -/
theorem Shrunk.same {c c' : Chain} {pid k : Pubkey} (data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data)
    (owner : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner) : Shrunk c c' pid k := by
  intro dex is l' mem _
  have pos : positions c' k = positions c k := by
    unfold positions
    rw [data]
  refine ⟨?_, l', pos ▸ mem, rfl, rfl, rfl, Nat.le_refl _⟩
  unfold PortfolioOf portfolioAt at is ⊢
  rwa [data, owner] at is

/-- No portfolio afterwards. -/
theorem Shrunk.none {c c' : Chain} {pid k : Pubkey}
    (size : (c'.acctOrEmpty k).data.size ≠ Rec.Portfolio.accountSize.toNat) : Shrunk c c' pid k :=
  fun _ is => absurd is.2.1 size

/-- A portfolio before and after, of the same DEX, and each position with units was there. -/
theorem Shrunk.portfolio {c c' : Chain} {pid dex k : Pubkey} (was : PortfolioOf c pid dex k)
    (dex' : (portfolioAt c' k).dex = dex)
    (had : ∀ l' ∈ positions c' k, l'.side ≠ SIDE_FLAT → ∃ l ∈ positions c k,
      l.market = l'.market ∧ l.marketId = l'.marketId ∧ l.side = l'.side ∧ l'.rawBasis.toNat ≤ l.rawBasis.toNat) :
    Shrunk c c' pid k := by
  intro d is l' mem side
  have : d = dex := is.2.2.2.symm.trans dex'
  exact ⟨this ▸ was, had l' mem side⟩

/-- The same places. -/
theorem positions_places {c c' : Chain} {k : Pubkey} (places : ∀ j < 8,
    positionIn (c'.acctOrEmpty k).data j = positionIn (c.acctOrEmpty k).data j) : positions c' k = positions c k := by
  unfold positions
  exact congrArg _ (List.map_congr_left fun j within => places j (List.mem_range.mp within))

theorem Shrunk.places {c c' : Chain} {pid dex k : Pubkey} (was : PortfolioOf c pid dex k)
    (dex' : (portfolioAt c' k).dex = (portfolioAt c k).dex) (places : ∀ j < 8,
    positionIn (c'.acctOrEmpty k).data j = positionIn (c.acctOrEmpty k).data j) : Shrunk c c' pid k :=
  .portfolio was (dex'.trans was.2.2.2) fun l' mem _ =>
    ⟨l', positions_places places ▸ mem, rfl, rfl, rfl, Nat.le_refl _⟩

/-- Only the accounts in `keys` change. -/
theorem of_keys {c c' : Chain} {pid : Pubkey} (keys : List Pubkey)
    (rest : ∀ k ∉ keys, c'.acctOrEmpty k = c.acctOrEmpty k) (each : ∀ k ∈ keys, Shrunk c c' pid k) :
    ∀ k, Shrunk c c' pid k := fun k => by
  by_cases mine : k ∈ keys
  · exact each k mine
  · exact .same (by rw [rest k mine]) (by rw [rest k mine])

/-! ### From the instruction to the end of the transaction -/

theorem of_attempts {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ d : Attempt run op 0, d.ok → (∀ dex, Sane d.c d.pid dex) → (∀ dex, Sane d.committed d.pid dex) →
      ∀ k, Shrunk d.c d.after d.pid k) : GrowthOpStep op :=
  fun dep c c' metas sg data calls reached numbered sane byte step => by
    have after := (saneOpStep_all op dep c c' metas sg data calls reached numbered sane byte step).2
    exact of_handler routed
      (Q := fun a b => a = c → (∀ dex, Sane b dep.progId dex) →
        GrowthAllowed dep.progId a b (.ours metas sg data calls))
      reached byte step (fun d ok pid _ same saneAfter => by
        rw [← pid] at saneAfter ⊢
        have shrunk := each d ok (fun x => by rw [pid, same]; exact sane x) saneAfter
        refine allowed_of fun k x is l' mem side => ?_
        have lives : (d.committed.acctOrEmpty k).lamports ≠ 0 := (saneAfter x).2.2.2 k (.inr is)
        have eq : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := d.after_acct ok (.inl lives)
        have is' : PortfolioOf d.after d.pid x k := by
          unfold PortfolioOf portfolioAt at is ⊢
          rw [eq]
          exact is
        have mem' : l' ∈ positions d.after k := by
          unfold positions at mem ⊢
          rw [eq]
          exact mem
        exact shrunk k x is' l' mem' side)
      rfl after

theorem of_each {op : UInt8} {run : Ptr → SolanaM Unit} (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ d : Attempt run op 0, d.ok → (∀ dex, Sane d.c d.pid dex) → ∀ k, Shrunk d.c d.after d.pid k) :
    GrowthOpStep op :=
  of_attempts routed fun d ok sane _ => each d ok sane

private theorem not_portfolio {n : Nat} (size : n = 165 ∨ n = 0 ∨ n = Rec.Dex.size.toNat ∨
    n = Rec.Market.size.toNat) : n ≠ Rec.Portfolio.accountSize.toNat := by
  rcases size with rfl | rfl | rfl | rfl <;> decide

/-- A token account is one still or is removed. -/
private theorem token {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {pid k : Pubkey} (committed : (d.committed.acctOrEmpty k).data.size = 165) : Shrunk d.c d.after pid k := by
  refine .none (not_portfolio ?_)
  rw [d.after_eq ok]
  rcases InitDex.emptied d.c d.committed k with eq | gone
  · exact .inl (by rw [eq]; exact committed)
  · exact .inr (.inl gone)

/-! ### Rows that touch no portfolio -/

theorem initDex_growth : GrowthOpStep IxOp.initDex :=
  of_each (row IxOp.initDex Impl.initDexEntry) fun d ok _ k => by
    let call : Audit.InitDex.Call := { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm }
    have done : call.ok := ok
    rcases Proofs.InitDex.untouched call done k with same | ⟨-, now⟩
    · exact .same (congrArg (·.data) same) (congrArg (·.owner) same)
    · exact .none now.not_record.2

open Percolator.Core.Audit.CreateMarket in
theorem createMarket_growth : GrowthOpStep IxOp.createMarket :=
  of_each (row IxOp.createMarket Impl.CreateMarket.createEntry) fun d ok _ => by
    let call : Audit.CreateMarket.Call := { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, isDex, -, -, -⟩ := (Proofs.CreateMarket.works call).mp done
    obtain ⟨-, record, -⟩ := Proofs.CreateMarket.exactlyAsAsked call done
    obtain ⟨only, -, dexData, -⟩ := Proofs.CreateMarket.nothingElseChanges call done
    refine of_keys [call.dex.key, call.market.key] (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact .none (not_portfolio (.inr (.inr (.inl (dexData.2.2.trans isDex.2.2.1)))))
    · exact .none (not_portfolio (.inr (.inr (.inr record.2.2.1))))

open Percolator.Core.Audit.Cranks in
theorem price_growth : GrowthOpStep IxOp.updateOracle :=
  of_each (row IxOp.updateOracle Impl.NewPrice.priceEntry) fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Price := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, is, only⟩ := price_effect call done
    refine of_keys [call.mkt.key] (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    obtain rfl := List.mem_singleton.mp m
    exact .none (not_portfolio (.inr (.inr (.inr is.2.2.1))))

open Percolator.Core.Audit.Cranks in
theorem windDown_growth : GrowthOpStep IxOp.startWindDown :=
  of_each (row IxOp.startWindDown Impl.StartWindDown.windDownEntry) fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, is, only⟩ := windDown_effect call done
    refine of_keys [call.mkt.key] (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    obtain rfl := List.mem_singleton.mp m
    exact .none (not_portfolio (.inr (.inr (.inr is.2.2.1))))

open Percolator.Core.Audit.Resolve in
theorem resolve_growth : GrowthOpStep IxOp.resolveMarket :=
  of_each (row IxOp.resolveMarket Impl.Resolve.resolveEntry) fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, is, only⟩ := resolve_effect call done
    refine of_keys [call.mkt.key] (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    obtain rfl := List.mem_singleton.mp m
    exact .none (not_portfolio (.inr (.inr (.inr is.2.2.1))))

/-! ### Payments -/

theorem deposit_growth (kind : Audit.PayIn.Goal)
    (routed : Attempt.Routes Percolator.Core.program kind.op kind.entry) : GrowthOpStep kind.op :=
  of_each routed fun d ok _ => by
    let call : Audit.PayIn.Call kind := { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, takes, -⟩ := Audit.PayIn.onlyIf.1 kind call done
    obtain ⟨got, -, after, legs⟩ := Audit.PayIn.goalGetsIt kind call done
    obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind call done
    obtain ⟨-, -, -, moves⟩ := Audit.PayIn.tokensArrive kind call done
    refine of_keys [call.goal.key, call.source.key, call.vault.key]
      (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · cases kind with
      | portfolio =>
        have gained : Rec.Portfolio.readBytes call.goal.new.data = { Rec.Portfolio.readBytes call.goal.old.data with
            capital := (Rec.Portfolio.readBytes call.goal.old.data).capital + call.amount } := got
        refine .places (dex := (portfolioAt call.c call.goal.key).dex)
          ⟨takes.1.2.1, takes.1.2.2.1, takes.1.2.2.2, rfl⟩ ?_ fun j within => legs rfl j within
        change (Rec.Portfolio.readBytes call.goal.new.data).dex = (Rec.Portfolio.readBytes call.goal.old.data).dex
        rw [gained]
      | insurance => exact .none (not_portfolio (.inr (.inr (.inr after.1.2.2.1))))
      | buffer => exact .none (not_portfolio (.inr (.inr (.inr after.1.2.2.1))))
    · exact token done (moves.sourceBytes.2.1.trans moves.source.2.1)
    · exact token done (moves.destinationBytes.2.1.trans moves.destination.2.1)

open Percolator.Core.Audit.Withdraw in
theorem withdraw_growth : GrowthOpStep IxOp.withdrawCollateral :=
  of_each (row IxOp.withdrawCollateral Impl.Withdraw.withdrawEntry) fun d ok _ => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    have done : call.ok := ok
    have p := Proofs.Withdraw.did done
    obtain ⟨now, -, legs⟩ := Proofs.Withdraw.yourFreeMoneyPays call done
    refine of_keys [call.pfl.key, call.dest.key, call.vault.key]
      (fun k out => call.after_of_onlyChanges done p.only out) fun k m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · refine .places (dex := (portfolioAt call.c call.pfl.key).dex)
        ⟨p.isPortfolio.2.1, p.isPortfolio.2.2.1, p.isPortfolio.2.2.2, rfl⟩ ?_ fun j within => legs j within
      change call.pfl.after.dex = call.pfl.before.dex
      rw [now]
    · exact token done (p.paid.destinationBytes.2.1.trans p.paid.destination.2.1)
    · exact token done (p.paid.sourceBytes.2.1.trans p.paid.source.2.1)

open Percolator.Core.Audit.PotPayout in
theorem potPayout_growth (pot : Audit.PotPayout.Pot)
    (routed : Attempt.Routes Percolator.Core.program pot.op pot.entry) : GrowthOpStep pot.op :=
  of_each routed fun d ok _ => by
    let call : Audit.PotPayout.Call pot :=
      { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, after⟩ := Audit.PotPayout.onlyThisPotPays pot call done
    obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot call done
    have moves := (Audit.PotPayout.tokensArrive pot call done).2.2
    refine of_keys [call.mkt.key, call.dest.key, call.vault.key]
      (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact .none (not_portfolio (.inr (.inr (.inr after.2.2.1))))
    · exact token done (moves.destinationBytes.2.1.trans moves.destination.2.1)
    · exact token done (moves.sourceBytes.2.1.trans moves.source.2.1)

open Percolator.Core.Audit.ClaimReward in
theorem claimReward_growth : GrowthOpStep IxOp.claimReward :=
  of_each (row IxOp.claimReward Impl.ClaimReward.claimEntry) fun d ok _ => by
    let call : Audit.ClaimReward.Call := { d with enough := Nat.le_of_eq (Audit.ClaimReward.exactCount d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, after⟩ := Audit.ClaimReward.onlyTheRewardPays call done
    obtain ⟨only, -⟩ := Audit.ClaimReward.nothingElseChanges call done
    have moves := (Audit.ClaimReward.tokensArrive call done).2.2
    refine of_keys [call.mkt.key, call.dest.key, call.vault.key]
      (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact .none (not_portfolio (.inr (.inr (.inr after.2.2.1))))
    · exact token done (moves.destinationBytes.2.1.trans moves.destination.2.1)
    · exact token done (moves.sourceBytes.2.1.trans moves.source.2.1)

/-! ### The refresh and mode 0: a position stays with its units, or goes -/

theorem portfolio_shrinks {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (sane : ∀ dex, Sane r.c r.pid dex) : ∀ k, Shrunk r.c r.after r.pid k := by
  have happ : r.Happened := ⟨ok, sane _⟩
  obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  have whole := Proofs.PortfolioRan.wholePortfolio r which happ
  have isP := whole.2.1
  refine of_keys (r.portfolio.key :: r.markets.map (·.key))
    (fun k out => r.after_of_onlyChanges ok only out) fun k m => ?_
  rcases List.mem_cons.mp m with first | listed
  · have now := (Proofs.PortfolioSane.portfolio_iff which happ r.portfolio.key).mpr isP
    rw [first]
    refine .portfolio isP now.2.2.2 fun l' mem _ => ?_
    have stays := Proofs.PortfolioThen.positionsStay r which happ
    obtain ⟨l, inside, number, fine, open_⟩ := stays.2 l' mem
    obtain ⟨l'', member, eq⟩ := (stays.1 l inside fine).2 open_
    have nodup := ((Proofs.PortfolioSane.sane_after which happ).2.1 _ now).2.2.1
    have number'' : l''.marketId = l'.marketId := by
      rw [eq]
      exact number
    have same : l'' = l' := by
      have inj : ∀ (xs : List Rec.Leg), (xs.map (·.marketId)).Nodup → ∀ a ∈ xs, ∀ b ∈ xs,
          a.marketId = b.marketId → a = b := by
        intro xs
        induction xs with
        | nil => intro _ a ha; cases ha
        | cons x xs ih =>
          intro nd a ha b hb e
          rw [List.map_cons, List.nodup_cons] at nd
          rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exact absurd (List.mem_map.mpr ⟨b, hb', e.symm⟩) nd.1
          · exact absurd (List.mem_map.mpr ⟨a, ha', e⟩) nd.1
          · exact ih nd.2 a ha' b hb' e
      exact inj _ nodup l'' member l' mem number''
    refine ⟨l, inside, ?_⟩
    rw [← same, eq]
    exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
  obtain ⟨l, inside, rfl⟩ := List.mem_map.mp (whole.2.2.1.mem_iff.mp listed)
  have was : MarketOf r.c r.pid r.dex.key l.market := ((happ.2.2.1 _ isP).2.2.2 l inside).1
  have now := (Proofs.PortfolioSane.market_iff which happ l.market).mpr was
  exact .none (not_portfolio (.inr (.inr (.inr now.2.1))))

theorem refresh_growth : GrowthOpStep IxOp.refreshLeg :=
  of_each (row IxOp.refreshLeg Impl.PortfolioProgram.refresh.entry) fun d ok sane => by
    obtain ⟨r, fine, c, pid, after, -⟩ := Never.refresh_call d ok
    rw [← c, ← pid, ← after]
    rw [← c, ← pid] at sane
    exact portfolio_shrinks r (.inl rfl) fine sane

theorem liquidate_growth : GrowthOpStep IxOp.liquidate :=
  of_each (row IxOp.liquidate Impl.PortfolioProgram.closeBroken.entry) fun d ok sane => by
    obtain ⟨r, close, fine, c, pid, after, -⟩ := Never.closeBroken_call d ok
    rw [← c, ← pid, ← after]
    rw [← c, ← pid] at sane
    exact portfolio_shrinks r (.inr close) fine sane

/-! ### Clearing a dead position, and a claim -/

theorem clear_growth : GrowthOpStep IxOp.clearDeadLeg :=
  of_attempts (row IxOp.clearDeadLeg Impl.ClearPosition.clearEntry) fun d ok sane saneAfter => by
    have ran := d.ran ok
    have allowed := Proofs.ClearPosition.ok_of_ran d.fits ran
    obtain ⟨mkt, pfl, shape, -, ⟨dex, isPfl⟩, -⟩ :=
      (Proofs.ClearPosition.refusedChangesNothing d.c d.pid d.metas d.sg d.ix d.fits).2 allowed
    rw [shape] at ran allowed
    have bounds : AgaveTxBounds d.c [mkt, pfl] d.sg d.ix := shape ▸ d.fits
    let r : Audit.ClearPosition.Clear :=
      ⟨d.c, d.pid, dex, d.sg, d.ix, mkt, pfl, bounds, d.opcode.2, allowed, sane dex, isPfl⟩
    have same : ∀ k, d.committed.acctOrEmpty k = r.after.acctOrEmpty k := Never.clear_same r ran
    obtain ⟨⟨l, -, free, -⟩, -, market, portfolio, -, rest, -⟩ := Proofs.ClearPosition.closesOnePosition r
    obtain ⟨A, made⟩ : ∃ A, A = r.after := ⟨_, rfl⟩
    have portfolio' : PortfolioOf A d.pid dex pfl.key := made ▸ portfolio
    have market' : MarketOf A d.pid dex mkt.key := made ▸ market
    have each : ∀ k, Shrunk d.c A d.pid k := by
      refine of_keys [mkt.key, pfl.key] (fun k out => ?_) fun k m => ?_
      · have eq : r.after.accts k = d.c.accts k := rest k out
        rw [made]
        unfold Chain.acctOrEmpty
        rw [eq]
      rcases List.mem_cons.mp m with first | m
      · rw [first]
        exact .none (not_portfolio (.inr (.inr (.inr market'.2.1))))
      · rw [List.mem_singleton.mp m]
        refine .portfolio isPfl portfolio'.2.2.2 fun l' mem side => ?_
        have places := free.2.2
        dsimp only at places
        rcases (places l').mp (made ▸ mem) with ⟨before, -⟩ | ⟨flat, -⟩
        · exact ⟨l', before, rfl, rfl, rfl, Nat.le_refl _⟩
        · exact absurd (by rw [flat]) side
    -- the transaction removes none of these records
    intro k x is l' mem side
    have eq : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
      rw [d.after_eq ok]
      rcases InitDex.emptied d.c d.committed k with e | gone
      · exact e
      · have size := is.2.1
        rw [d.after_eq ok] at size
        exact absurd (gone.symm.trans size) (by decide)
    have sk : d.committed.acctOrEmpty k = A.acctOrEmpty k := by
      rw [made]
      exact same k
    have is' : PortfolioOf A d.pid x k := by
      unfold PortfolioOf portfolioAt at is ⊢
      rw [← sk, ← eq]
      exact is
    have mem' : l' ∈ positions A k := by
      unfold positions at mem ⊢
      rw [← sk, ← eq]
      exact mem
    exact each k x is' l' mem' side

open Percolator.Core.Audit.Resolve in
theorem claim_growth : GrowthOpStep IxOp.claimResolved :=
  of_each (row IxOp.claimResolved Impl.Claim.claimEntry) fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, oldP, -⟩ := claim_onlyIf call done
    obtain ⟨pflNow, -, taken, others, -, -, mktRec, pflRec, only⟩ := claim_effect call done
    refine of_keys [call.mkt.key, call.pfl.key] (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    rcases List.mem_cons.mp m with first | m
    · rw [first]
      exact .none (not_portfolio (.inr (.inr (.inr mktRec.2.2.1))))
    · rw [List.mem_singleton.mp m]
      refine .portfolio (dex := (portfolioAt call.c call.pfl.key).dex)
        ⟨oldP.2.1, oldP.2.2.1, oldP.2.2.2, rfl⟩ ?_ fun l' mem _ => ?_
      · change call.pfl.after.dex = call.pfl.before.dex
        rw [pflNow]
      · refine ⟨l', ?_, rfl, rfl, rfl, Nat.le_refl _⟩
        unfold positions at mem ⊢
        obtain ⟨has, active⟩ := List.mem_filter.mp mem
        obtain ⟨j, within, rfl⟩ := List.mem_map.mp has
        refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j, within, ?_⟩, active⟩
        by_cases claimed : j = call.index
        · have empty : positionIn (d.after.acctOrEmpty call.pfl.key).data j = noPosition := claimed ▸ taken
          rw [empty] at active
          exact absurd active (by decide)
        · exact (others j (List.mem_range.mp within) claimed).symm

/-! ### A portfolio's matcher, a new portfolio, and the two closes -/

open Percolator.Core.Audit.Cranks in
theorem newPfl_growth : GrowthOpStep IxOp.initPortfolio :=
  of_each (row IxOp.initPortfolio Impl.NewPortfolio.initEntry) fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, empty, -, -, only⟩ := init_effect call done
    refine of_keys [call.pfl.key] (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    obtain rfl := List.mem_singleton.mp m
    intro _ _ l' mem _
    unfold positions at mem
    obtain ⟨has, active⟩ := List.mem_filter.mp mem
    obtain ⟨j, within, rfl⟩ := List.mem_map.mp has
    have zero : positionIn (d.after.acctOrEmpty call.pfl.key).data j = noPosition :=
      empty j (List.mem_range.mp within)
    rw [zero] at active
    exact absurd active (by decide)

open Percolator.Core.Audit.OwnerOps in
theorem matcher_growth : GrowthOpStep IxOp.setPortfolioMatcher :=
  of_each (row IxOp.setPortfolioMatcher Impl.SetMatcher.setMatcherEntry) fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (matcher_onlyIf call done).2.2.2.2.2.1
    obtain ⟨now, places, -, -, only⟩ := matcher_effect call done
    refine of_keys [call.pfl.key] (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    obtain rfl := List.mem_singleton.mp m
    refine .places (dex := (portfolioAt call.c call.pfl.key).dex) ⟨old.2.1, old.2.2.1, old.2.2.2, rfl⟩ ?_
      fun j within => places j within
    change call.pfl.after.dex = call.pfl.before.dex
    rw [now]

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio_growth : GrowthOpStep IxOp.closeAccount :=
  of_each (row IxOp.closeAccount Impl.ClosePortfolio.closePortfolioEntry) fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨closed, paid, -, only⟩ := portfolio_closed call done
    refine of_keys [call.pfl.key, call.owner.key]
      (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    rcases List.mem_cons.mp m with first | m
    · rw [first]
      have size := (gone call done _ closed.2.1 closed.2.2).1
      exact .none (not_portfolio (.inr (.inl size)))
    · rw [List.mem_singleton.mp m]
      exact .same (congrArg (·.data) paid) (congrArg (·.owner) paid)

open Percolator.Core.Audit.OwnerOps in
theorem closeMarket_growth : GrowthOpStep IxOp.closeMarket :=
  of_each (row IxOp.closeMarket Impl.CloseMarket.closeMarketEntry) fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseMkt := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨closed, paid, -, only⟩ := market_closed call done
    refine of_keys [call.mkt.key, call.dest.key]
      (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    rcases List.mem_cons.mp m with first | m
    · rw [first]
      have size := (gone call done _ closed.2.1 closed.2.2).1
      exact .none (not_portfolio (.inr (.inl size)))
    · rw [List.mem_singleton.mp m]
      exact .same (congrArg (·.data) paid) (congrArg (·.owner) paid)

/-! ### Every row -/

/-- A new row of the table makes this fail until it has its own. -/
theorem growthOpSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, GrowthOpStep op := by
  intro op listed
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp listed
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals first
    | exact initDex_growth
    | exact createMarket_growth
    | exact price_growth
    | exact newPfl_growth
    | exact deposit_growth .portfolio (row IxOp.depositCollateral Impl.Deposit.collateralEntry)
    | exact withdraw_growth
    | exact deposit_growth .insurance (row IxOp.depositInsurance Impl.Deposit.insuranceEntry)
    | exact potPayout_growth .insurance (row IxOp.withdrawInsurance Impl.PotPayout.insuranceEntry)
    | exact refresh_growth
    | exact TradeSignedAttempts.laterRows.growth
    | exact liquidate_growth
    | exact clear_growth
    | exact windDown_growth
    | exact TakeoverAttempts.laterRows.growth
    | exact resolve_growth
    | exact claim_growth
    | exact closePortfolio_growth
    | exact claimReward_growth
    | exact matcher_growth
    | exact TradeWithMatcherAttempts.laterRows.growth
    | exact deposit_growth .buffer (row IxOp.depositBuffer Impl.Deposit.bufferEntry)
    | exact potPayout_growth .buffer (row IxOp.withdrawBuffer Impl.PotPayout.bufferEntry)
    | exact closeMarket_growth

/-- **Sentence 6 of the never page.** -/
theorem positionsGrowOnlyWithConsent : PositionsGrowOnlyWithConsent := by
  intro dep dex p c c' e next is grew
  obtain ⟨reached, -, one⟩ := next
  have ours : dep.progId ≠ Pubkey.zero := reached.2.1
  cases e with
  | other prog => exact growth_other ours one dex p is grew
  | ours metas sg data calls =>
    have entry : dep.entrypoint = Percolator.Core.program := reached.1
    obtain ⟨bounds, ran⟩ := one.ran
    rw [entry] at ran
    have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
    exact growthOpSteps _ listed dep c c' metas sg data calls reached (reached_numbered opsStep reached)
      (reached_sane opsStep reached).2 rfl one dex p is grew

end Percolator.Core.Proofs.Growth
