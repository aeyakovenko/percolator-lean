import Percolator.Core.Proofs.BufferStep
import Percolator.Core.Proofs.InsurersRows
import Percolator.Core.Proofs.RowsShown

/-! # `BufferOpStep` for every row of the table, and 4a of the headline page -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Buffer

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions

/-- The row of the table for `IxOp.op`. -/
local macro "row " op:ident e:term : term =>
  `(Percolator.Core.routes (by simp [Percolator.Core.rows] : ($op, $e) ∈ Percolator.Core.rows))

private theorem no_market {c : Chain} {pid dex k : Pubkey} {P : Prop} (is : MarketOf c pid dex k) {n : Nat}
    (size : (c.acctOrEmpty k).data.size = n) (other : n ≠ Rec.Market.size.toNat) : P :=
  absurd (size.symm.trans is.2.1) other

/-! ### Rows that leave the buffer of the market they write -/

open Percolator.Core.Audit.Cranks in
theorem price : BufferOpStep IxOp.updateOracle :=
  of_handler (row IxOp.updateOracle Impl.NewPrice.priceEntry) fun d ok dex k sane is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Price := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨now, -, -, only⟩ := price_effect call done
    refine .of_keys (d := d) [call.mkt.key] only fun m => ?_
    obtain rfl := List.mem_singleton.mp m
    have eq : marketAt d.after call.mkt.key = call.mkt.after := rfl
    have before : marketAt d.c call.mkt.key = call.mkt.before := rfl
    refine .committed ok (.of_le (Nat.le_of_eq ?_))
    rw [eq, before, now]

open Percolator.Core.Audit.Cranks in
theorem windDown : BufferOpStep IxOp.startWindDown :=
  of_handler (row IxOp.startWindDown Impl.StartWindDown.windDownEntry) fun d ok dex k sane is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨now, -, -, only⟩ := windDown_effect call done
    refine .of_keys (d := d) [call.mkt.key] only fun m => ?_
    obtain rfl := List.mem_singleton.mp m
    have eq : marketAt d.after call.mkt.key = call.mkt.after := rfl
    have before : marketAt d.c call.mkt.key = call.mkt.before := rfl
    refine .committed ok (.of_le (Nat.le_of_eq ?_))
    rw [eq, before, now]

/-! ### Resolving and claiming: a buffer without a key goes home, one with a key stays -/

open Percolator.Core.Audit.Resolve in
/-- What `settled` does to a resolved market: the status stays, and so does a buffer with a key. -/
private theorem settled_buffer (m : Rec.Market) (resolved : m.status = STATUS_RESOLVED) :
    (settled m).status = STATUS_RESOLVED ∧ (m.bufferAuth ≠ Pubkey.zero → (settled m).buffer = m.buffer) := by
  unfold settled handOn looseToInsurance looseBuffer
  refine ⟨?_, fun key => ?_⟩
  · split
    · split <;> exact resolved
    · exact resolved
  · rw [ite_eq_right key]
    split
    · split <;> exact UInt64.sub_zero _
    · rfl

open Percolator.Core.Audit.Resolve in
private theorem of_settled {c c' : Chain} {pid dex k : Pubkey} {metas : List TxAccMeta} {m : Rec.Market}
    (now : marketAt c' k = settled m) (resolved : m.status = STATUS_RESOLVED)
    (buffer : m.buffer = (marketAt c k).buffer) (auth : m.bufferAuth = (marketAt c k).bufferAuth) :
    Falls c c' pid dex k metas := by
  have s := settled_buffer m resolved
  by_cases noKey : (marketAt c k).bufferAuth = Pubkey.zero
  · exact .home (now ▸ s.1) noKey
  · refine .of_le (Nat.le_of_eq ?_)
    rw [now, s.2 (auth ▸ noKey), buffer]

open Percolator.Core.Audit.Resolve in
theorem resolve : BufferOpStep IxOp.resolveMarket :=
  of_handler (row IxOp.resolveMarket Impl.Resolve.resolveEntry) fun d ok dex k sane is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨now, -, -, only⟩ := resolve_effect call done
    refine .of_keys (d := d) [call.mkt.key] only fun m => ?_
    obtain rfl := List.mem_singleton.mp m
    have eq : marketAt d.after call.mkt.key = settled call.resolved := now
    exact .committed ok (of_settled eq rfl rfl rfl)

open Percolator.Core.Audit.Resolve in
theorem claim : BufferOpStep IxOp.claimResolved :=
  of_handler (row IxOp.claimResolved Impl.Claim.claimEntry) fun d ok dex k sane is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, oldP, -, resolved, -⟩ := claim_onlyIf call done
    obtain ⟨-, now, -, -, -, -, -, -, only⟩ := claim_effect call done
    refine .of_keys (d := d) [call.mkt.key, call.pfl.key] only fun m => ?_
    rcases List.mem_cons.mp m with first | m
    · rw [first]
      have eq : marketAt d.after call.mkt.key = settled call.paid := now
      exact .committed ok (of_settled eq resolved rfl rfl)
    · rw [List.mem_singleton.mp m] at is
      exact no_market is oldP.2.2.1 (by decide)

/-! ### Calls about portfolios only -/

open Percolator.Core.Audit.Cranks in
theorem newPfl : BufferOpStep IxOp.initPortfolio :=
  of_handler (row IxOp.initPortfolio Impl.NewPortfolio.initEntry) fun d ok dex k sane is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, -, -, -, unused⟩ := (init_works call).mp done
    obtain ⟨-, -, -, -, only⟩ := init_effect call done
    refine .of_keys (d := d) [call.pfl.key] only fun m => ?_
    obtain rfl := List.mem_singleton.mp m
    have zero : (0 : UInt32) = Rec.Market.marker := unused.symm.trans is.2.2.1
    exact absurd zero (by decide)

open Percolator.Core.Audit.OwnerOps in
theorem matcher : BufferOpStep IxOp.setPortfolioMatcher :=
  of_handler (row IxOp.setPortfolioMatcher Impl.SetMatcher.setMatcherEntry) fun d ok dex k sane is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (matcher_onlyIf call done).2.2.2.2.2.1
    obtain ⟨-, -, -, -, only⟩ := matcher_effect call done
    refine .of_keys (d := d) [call.pfl.key] only fun m => ?_
    obtain rfl := List.mem_singleton.mp m
    exact no_market is old.2.2.1 (by decide)

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio : BufferOpStep IxOp.closeAccount :=
  of_handler (row IxOp.closeAccount Impl.ClosePortfolio.closePortfolioEntry) fun d ok dex k sane is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (portfolio_onlyIf call done).2.2.2.2.2.2.1
    obtain ⟨-, paid, -, only⟩ := portfolio_closed call done
    refine .of_keys (d := d) [call.pfl.key, call.owner.key] only fun m => ?_
    rcases List.mem_cons.mp m with first | m
    · rw [first] at is
      exact no_market is old.2.2.1 (by decide)
    · rw [List.mem_singleton.mp m]
      exact .committed ok (.data (congrArg (·.data) paid))

/-! ### Payments -/

theorem deposit (kind : Audit.PayIn.Goal) (routed : Attempt.Routes Percolator.Core.program kind.op kind.entry) :
    BufferOpStep kind.op :=
  of_handler routed fun d ok dex k sane is _ => by
    let call : Audit.PayIn.Call kind := { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm }
    have done : call.ok := ok
    have allowed := Audit.PayIn.onlyIf.1 kind call done
    obtain ⟨-, -, -, -, -, -, -, takes, -, -, -, -, -, -, -, fits⟩ := allowed
    obtain ⟨got, -, -, -⟩ := Audit.PayIn.goalGetsIt kind call done
    obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind call done
    obtain ⟨-, -, -, moves⟩ := Audit.PayIn.tokensArrive kind call done
    refine .of_keys (d := d) [call.goal.key, call.source.key, call.vault.key] only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with first | rfl | rfl
    · rw [first] at is ⊢
      cases kind with
      | portfolio => exact no_market is takes.1.2.2.1 (by decide)
      | insurance =>
        have gained : marketAt d.after call.goal.key = { marketAt d.c call.goal.key with
            insurance := (marketAt d.c call.goal.key).insurance + call.amount } := got
        exact .committed ok (.of_le (by rw [gained]; exact Nat.le_refl _))
      | buffer =>
        have gained : marketAt d.after call.goal.key = { marketAt d.c call.goal.key with
            buffer := (marketAt d.c call.goal.key).buffer + call.amount } := got
        have room : (marketAt d.c call.goal.key).buffer.toNat + call.amount.toNat < 2 ^ 64 := fits
        refine .committed ok (.of_le ?_)
        rw [gained]
        dsimp only
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt room]
        omega
    · exact no_market is moves.source.2.1 (by decide)
    · exact no_market is moves.destination.2.1 (by decide)

theorem withdraw : BufferOpStep IxOp.withdrawCollateral :=
  of_handler (row IxOp.withdrawCollateral Impl.Withdraw.withdrawEntry) fun d ok dex k sane is _ => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    have p := Proofs.Withdraw.did (d := call) ok
    refine .of_keys (d := d) [call.pfl.key, call.dest.key, call.vault.key] p.only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact no_market is p.isPortfolio.2.2.1 (by decide)
    · exact no_market is p.paid.destination.2.1 (by decide)
    · exact no_market is p.paid.source.2.1 (by decide)

open Percolator.Core.Audit.PotPayout in
/-- Only the buffer's key takes from a buffer. -/
theorem potPayout (pot : Audit.PotPayout.Pot) (routed : Attempt.Routes Percolator.Core.program pot.op pot.entry) :
    BufferOpStep pot.op :=
  of_handler routed fun d ok dex k sane is unsigned => by
    let call : Audit.PotPayout.Call pot :=
      { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, -, -, key, signed, -⟩ := Audit.PotPayout.onlyIf.1 pot call done
    obtain ⟨moneyAfter, -, after⟩ := Audit.PotPayout.onlyThisPotPays pot call done
    obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot call done
    have moves := (Audit.PotPayout.tokensArrive pot call done).2.2
    refine .of_keys (d := d) [call.mkt.key, call.dest.key, call.vault.key] only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with first | rfl | rfl
    · rw [first] at unsigned ⊢
      cases pot with
      | insurance =>
        have now : marketAt d.after call.mkt.key = call.mkt.after := rfl
        have before : marketAt d.c call.mkt.key = call.mkt.before := rfl
        refine .committed ok (.of_le (Nat.le_of_eq ?_))
        rw [now, before, moneyAfter]
        rfl
      | buffer =>
        have named : (marketAt d.c call.mkt.key).bufferAuth = call.auth.key := key
        exact absurd (named ▸ signed) unsigned
    · exact no_market is moves.destination.2.1 (by decide)
    · exact no_market is moves.source.2.1 (by decide)

theorem claimReward : BufferOpStep IxOp.claimReward :=
  of_handler (row IxOp.claimReward Impl.ClaimReward.claimEntry) fun d ok dex k sane is _ => by
    let call : Audit.ClaimReward.Call := { d with enough := Nat.le_of_eq (Audit.ClaimReward.exactCount d ok).symm }
    have done : call.ok := ok
    obtain ⟨moneyAfter, -, after⟩ := Audit.ClaimReward.onlyTheRewardPays call done
    obtain ⟨only, -⟩ := Audit.ClaimReward.nothingElseChanges call done
    have moves := (Audit.ClaimReward.tokensArrive call done).2.2
    refine .of_keys (d := d) [call.mkt.key, call.dest.key, call.vault.key] only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with first | rfl | rfl
    · rw [first]
      have now : marketAt d.after call.mkt.key = call.mkt.after := rfl
      have before : marketAt d.c call.mkt.key = call.mkt.before := rfl
      refine .committed ok (.of_le (Nat.le_of_eq ?_))
      rw [now, before, moneyAfter]
    · exact no_market is moves.destination.2.1 (by decide)
    · exact no_market is moves.source.2.1 (by decide)

/-! ### Rows that touch no market -/

theorem initDex : BufferOpStep IxOp.initDex :=
  of_handler (row IxOp.initDex Impl.initDexEntry) fun d ok dex k sane is _ => by
    let call : Audit.InitDex.Call := { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm }
    rcases Proofs.InitDex.untouched call ok k with same | ⟨before, -⟩
    · exact .committed ok (.data (congrArg (·.data) same))
    · exact absurd is.2.1 before.not_record.1

open Percolator.Core.Audit.CreateMarket in
theorem createMarket : BufferOpStep IxOp.createMarket :=
  of_handler (row IxOp.createMarket Impl.CreateMarket.createEntry) fun d ok dex k sane is _ => by
    let call : Audit.CreateMarket.Call :=
      { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm }
    obtain ⟨-, -, -, -, -, -, isDex, -, unused, -⟩ := (Proofs.CreateMarket.works call).mp ok
    obtain ⟨only, -⟩ := Proofs.CreateMarket.nothingElseChanges call ok
    refine .of_keys (d := d) [call.dex.key, call.market.key] only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact no_market is isDex.2.2.1 (by decide)
    · exact absurd (unused.2.2.2.symm.trans is.2.2.1) (by decide)

open Percolator.Core.Audit.OwnerOps in
/-- Only a market with an empty buffer closes. -/
theorem closeMarket : BufferOpStep IxOp.closeMarket :=
  of_handler (row IxOp.closeMarket Impl.CloseMarket.closeMarketEntry) fun d ok dex k sane is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseMkt := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, buf, -⟩ := market_onlyIf call done
    obtain ⟨-, paid, -, only⟩ := market_closed call done
    refine .of_keys (d := d) [call.mkt.key, call.dest.key] only fun m => ?_
    rcases List.mem_cons.mp m with first | m
    · rw [first]
      have b : (marketAt d.c call.mkt.key).buffer = 0 := buf
      exact .of_le (by rw [b]; exact Nat.zero_le _)
    · rw [List.mem_singleton.mp m]
      exact .committed ok (.data (congrArg (·.data) paid))

/-! ### The refresh and mode 0 -/

theorem refresh : BufferOpStep IxOp.refreshLeg :=
  of_handler (row IxOp.refreshLeg Impl.PortfolioProgram.refresh.entry) fun d ok dex k sane is _ => by
    obtain ⟨r, fine, c, pid, metas, sg, committed⟩ := PortfolioCalls.refresh d ok
    rw [← c, ← pid] at sane is
    rw [← c, ← pid, ← metas, ← committed]
    exact portfolio r (.inl rfl) fine sane is

theorem liquidate : BufferOpStep IxOp.liquidate :=
  of_handler (row IxOp.liquidate Impl.PortfolioProgram.closeBroken.entry) fun d ok dex k sane is _ => by
    obtain ⟨r, fine, c, pid, metas, sg, committed, close⟩ := PortfolioCalls.close d ok
    rw [← c, ← pid] at sane is
    rw [← c, ← pid, ← metas, ← committed]
    exact portfolio r (.inr close) fine sane is

/-! ### Clearing a dead position -/

/-- It writes the sides of the market and the count of positions, not its money. -/
theorem clear : BufferOpStep IxOp.clearDeadLeg :=
  of_handler (row IxOp.clearDeadLeg Impl.ClearPosition.clearEntry) fun d ok dex k sane is _ => by
    have ran := d.ran ok
    have allowed := Proofs.ClearPosition.ok_of_ran d.fits ran
    obtain ⟨mkt, pfl, shape, -, ⟨_, isPfl⟩, -⟩ :=
      (Proofs.ClearPosition.refusedChangesNothing d.c d.pid d.metas d.sg d.ix d.fits).2 allowed
    obtain ⟨mkt', pfl', x, j, new, ms, -, -, -, -, -, -, -, wrote⟩ := Proofs.ClearPosition.did d.fits ran
    obtain ⟨rfl, rfl⟩ : mkt = mkt' ∧ pfl = pfl' := by simpa using shape.symm.trans ms
    refine .of_keys (d := d) [mkt.key, pfl.key] (fun q out => wrote.others q out (by simp)) fun m => ?_
    rcases List.mem_cons.mp m with rfl | m
    · have long : (d.c.acctOrEmpty mkt.key).data.size = 424 := is.2.1
      cases get : d.c.accts mkt.key with
      | none =>
        simp only [Chain.acctOrEmpty, get] at long
        exact absurd (show (0 : Nat) = 424 from long) (by decide)
      | some a =>
        have before : d.c.acctOrEmpty mkt.key = a := by simp only [Chain.acctOrEmpty, get]
        have written := wrote.written _ List.mem_cons_self (by simp) a get
        rw [TypedRecord.afterWrites_eq] at written
        have after : (d.committed.acctOrEmpty mkt.key).data =
            DslLifecycle.applyWordsBytes a.data (Proofs.ClearPosition.marketPuts new).words := by
          simp only [Chain.acctOrEmpty, written]
        rw [before] at long
        have now : marketAt d.committed mkt.key = { marketAt d.c mkt.key with
            oiLong := new.oiLong, oiShort := new.oiShort, rawBasisLong := new.rawLong,
            rawBasisShort := new.rawShort, activeLegs := new.activeLegs } := by
          unfold marketAt
          rw [after, before, Proofs.ClearPosition.marketPuts, Rec.Market.readBytes_set _ _ (by omega)]
          rfl
        exact .of_le (by rw [now]; exact Nat.le_refl _)
    · rw [List.mem_singleton.mp m] at is
      exact no_market is isPfl.2.1 (by decide)

/-! ### Trades and the takeover -/

open TradeAttempts in
/-- **Ops 11 and 23.** -/
theorem trades {op : UInt8} {run : Ptr → SolanaM Unit} (routed : Attempt.Routes Percolator.Core.program op run)
    (shows : ∀ d : Attempt run op 0, d.ok → Trades d) : BufferOpStep op :=
  of_handler routed fun d ok dex k sane is _ => by
    obtain ⟨home, others, there⟩ := shows d ok
    refine .committed ok ?_
    by_cases here : dex = home
    · subst here
      obtain ⟨t, matcher, tdex, done⟩ := there sane
      rw [← done.before, ← done.after, ← done.pid]
      exact trade done.done (by rwa [done.before, done.pid, tdex])
    · exact .data (by rw [others dex k here (.inl is)])

open TradeAttempts in
/-- **Op 15.** -/
theorem takeovers {op : UInt8} {run : Ptr → SolanaM Unit} (routed : Attempt.Routes Percolator.Core.program op run)
    (shows : ∀ d : Attempt run op 0, d.ok → Takes d) : BufferOpStep op :=
  of_handler routed fun d ok dex k sane is _ => by
    obtain ⟨home, others, there⟩ := shows d ok
    refine .committed ok ?_
    by_cases here : dex = home
    · subst here
      obtain ⟨h, hdex, done⟩ := there sane
      rw [← done.before, ← done.after, ← done.pid]
      exact takeover done.done (by rwa [done.before, done.pid, hdex])
    · exact .data (by rw [others dex k here (.inl is)])

/-! ### Every row -/

/-- A new row of the table makes this fail until it has its own. -/
theorem bufferOpStep_all (shown : RowsShown) : ∀ op ∈ Percolator.Core.rows.map Prod.fst, BufferOpStep op := by
  intro op listed
  simp only [Percolator.Core.rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact trades (row IxOp.trade Impl.Trade.entry) shown.trade
    | exact takeovers (row IxOp.takeover Impl.TakeoverProgram.entry) shown.takeover
    | exact trades (row IxOp.tradeWithMatcher Impl.TradeWithMatcher.entry) shown.withMatcher
    | exact initDex
    | exact createMarket
    | exact price
    | exact newPfl
    | exact deposit .portfolio (row IxOp.depositCollateral Impl.Deposit.collateralEntry)
    | exact withdraw
    | exact deposit .insurance (row IxOp.depositInsurance Impl.Deposit.insuranceEntry)
    | exact potPayout .insurance (row IxOp.withdrawInsurance Impl.PotPayout.insuranceEntry)
    | exact refresh
    | exact liquidate
    | exact clear
    | exact windDown
    | exact resolve
    | exact claim
    | exact closePortfolio
    | exact claimReward
    | exact matcher
    | exact deposit .buffer (row IxOp.depositBuffer Impl.Deposit.bufferEntry)
    | exact potPayout .buffer (row IxOp.withdrawBuffer Impl.PotPayout.bufferEntry)
    | exact closeMarket

/-- **4a of the headline page**, for the table as it is. -/
theorem bufferPaysOnlyPriceRisk_holds (shown : RowsShown) : Audit.Headline.BufferPaysOnlyPriceRisk :=
  bufferPaysOnlyPriceRisk (bufferOpStep_all shown)

end Percolator.Core.Proofs.Buffer

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Buffer."
