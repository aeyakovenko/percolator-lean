import Percolator.Core.Proofs.NeverBiggerStep
import Percolator.Core.Proofs.UnsignedPositions
import Percolator.Core.Proofs.NeverStep
import Percolator.Core.Proofs.MarketRows

/-!
# `NeverBiggerOpStep` for every operation but the two trades and the takeover

Their positions keep quantity and factor (`Unsigned.origin`), so what is left is that no side's factor grows.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.NeverBigger

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.PortfolioSane (factorOf holdersOf)

/-- No side of the market at `k` has a larger factor in `c'`. -/
def Low (c c' : Chain) (k : Pubkey) : Prop :=
  ∀ x, (factorOf (marketAt c' k) x).toNat ≤ (factorOf (marketAt c k) x).toNat

/-- The same, asked only of the sides that `p` still holds a position on. -/
def Factors (c c' : Chain) (p : Pubkey) : Prop := ∀ l' ∈ sided c' p,
  (factorOf (marketAt c' l'.market) l'.side).toNat ≤ (factorOf (marketAt c l'.market) l'.side).toNat

theorem smaller_of {c c' : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (origin : Unsigned.FromBefore c c' p) (factors : Factors c c' p) : Smaller c c' p := by
  intro l' mem
  obtain ⟨l, was, market, side, qty, factor⟩ := origin l' mem
  refine ⟨l, was, market, side, ?_⟩
  obtain ⟨has, open_⟩ := List.mem_filter.mp was
  have two : l'.side = SIDE_LONG ∨ l'.side = SIDE_SHORT :=
    side ▸ ((sane.2.1 p is).2.2.2 l has).2.2.2.1.resolve_left (of_decide_eq_true open_)
  have le := factors l' mem
  have scaled := Proofs.PortfolioSane.exact_scaled two (m := marketAt c l'.market) (m' := marketAt c' l'.market)
    (a := 1) (b := 1) (Nat.mul_le_mul_right 1 le) l'
  rw [Rat.natCast_ofNat, Rat.mul_one, Rat.mul_one] at scaled
  have eq : exactOn l'.side (marketAt c l'.market) l' = exactOn l.side (marketAt c l.market) l := by
    simp only [exactOn, sideFactor, market, side, qty, factor]
  exact eq ▸ scaled

/-- A position that `p` holds on a side says that its market counts a holder there. -/
theorem held {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    {l : Rec.Leg} (mem : l ∈ sided c p) : (holdersOf (marketAt c l.market) l.side).toNat ≠ 0 := by
  obtain ⟨has, open_⟩ := List.mem_filter.mp mem
  have leg := (sane.2.1 p is).2.2.2 l has
  have two := leg.2.2.2.1.resolve_left (of_decide_eq_true open_)
  have sum := sane.1 [p] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
    (fun x listed => (List.mem_singleton.mp listed) ▸ is) l.market leg.1
  have one : 1 ≤ heldIn c [p] l.market (holds l.side) := by
    simp only [heldIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    refine Nat.le_trans ?_ (Proofs.PortfolioMoney.le_sum (f := holds l.side) (List.mem_filter.mpr ⟨has, by simp⟩))
    simp [holds]
  unfold holdersOf
  rcases two with s | s
  · rw [s] at one ⊢
    rw [ite_eq_left rfl]
    exact Nat.ne_of_gt (Nat.le_trans one sum.1)
  · rw [s] at one ⊢
    rw [ite_eq_right (by decide)]
    exact Nat.ne_of_gt (Nat.le_trans one sum.2.1)

/-! ### The operations that lower no factor at all -/

private theorem Low.data {c c' : Chain} {k : Pubkey} (same : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    Low c c' k := fun x => by
  unfold marketAt
  rw [same]
  exact Nat.le_refl _

private theorem Low.record {c c' : Chain} {k : Pubkey}
    (long : (marketAt c' k).factorLong = (marketAt c k).factorLong)
    (short : (marketAt c' k).factorShort = (marketAt c k).factorShort) : Low c c' k := fun x => by
  unfold factorOf
  rw [long, short]
  exact Nat.le_refl _

/-- An account that the call leaves with the size of a market is committed as it is. -/
private theorem Low.after {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {k : Pubkey} (size : (d.after.acctOrEmpty k).data.size = Rec.Market.size.toNat) (low : Low d.c d.after k) :
    Low d.c d.committed k := fun x => by
  have eq := Pays.committed_after ok (k := k) (by rw [size]; decide)
  unfold marketAt
  rw [eq]
  exact low x

private theorem Low.same {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {pid dex k : Pubkey} (is : MarketOf d.c pid dex k) (same : d.after.acctOrEmpty k = d.c.acctOrEmpty k) :
    Low d.c d.committed k :=
  .after ok (same ▸ is.2.1) (.data (congrArg (·.data) same))

/-- The call writes only `keys`. -/
private theorem Low.keys {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {pid dex k : Pubkey} (is : MarketOf d.c pid dex k) (keys : List Pubkey)
    (out : k ∉ keys → d.after.acctOrEmpty k = d.c.acctOrEmpty k) (each : k ∈ keys → Low d.c d.committed k) :
    Low d.c d.committed k := by
  by_cases mine : k ∈ keys
  · exact each mine
  · exact .same ok is (out mine)

/-- A market is no account of another size. -/
private theorem not_sized {c : Chain} {pid dex k a : Pubkey} {P : Prop} (is : MarketOf c pid dex k) (same : k = a)
    {n : Nat} (size : (c.acctOrEmpty a).data.size = n) (other : n ≠ Rec.Market.size.toNat) : P :=
  absurd ((same ▸ size).symm.trans is.2.1) other

def FactorOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (dex : Pubkey) (c c' : Chain) metas sg data calls,
  dep.entrypoint = Percolator.Core.program → (∀ other, Sane c dep.progId other) → byteArrayRead data 0 = op →
  EntryStep dep c (.ours metas sg data calls) c' → ∀ p, PortfolioOf c dep.progId dex p → Factors c c' p

private theorem of_factors {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → (∀ x, Sane d.c d.pid x) → ∀ dex p, PortfolioOf d.c d.pid dex p →
      Factors d.c d.committed p) : FactorOpStep op := by
  intro dep dex c c' metas sg data calls entry sane byte step p is
  refine Pays.of_call routed (Q := fun b => Factors c b p) entry byte step (fun d ok pid same _ _ => ?_)
  have := each d ok (fun x => by rw [pid, same]; exact sane x) dex p (by rw [pid, same]; exact is)
  rwa [same] at this

/-- Every market of a DEX keeps its factors or lowers them. -/
def LowOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (c c' : Chain) metas sg data calls,
  dep.entrypoint = Percolator.Core.program → (∀ other, Sane c dep.progId other) → byteArrayRead data 0 = op →
  EntryStep dep c (.ours metas sg data calls) c' → ∀ dex k, MarketOf c dep.progId dex k → Low c c' k

private theorem of_low {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → (∀ x, Sane d.c d.pid x) → ∀ dex k, MarketOf d.c d.pid dex k →
      Low d.c d.committed k) : LowOpStep op := by
  intro dep c c' metas sg data calls entry sane byte step dex k is
  refine Pays.of_call routed (Q := fun b => Low c b k) entry byte step (fun d ok pid same _ _ => ?_)
  have := each d ok (fun x => by rw [pid, same]; exact sane x) dex k (by rw [pid, same]; exact is)
  rwa [same] at this

private theorem initDex_low : LowOpStep IxOp.initDex :=
  of_low Percolator.Core.itself fun d ok _ dex k is => by
    let call : Audit.InitDex.Call := { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm }
    have done : call.ok := ok
    rcases Proofs.InitDex.untouched call done k with same | ⟨before, -⟩
    · exact .same ok is same
    · exact absurd is.2.1 before.not_record.1

open Percolator.Core.Audit.CreateMarket in
private theorem createMarket_low : LowOpStep IxOp.createMarket :=
  of_low Percolator.Core.itself fun d ok _ dex k is => by
    let call : Audit.CreateMarket.Call := { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, isDex, -, unused, -⟩ := (Proofs.CreateMarket.works call).mp done
    obtain ⟨only, -⟩ := Proofs.CreateMarket.nothingElseChanges call done
    refine .keys ok is [call.dex.key, call.market.key] (fun out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact not_sized is rfl isDex.2.2.1 (by decide)
    · have zero : (0 : UInt32) = Rec.Market.marker := unused.2.2.2.symm.trans is.2.2.1
      exact absurd zero (by decide)

open Percolator.Core.Audit.Cranks in
private theorem price_low : LowOpStep IxOp.updateOracle :=
  of_low Percolator.Core.itself fun d ok _ dex k is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Price := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨_, -, now, -, record, only⟩ := price_written call done
    refine .keys ok is [call.mkt.key] (fun out => call.after_of_onlyChanges done only out) fun m => ?_
    obtain rfl := List.mem_singleton.mp m
    refine .after ok record.2.2.1 (.record ?_ ?_)
    · change call.mkt.after.factorLong = call.mkt.before.factorLong
      rw [now]
      rfl
    · change call.mkt.after.factorShort = call.mkt.before.factorShort
      rw [now]
      rfl

open Percolator.Core.Audit.Cranks in
private theorem newPfl_low : LowOpStep IxOp.initPortfolio :=
  of_low Percolator.Core.itself fun d ok _ dex k is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, -, -, -, unused⟩ := (init_works call).mp done
    obtain ⟨-, -, -, -, only⟩ := init_effect call done
    refine .keys ok is [call.pfl.key] (fun out => call.after_of_onlyChanges done only out) fun m => ?_
    obtain rfl := List.mem_singleton.mp m
    have zero : (0 : UInt32) = Rec.Market.marker := unused.symm.trans is.2.2.1
    exact absurd zero (by decide)

private theorem deposit_low (kind : Audit.PayIn.Goal) : LowOpStep kind.op :=
  of_low Percolator.Core.itself fun d ok _ dex k is => by
    let call : Audit.PayIn.Call kind := { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, takes, -⟩ := Audit.PayIn.onlyIf.1 kind call done
    obtain ⟨got, -, after, -⟩ := Audit.PayIn.goalGetsIt kind call done
    obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind call done
    have moves := Audit.PayIn.tokensArrive kind call done
    refine .keys ok is [call.goal.key, call.source.key, call.vault.key]
      (fun out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · cases kind with
      | portfolio => exact not_sized is rfl takes.1.2.2.1 (by decide)
      | crossMarginBuffer =>
        have gained : Rec.Market.readBytes call.goal.new.data = Audit.PayIn.intoBuffer
            (rolled (Rec.Market.readBytes call.goal.old.data) (hourOf call.c)) call.amount := got
        obtain ⟨_, _, _, _, only_⟩ :=
          Audit.PayIn.into_only (Rec.Market.readBytes call.goal.old.data) (hourOf call.c) call.amount
        have now := gained.trans only_
        exact .after ok after.1.2.2.1 (.record (congrArg (·.factorLong) now) (congrArg (·.factorShort) now))
      | bankruptcyBuffer =>
        have gained : marketAt call.after call.goal.key = { marketAt call.c call.goal.key with
            bankruptcyBuffer := (marketAt call.c call.goal.key).bankruptcyBuffer + call.amount } := got
        exact .after ok after.1.2.2.1
          (.record (congrArg (·.factorLong) gained) (congrArg (·.factorShort) gained))
    · exact not_sized is rfl moves.source.2.1 (by decide)
    · exact not_sized is rfl moves.destination.2.1 (by decide)

open Percolator.Core.Audit.Withdraw in
private theorem withdraw_low : LowOpStep IxOp.withdrawCollateral :=
  of_low Percolator.Core.itself fun d ok _ dex k is => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    have done : call.ok := ok
    have p := Proofs.Withdraw.did done
    refine .keys ok is [call.pfl.key, call.dest.key, call.vault.key]
      (fun out => call.after_of_onlyChanges done p.only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact not_sized is rfl p.isPortfolio.2.2.1 (by decide)
    · exact not_sized is rfl p.paid.destination.2.1 (by decide)
    · exact not_sized is rfl p.paid.source.2.1 (by decide)

open Percolator.Core.Audit.PotPayout in
private theorem potPayout_low (pot : Audit.PotPayout.Pot) : LowOpStep pot.op :=
  of_low Percolator.Core.itself fun d ok _ dex k is => by
    let call : Audit.PotPayout.Call pot :=
      { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm }
    have done : call.ok := ok
    obtain ⟨now, -, after⟩ := Audit.PotPayout.onlyThisPotPays pot call done
    obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot call done
    have moves := Audit.PotPayout.tokensArrive pot call done
    refine .keys ok is [call.mkt.key, call.dest.key, call.vault.key]
      (fun out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · have moved : marketAt call.after call.mkt.key = pot.take call.market call.amount := now
      obtain ⟨_, _, _, _, _, _, only_⟩ := Audit.PotPayout.take_only call
      have eq := moved.trans only_
      exact .after ok after.2.2.1 (.record (congrArg (·.factorLong) eq) (congrArg (·.factorShort) eq))
    · exact not_sized is rfl moves.destination.2.1 (by decide)
    · exact not_sized is rfl moves.source.2.1 (by decide)

open Percolator.Core.Audit.Cranks in
private theorem windDown_low : LowOpStep IxOp.startWindDown :=
  of_low Percolator.Core.itself fun d ok _ dex k is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨now, -, record, only⟩ := windDown_effect call done
    refine .keys ok is [call.mkt.key] (fun out => call.after_of_onlyChanges done only out) fun m => ?_
    obtain rfl := List.mem_singleton.mp m
    refine .after ok record.2.2.1 (.record ?_ ?_)
    · change call.mkt.after.factorLong = call.mkt.before.factorLong
      rw [now]
    · change call.mkt.after.factorShort = call.mkt.before.factorShort
      rw [now]

open Percolator.Core.Audit.Resolve in
private theorem resolve_low : LowOpStep IxOp.resolveMarket :=
  of_low Percolator.Core.itself fun d ok _ dex k is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨now, -, record, only⟩ := resolve_effect call done
    refine .keys ok is [call.mkt.key] (fun out => call.after_of_onlyChanges done only out) fun m => ?_
    obtain rfl := List.mem_singleton.mp m
    have kept : call.mkt.after.factorLong = call.mkt.before.factorLong ∧
        call.mkt.after.factorShort = call.mkt.before.factorShort := by
      rw [now]
      unfold settled handOn ResolveCall.resolved
      split <;> (try split) <;> exact ⟨rfl, rfl⟩
    exact .after ok record.2.2.1 (.record kept.1 kept.2)

open Percolator.Core.Audit.Resolve in
private theorem claim_low : LowOpStep IxOp.claimResolved :=
  of_low Percolator.Core.itself fun d ok _ dex k is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, oldP, -⟩ := claim_onlyIf call done
    obtain ⟨-, mktNow, -, -, -, -, mktRec, -, only⟩ := claim_effect call done
    refine .keys ok is [call.mkt.key, call.pfl.key] (fun out => call.after_of_onlyChanges done only out) fun m => ?_
    rcases List.mem_cons.mp m with first | m
    · rw [first]
      have kept : call.mkt.after.factorLong = call.mkt.before.factorLong ∧
          call.mkt.after.factorShort = call.mkt.before.factorShort := by
        rw [mktNow]
        unfold settled handOn ClaimCall.paid
        split <;> (try split) <;> exact ⟨rfl, rfl⟩
      exact .after ok mktRec.2.2.1 (.record kept.1 kept.2)
    · exact not_sized is (List.mem_singleton.mp m) oldP.2.2.1 (by decide)

open Percolator.Core.Audit.OwnerOps in
private theorem matcher_low : LowOpStep IxOp.setPortfolioMatcher :=
  of_low Percolator.Core.itself fun d ok _ dex k is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (matcher_onlyIf call done).2.2.2.2.2.1
    obtain ⟨-, -, -, -, only⟩ := matcher_effect call done
    refine .keys ok is [call.pfl.key] (fun out => call.after_of_onlyChanges done only out) fun m => ?_
    exact not_sized is (List.mem_singleton.mp m) old.2.2.1 (by decide)

open Percolator.Core.Audit.OwnerOps in
private theorem closePortfolio_low : LowOpStep IxOp.closeAccount :=
  of_low Percolator.Core.itself fun d ok _ dex k is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (portfolio_onlyIf call done).2.2.2.2.2.2.1
    obtain ⟨-, paid, -, only⟩ := portfolio_closed call done
    refine .keys ok is [call.pfl.key, call.owner.key]
      (fun out => call.after_of_onlyChanges done only out) fun m => ?_
    rcases List.mem_cons.mp m with first | m
    · exact not_sized is first old.2.2.1 (by decide)
    · have data : (d.after.acctOrEmpty k).data = (d.c.acctOrEmpty k).data := by
        rw [List.mem_singleton.mp m]
        exact congrArg (·.data) paid
      exact .after ok (data ▸ is.2.1) (.data data)

open Percolator.Core.Audit Percolator.Core.Audit.OwnerOps in
private theorem closeEmptied_low : LowOpStep IxOp.closeEmptied :=
  of_low Percolator.Core.itself fun d ok _ dex k is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed CloseEmptiedText.routes ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseEmptiedText.Call := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (CloseEmptiedText.onlyIf call done).2.2.2.2.2.1
    obtain ⟨-, paid, -, only⟩ := CloseEmptiedText.closed call done
    refine .keys ok is [call.pfl.key, call.taker.key]
      (fun out => call.after_of_onlyChanges done only out) fun m => ?_
    rcases List.mem_cons.mp m with first | m
    · exact not_sized is first old.2.2.1 (by decide)
    · have data : (d.after.acctOrEmpty k).data = (d.c.acctOrEmpty k).data := by
        rw [List.mem_singleton.mp m]
        exact congrArg (·.data) paid
      exact .after ok (data ▸ is.2.1) (.data data)

/-- The closed market is empty, so its factors read as zero. The SOL goes to an account that keeps its data. -/
private theorem closeMarket_low : LowOpStep IxOp.closeMarket :=
  of_low Percolator.Core.itself fun d ok sane dex k is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ :=
      d.ran_routed Audit.OwnerOps.routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Audit.OwnerOps.CloseMkt := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, at_, -⟩ := Audit.OwnerOps.market_onlyIf call done
    obtain ⟨closed, moved, total, only⟩ := Audit.OwnerOps.market_closed call done
    by_cases mine : k = call.mkt.key
    · have size : (d.committed.acctOrEmpty k).data.size = 0 := mine ▸ closed.2.1
      have empty : (d.committed.acctOrEmpty k).data = ByteArray.empty := ByteArray.size_eq_zero_iff.mp size
      have none : ∀ x, (factorOf (Rec.Market.readBytes ByteArray.empty) x).toNat = 0 := fun x => by
        unfold factorOf
        split <;> decide
      intro x
      unfold marketAt
      rw [empty, none]
      exact Nat.zero_le _
    refine Low.data ?_
    by_cases dest : k = call.dest.key
    · have was : MarketOf call.c call.pid call.mkt.before.dex call.mkt.key := ⟨at_.2.1, at_.2.2.1, at_.2.2.2, rfl⟩
      have lives : (d.c.acctOrEmpty call.mkt.key).lamports ≠ 0 := (sane _).2.2.2 _ (.inr (.inl was))
      have left : (d.after.acctOrEmpty call.dest.key).lamports ≠ 0 := fun none => by
        have sum : (d.after.acctOrEmpty call.dest.key).lamports.toNat =
            (d.c.acctOrEmpty call.dest.key).lamports.toNat + (d.c.acctOrEmpty call.mkt.key).lamports.toNat := total
        rw [none] at sum
        refine lives (UInt64.toNat_inj.mp ?_)
        change _ = 0
        change 0 = _ at sum
        omega
      have eq : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := dest ▸ d.after_survivor ok left
      have same : d.after.acctOrEmpty k =
          { d.c.acctOrEmpty k with lamports := (d.after.acctOrEmpty k).lamports } := dest ▸ moved
      rw [← eq, same]
    · have eq : d.committed.acctOrEmpty k = d.c.acctOrEmpty k := only k (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨mine, dest⟩)
      rw [eq]

/-! ### Clearing a dead position: a factor goes back to one only on a side without holders -/

private theorem of_held {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run) (trade : op ≠ IxOp.trade)
    (matched : op ≠ IxOp.tradeWithMatcher) (takeover : op ≠ IxOp.takeover)
    (each : ∀ (d : Attempt run op 0), d.ok → (∀ x, Sane d.c d.pid x) → ∀ dex p, PortfolioOf d.c d.pid dex p →
      ∀ l' ∈ sided d.committed p, ∀ l ∈ sided d.c p, l.market = l'.market → l.side = l'.side →
      (factorOf (marketAt d.committed l'.market) l'.side).toNat ≤
        (factorOf (marketAt d.c l'.market) l'.side).toNat) : FactorOpStep op := by
  intro dep dex c c' metas sg data calls entry sane byte step p is l' mem
  obtain ⟨l, was, market, side, -⟩ := Unsigned.origin dep dex p c c' metas sg data calls entry (sane dex) is step
    (byte ▸ trade) (byte ▸ matched) (byte ▸ takeover) l' mem
  refine Pays.of_call routed (Q := fun b => l' ∈ sided b p →
    (factorOf (marketAt b l'.market) l'.side).toNat ≤ (factorOf (marketAt c l'.market) l'.side).toNat)
    entry byte step (fun d ok pid same _ _ has => ?_) mem
  have := each d ok (fun x => by rw [pid, same]; exact sane x) dex p (by rw [pid, same]; exact is) l' has l
    (same ▸ was) market side
  rwa [same] at this

private theorem clear_factors : FactorOpStep IxOp.clearDeadLeg :=
  of_held Percolator.Core.itself (by decide) (by decide) (by decide)
      fun d ok sane dex p is l' has l was market side => by
    let r : Audit.ClearPosition.Call :=
      { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm }
    have happened : r.Happened := ⟨ok, sane _⟩
    have eq : ∀ k, d.committed.acctOrEmpty k = d.after.acctOrEmpty k := Proofs.ClearPosition.committed_same r ok
    have isM : MarketOf d.c d.pid dex l'.market :=
      market ▸ (((sane dex).2.1 p is).2.2.2 l (List.mem_filter.mp was).1).1
    have view : ∀ k, marketAt d.committed k = marketAt d.after k := fun k => by
      unfold marketAt
      rw [eq]
    rw [view]
    by_cases mine : l'.market = r.mkt.key
    rotate_left
    · have notP : l'.market ≠ r.pfl.key := fun e => by
        have size : (d.c.acctOrEmpty r.pfl.key).data.size = Rec.Portfolio.accountSize.toNat :=
          (Proofs.ClearPosition.onlyIf.1 r ok).2.2.2.2.1.2.2.1
        exact not_sized isM e size (by decide)
      have same : d.after.acctOrEmpty l'.market = d.c.acctOrEmpty l'.market := by
        rw [← eq]
        exact Proofs.ClearPosition.only r ok _ (by simp [mine, notP])
      unfold marketAt
      rw [same]
      exact Nat.le_refl _
    have saneAfter : Sane d.after d.pid dex := EveryDex.clear d ok sane dex
    have has' : l' ∈ sided d.after p := by
      unfold sided positions at has ⊢
      rwa [eq] at has
    have isAfter : PortfolioOf d.after d.pid dex p := by
      by_cases own : p = r.pfl.key
      · have isPfl := Proofs.ClearPosition.is_portfolio r ok
        have dexIs : r.dex = dex := (own ▸ is : PortfolioOf d.c d.pid dex r.pfl.key).2.2.2
        have := (Proofs.ClearPosition.closesOnePosition r happened).2.2.1
        exact own ▸ dexIs ▸ this
      · have notM : p ≠ r.mkt.key := fun e => by
          have size : (d.c.acctOrEmpty r.mkt.key).data.size = Rec.Market.size.toNat :=
            (Proofs.ClearPosition.onlyIf.1 r ok).2.2.2.1.2.2.1
          rw [← e, is.2.1] at size
          exact absurd size (by decide)
        have same : d.after.acctOrEmpty p = d.c.acctOrEmpty p := by
          rw [← eq]
          exact Proofs.ClearPosition.only r ok _ (by simp [notM, own])
        unfold PortfolioOf portfolioAt at is ⊢
        rwa [same]
    have holders := held saneAfter isAfter has'
    obtain ⟨i, x, n', f⟩ := Proofs.ClearPosition.facts r happened
    obtain ⟨-, -, hl, hs, fl, fs, -, -⟩ := Proofs.ClearPosition.others_keep f
    have shape : marketAt d.after l'.market = r.m' := by
      rw [mine]
      rfl
    have old : marketAt d.c l'.market = r.m := by
      rw [mine]
      rfl
    rw [shape] at holders ⊢
    rw [old]
    refine Nat.le_of_eq ?_
    unfold holdersOf at holders
    unfold factorOf
    split
    · next long =>
      rw [ite_eq_left long, hl] at holders
      rw [fl, ite_eq_right holders]
    · next short =>
      rw [ite_eq_right short, hs] at holders
      rw [fs, ite_eq_right holders]

/-! ### The refresh and Op 12: a factor changes only by falling, or on a side without holders -/

private theorem portfolio_factors {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose)
    (ok : r.ok) (sane : ∀ x, Sane r.c r.pid x) (dex p : Pubkey) (is : PortfolioOf r.c r.pid dex p)
    (l' : Rec.Leg) (has : l' ∈ sided r.committed p) (l : Rec.Leg) (was : l ∈ sided r.c p)
    (market : l.market = l'.market) (side : l.side = l'.side) :
    (factorOf (marketAt r.committed l'.market) l'.side).toNat ≤
      (factorOf (marketAt r.c l'.market) l'.side).toNat := by
  have happ : r.Happened := ⟨ok, sane _⟩
  obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  have whole := Proofs.PortfolioRan.wholePortfolio r which happ
  have isP := whole.2.1
  have leg := ((sane dex).2.1 p is).2.2.2 l (List.mem_filter.mp was).1
  have isM : MarketOf r.c r.pid dex l'.market := market ▸ leg.1
  have two : l'.side = SIDE_LONG ∨ l'.side = SIDE_SHORT :=
    side ▸ leg.2.2.2.1.resolve_left (of_decide_eq_true (List.mem_filter.mp was).2)
  by_cases listed : l'.market ∈ r.markets.map (·.key)
  rotate_left
  · have notP : l'.market ≠ r.portfolio.key := fun e => not_sized isM e isP.2.1 (by decide)
    have same : r.after.acctOrEmpty l'.market = r.c.acctOrEmpty l'.market :=
      r.after_of_onlyChanges ok only fun m => (List.mem_cons.mp m).elim notP listed
    have low : Low r.c r.committed l'.market := .same ok isM same
    exact low _
  obtain ⟨x, inside, at_⟩ := List.mem_map.mp (whole.2.2.1.mem_iff.mp listed)
  have isX : MarketOf r.c r.pid r.dex.key x.market := ((happ.2.2.1 _ isP).2.2.2 x inside).1
  have dexIs : r.dex.key = dex := by
    rw [at_] at isX
    exact isX.2.2.2.symm.trans isM.2.2.2
  have now := (Proofs.PortfolioSane.market_iff which happ x.market).mpr isX
  have size : (r.after.acctOrEmpty l'.market).data.size = Rec.Market.size.toNat := at_ ▸ now.2.1
  have view : marketAt r.committed l'.market = marketAt r.after l'.market := by
    unfold marketAt
    rw [Pays.committed_after ok (k := l'.market) (by rw [size]; decide)]
  rw [view]
  by_cases goes : r.Goes x
  rotate_left
  · have unbroke : ¬ r.Broke x := fun broke => goes (.inl ⟨which.resolve_left fun refresh =>
      Proofs.PortfolioMoney.brokeIsRefused r refresh happ x inside broke, broke⟩)
    have money := ((Proofs.PortfolioThen.positionsStay r which happ).1 x inside unbroke fun s => goes (.inr s)).1
    unfold OnlyMoneyMoved at money
    have before : marketAt r.c x.market = r.m x := rfl
    refine Nat.le_of_eq ?_
    rw [← at_, before]
    change (factorOf (marketAt r.after x.market) l'.side).toNat = _
    rw [money]
    rfl
  have isAfter : PortfolioOf r.after r.pid dex p :=
    dexIs ▸ (Proofs.PortfolioSane.portfolio_iff which happ p).mpr (dexIs ▸ is)
  have hasAfter : l' ∈ sided r.after p := by
    unfold sided positions at has ⊢
    rwa [Pays.committed_after ok (k := p) (by rw [isAfter.2.1]; decide)] at has
  have saneAfter : Sane r.after r.pid dex := dexIs ▸ Proofs.PortfolioSane.sane_after which happ
  have holders := held saneAfter isAfter hasAfter
  have falls := (Proofs.PortfolioSane.sides_after which happ inside goes l'.side two).falls (at_ ▸ holders)
  have before : marketAt r.c x.market = r.m x := rfl
  rw [← at_, before]
  exact falls

private theorem refresh_factors : FactorOpStep IxOp.refreshLeg :=
  of_held Percolator.Core.itself (by decide) (by decide) (by decide)
      fun d ok sane dex p is l' has l was market side => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio_factors r (.inl rfl) ok sane dex p is l' has l was market side

private theorem liquidate_factors : FactorOpStep IxOp.liquidate :=
  of_held Percolator.Core.itself (by decide) (by decide) (by decide)
      fun d ok sane dex p is l' has l was market side => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio_factors r (.inr rfl) ok sane dex p is l' has l was market side

/-! ### All of them -/

private theorem factors_of_low {op : UInt8} (low : LowOpStep op) (trade : op ≠ IxOp.trade)
    (matched : op ≠ IxOp.tradeWithMatcher) (takeover : op ≠ IxOp.takeover) : FactorOpStep op := by
  intro dep dex c c' metas sg data calls entry sane byte step p is l' mem
  obtain ⟨l, was, market, -⟩ := Unsigned.origin dep dex p c c' metas sg data calls entry (sane dex) is step
    (byte ▸ trade) (byte ▸ matched) (byte ▸ takeover) l' mem
  exact low dep c c' metas sg data calls entry sane byte step dex l'.market
    (market ▸ (((sane dex).2.1 p is).2.2.2 l (List.mem_filter.mp was).1).1) l'.side

private theorem row {op : UInt8} (factors : FactorOpStep op) (trade : op ≠ IxOp.trade)
    (matched : op ≠ IxOp.tradeWithMatcher) (takeover : op ≠ IxOp.takeover) : NeverBiggerOpStep op := by
  intro dep dex p c c' metas sg data calls entry sane _ _ byte step is
  exact smaller_of (sane dex) is
    (Unsigned.origin dep dex p c c' metas sg data calls entry (sane dex) is step (byte ▸ trade) (byte ▸ matched)
      (byte ▸ takeover))
    (factors dep dex c c' metas sg data calls entry sane byte step p is)

private theorem quiet {op : UInt8} (low : LowOpStep op) (trade : op ≠ IxOp.trade := by decide)
    (matched : op ≠ IxOp.tradeWithMatcher := by decide) (takeover : op ≠ IxOp.takeover := by decide) :
    NeverBiggerOpStep op :=
  row (factors_of_low low trade matched takeover) trade matched takeover

/-- Every row of the table but the two trades and the takeover. A new row makes this fail until it has its proof. -/
theorem others : ∀ byte ∈ Percolator.Core.rows.map Prod.fst,
    byte ∉ [IxOp.trade, IxOp.tradeWithMatcher, IxOp.takeover] → NeverBiggerOpStep byte := by
  intro byte listed op
  simp only [Percolator.Core.rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact quiet initDex_low
    | exact quiet createMarket_low
    | exact quiet price_low
    | exact quiet newPfl_low
    | exact quiet (deposit_low .portfolio)
    | exact quiet (deposit_low .crossMarginBuffer)
    | exact quiet (deposit_low .bankruptcyBuffer)
    | exact quiet withdraw_low
    | exact quiet (potPayout_low .crossMarginBuffer)
    | exact quiet (potPayout_low .reward)
    | exact quiet (potPayout_low .bankruptcyBuffer)
    | exact row refresh_factors (by decide) (by decide) (by decide)
    | exact row liquidate_factors (by decide) (by decide) (by decide)
    | exact row clear_factors (by decide) (by decide) (by decide)
    | exact quiet windDown_low
    | exact quiet resolve_low
    | exact quiet claim_low
    | exact quiet closePortfolio_low
    | exact quiet closeEmptied_low
    | exact quiet matcher_low
    | exact quiet closeMarket_low
    | exact absurd (by simp only [List.mem_cons, true_or, or_true]) op

end Percolator.Core.Proofs.NeverBigger
