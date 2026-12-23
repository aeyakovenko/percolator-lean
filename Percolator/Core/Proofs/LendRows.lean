import Percolator.Core.Proofs.MarketRows
import Percolator.Core.Proofs.CoveredStays
import Percolator.Core.Proofs.PaysStep

/-!
# Never 7 and 8, for every row of the table: a market lends only up to its limit, and its prices move only in Op 4

Only the refresh and mode 0 lend: they pay a gain only when the market's funds, which count no more of the insurance
than the limit leaves, cover all gains. Every other row leaves what is lent or repays it. Only the price row changes
the price, its slot or an index (`PricesStay`). A new row makes `lendSteps` fail until it has its own.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lend

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.Never

/-- The row of the table for `IxOp.op`. -/
local macro "row " op:ident e:term : term =>
  `(Percolator.Core.routes (by simp [Percolator.Core.rows] : ($op, $e) ∈ Percolator.Core.rows))

/-- What a market has lent. -/
def lent (c : Chain) (k : Pubkey) : Nat := (marketNow c k).insFronted.toNat
def limitOf (m : Rec.Market) : Nat :=
  min (m.insurance.toNat + m.insFronted.toNat) Positions.most * m.maxFrontBps.toNat / BPS_DEN.toNat
/-- What is lent did not grow, or is within the limit. -/
def Lends (c c' : Chain) (k : Pubkey) : Prop := lent c k < lent c' k → lent c' k ≤ limitOf (marketNow c' k)

/-- The price, its slot and both indices are the same. -/
def SamePrices (m m' : Rec.Market) : Prop :=
  m'.markPrice = m.markPrice ∧ m'.lastOracleSlot = m.lastOracleSlot ∧ m'.kLong = m.kLong ∧ m'.kShort = m.kShort
/-- A market that is still there has the same prices. -/
def PricesStay (c c' : Chain) (k : Pubkey) : Prop :=
  (c'.acctOrEmpty k).data.size = Rec.Market.size.toNat → SamePrices (marketNow c k) (marketNow c' k)
def Within (c c' : Chain) (k : Pubkey) : Prop := Lends c c' k ∧ PricesStay c c' k
/-- What only a price update may do. -/
def Signed (op : UInt8) (sg : List Pubkey) (m : Rec.Market) : Prop :=
  op = IxOp.updateOracle ∧ m.oracleAuth ∈ sg ∧ m.status = STATUS_ACTIVE

/-- What one attempt shows about every market. -/
def Keeps {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) : Prop :=
  (∀ dex, Sane d.c d.pid dex) → ∀ dex k, MarketOf d.c d.pid dex k →
    Within d.c d.after k ∨ (Lends d.c d.after k ∧ Signed op d.sg (marketNow d.c k))

def LendStep (op : UInt8) : Prop := ∃ run : Ptr → SolanaM Unit,
  Attempt.Routes Percolator.Core.program op run ∧ ∀ d : Attempt run op 0, d.ok → Keeps d

theorem Lends.le {c c' : Chain} {k : Pubkey} (le : lent c' k ≤ lent c k) : Lends c c' k :=
  fun grew => absurd grew (Nat.not_lt.mpr le)

theorem Within.data {c c' : Chain} {k : Pubkey} (same : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    Within c c' k := by
  have view : marketNow c' k = marketNow c k := by
    unfold marketNow
    rw [same]
  exact ⟨.le (Nat.le_of_eq (by unfold lent; rw [view])), fun _ => view ▸ ⟨rfl, rfl, rfl, rfl⟩⟩

theorem Within.account {c c' : Chain} {k : Pubkey} (same : c'.acctOrEmpty k = c.acctOrEmpty k) : Within c c' k :=
  .data (congrArg (·.data) same)

theorem of_keys {c c' : Chain} {k : Pubkey} (keys : List Pubkey)
    (rest : ∀ k ∉ keys, c'.acctOrEmpty k = c.acctOrEmpty k) (each : k ∈ keys → Within c c' k) : Within c c' k := by
  by_cases mine : k ∈ keys
  · exact each mine
  · exact .account (rest k mine)

/-- A market is no account of another size. -/
theorem not_size {c : Chain} {pid dex k x : Pubkey} {n : Nat} (was : MarketOf c pid dex k)
    (size : (c.acctOrEmpty x).data.size = n) (other : n ≠ Rec.Market.size.toNat) : k ≠ x := fun same =>
  other (size.symm.trans (same ▸ was.2.1))

private theorem sizes : (165 : Nat) ≠ Rec.Market.size.toNat ∧
    Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat ∧ Rec.Dex.size.toNat ≠ Rec.Market.size.toNat := by decide

theorem of_within {op : UInt8} {run : Ptr → SolanaM Unit} (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ d : Attempt run op 0, d.ok → (∀ dex, Sane d.c d.pid dex) → ∀ dex k, MarketOf d.c d.pid dex k →
      Within d.c d.after k) : LendStep op :=
  ⟨run, routed, fun d ok sane dex k is => .inl (each d ok sane dex k is)⟩

/-! ### Rows that change no market -/

theorem initDex_lend : LendStep IxOp.initDex :=
  of_within (row IxOp.initDex Impl.initDexEntry) fun d ok _ dex k is => by
    let call : Audit.InitDex.Call := { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm }
    have done : call.ok := ok
    rcases Proofs.InitDex.untouched call done k with same | ⟨before, -⟩
    · exact .account same
    · exact absurd is.2.1 before.not_record.1

open Percolator.Core.Audit.CreateMarket in
theorem createMarket_lend : LendStep IxOp.createMarket :=
  of_within (row IxOp.createMarket Impl.CreateMarket.createEntry) fun d ok _ dex k is => by
    let call : Audit.CreateMarket.Call := { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, isDex, -, blank, -⟩ := (Proofs.CreateMarket.works call).mp done
    obtain ⟨only, -⟩ := Proofs.CreateMarket.nothingElseChanges call done
    refine of_keys [call.dex.key, call.market.key] (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here
    · exact absurd here (not_size is isDex.2.2.1 sizes.2.2)
    · have marker := is.2.2.1
      rw [here] at marker
      have zero : (0 : UInt32) = Rec.Market.marker := blank.2.2.2.symm.trans marker
      exact absurd zero (by decide)

open Percolator.Core.Audit.Cranks in
theorem newPfl_lend : LendStep IxOp.initPortfolio :=
  of_within (row IxOp.initPortfolio Impl.NewPortfolio.initEntry) fun d ok _ dex k is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, -, -, size, -⟩ := (init_works call).mp done
    obtain ⟨-, -, -, -, only⟩ := init_effect call done
    refine of_keys [call.pfl.key] (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    exact absurd (List.mem_singleton.mp m) (not_size is size sizes.2.1)

open Percolator.Core.Audit.OwnerOps in
theorem matcher_lend : LendStep IxOp.setPortfolioMatcher :=
  of_within (row IxOp.setPortfolioMatcher Impl.SetMatcher.setMatcherEntry) fun d ok _ dex k is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (matcher_onlyIf call done).2.2.2.2.2.1
    obtain ⟨-, -, -, -, only⟩ := matcher_effect call done
    refine of_keys [call.pfl.key] (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    exact absurd (List.mem_singleton.mp m) (not_size is old.2.2.1 sizes.2.1)

open Percolator.Core.Audit.Withdraw in
theorem withdraw_lend : LendStep IxOp.withdrawCollateral :=
  of_within (row IxOp.withdrawCollateral Impl.Withdraw.withdrawEntry) fun d ok _ dex k is => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    have done : call.ok := ok
    have q := Proofs.Withdraw.did done
    refine of_keys [call.pfl.key, call.dest.key, call.vault.key]
      (fun x out => call.after_of_onlyChanges done q.only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here | here
    · exact absurd here (not_size is q.isPortfolio.2.2.1 sizes.2.1)
    · exact absurd here (not_size is q.paid.destination.2.1 sizes.1)
    · exact absurd here (not_size is q.paid.source.2.1 sizes.1)

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio_lend : LendStep IxOp.closeAccount :=
  of_within (row IxOp.closeAccount Impl.ClosePortfolio.closePortfolioEntry) fun d ok _ dex k is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (portfolio_onlyIf call done).2.2.2.2.2.2.1
    obtain ⟨-, paid, -, only⟩ := portfolio_closed call done
    refine of_keys [call.pfl.key, call.owner.key]
      (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    rcases List.mem_cons.mp m with here | m
    · exact absurd here (not_size is old.2.2.1 sizes.2.1)
    · rw [List.mem_singleton.mp m]
      exact .data (congrArg (·.data) paid)

/-! ### Rows that change one market -/

/-- The market's record afterwards lends no more. -/
theorem of_record {c c' : Chain} {k x : Pubkey} {a b : Rec.Market} (before : marketNow c x = a)
    (after : marketNow c' x = b) (le : b.insFronted.toNat ≤ a.insFronted.toNat) (prices : SamePrices a b)
    (here : k = x) : Within c c' k := by
  refine ⟨.le ?_, fun _ => ?_⟩
  · unfold lent
    rw [here, before, after]
    exact le
  · rw [here, before, after]
    exact prices

open Percolator.Core.Audit.Cranks in
theorem price_lend : LendStep IxOp.updateOracle :=
  ⟨_, row IxOp.updateOracle Impl.NewPrice.priceEntry, fun d ok _ dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Price := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, signs, -, active, key, -⟩ := (price_works call).mp done
    obtain ⟨now, -, -, only⟩ := price_effect call done
    by_cases here : k = call.mkt.key
    · refine .inr ⟨.le (Nat.le_of_eq ?_), rfl, ?_, ?_⟩
      · change (marketNow call.after k).insFronted.toNat = (marketNow call.c k).insFronted.toNat
        rw [here, show marketNow call.after call.mkt.key = call.mkt.after from rfl, now]
        rfl
      · change (marketNow call.c k).oracleAuth ∈ call.sg
        rw [here, show marketNow call.c call.mkt.key = call.mkt.before from rfl, key]
        exact signs
      · change (marketNow call.c k).status = STATUS_ACTIVE
        rw [here]
        exact active
    · exact .inl (.account (call.after_of_onlyChanges done only fun m => here (List.mem_singleton.mp m)))⟩

open Percolator.Core.Audit.Cranks in
theorem windDown_lend : LendStep IxOp.startWindDown :=
  of_within (row IxOp.startWindDown Impl.StartWindDown.windDownEntry) fun d ok _ dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨now, -, -, only⟩ := windDown_effect call done
    refine of_keys [call.mkt.key] (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    refine of_record (a := call.mkt.before) (b := call.mkt.after) rfl rfl ?_ ?_ (List.mem_singleton.mp m)
    · rw [now]
      exact Nat.le_refl _
    · rw [now]
      exact ⟨rfl, rfl, rfl, rfl⟩

open Percolator.Core.Audit.Resolve in
theorem settled_lent (m : Rec.Market) : (settled m).insFronted = m.insFronted ∧ SamePrices m (settled m) := by
  unfold settled Percolator.Core.Audit.Resolve.handOn
  split
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

open Percolator.Core.Audit.Resolve in
theorem resolve_lend : LendStep IxOp.resolveMarket :=
  of_within (row IxOp.resolveMarket Impl.Resolve.resolveEntry) fun d ok _ dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨now, -, -, only⟩ := resolve_effect call done
    refine of_keys [call.mkt.key] (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    refine of_record (a := call.mkt.before) (b := call.mkt.after) rfl rfl ?_ ?_ (List.mem_singleton.mp m)
    · rw [now, (settled_lent _).1]
      exact Nat.zero_le _
    · rw [now]
      exact (settled_lent call.resolved).2

open Percolator.Core.Audit.Resolve in
theorem claim_lend : LendStep IxOp.claimResolved :=
  of_within (row IxOp.claimResolved Impl.Claim.claimEntry) fun d ok _ dex k is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (claim_onlyIf call done).2.2.2.2.2.2.1
    obtain ⟨-, now, -, -, -, -, -, -, only⟩ := claim_effect call done
    refine of_keys [call.mkt.key, call.pfl.key] (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    rcases List.mem_cons.mp m with here | m
    · refine of_record (a := call.mkt.before) (b := call.mkt.after) rfl rfl ?_ ?_ here
      · rw [now, (settled_lent _).1]
        exact Nat.le_refl _
      · rw [now]
        exact (settled_lent call.paid).2
    · exact absurd (List.mem_singleton.mp m) (not_size is old.2.2.1 sizes.2.1)

theorem deposit_lend (kind : Audit.PayIn.Goal) (routed : Attempt.Routes Percolator.Core.program kind.op kind.entry) :
    LendStep kind.op :=
  of_within routed fun d ok _ dex k is => by
    let call : Audit.PayIn.Call kind := { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, takes, -⟩ := Audit.PayIn.onlyIf.1 kind call done
    obtain ⟨got, -⟩ := Audit.PayIn.goalGetsIt kind call done
    obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind call done
    obtain ⟨-, -, -, moves⟩ := Audit.PayIn.tokensArrive kind call done
    refine of_keys [call.goal.key, call.source.key, call.vault.key]
      (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here | here
    · cases kind with
      | portfolio => exact absurd here (not_size is takes.1.2.2.1 sizes.2.1)
      | insurance =>
        have gained : marketNow call.after call.goal.key = { marketNow call.c call.goal.key with
            insurance := (marketNow call.c call.goal.key).insurance + call.amount } := got
        exact of_record rfl gained (Nat.le_refl _) ⟨rfl, rfl, rfl, rfl⟩ here
      | buffer =>
        have gained : marketNow call.after call.goal.key = { marketNow call.c call.goal.key with
            buffer := (marketNow call.c call.goal.key).buffer + call.amount } := got
        exact of_record rfl gained (Nat.le_refl _) ⟨rfl, rfl, rfl, rfl⟩ here
    · exact absurd here (not_size is moves.source.2.1 sizes.1)
    · exact absurd here (not_size is moves.destination.2.1 sizes.1)

open Percolator.Core.Audit.PotPayout in
theorem potPayout_lend (pot : Audit.PotPayout.Pot)
    (routed : Attempt.Routes Percolator.Core.program pot.op pot.entry) : LendStep pot.op :=
  of_within routed fun d ok _ dex k is => by
    let call : Audit.PotPayout.Call pot :=
      { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm }
    have done : call.ok := ok
    obtain ⟨now, -⟩ := Audit.PotPayout.onlyThisPotPays pot call done
    obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot call done
    have moves := (Audit.PotPayout.tokensArrive pot call done).2.2
    refine of_keys [call.mkt.key, call.dest.key, call.vault.key]
      (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here | here
    · have moved : marketNow call.after call.mkt.key = pot.take (marketNow call.c call.mkt.key) call.amount := now
      refine of_record rfl moved ?_ ?_ here
      · cases pot <;> exact Nat.le_refl _
      · cases pot <;> exact ⟨rfl, rfl, rfl, rfl⟩
    · exact absurd here (not_size is moves.destination.2.1 sizes.1)
    · exact absurd here (not_size is moves.source.2.1 sizes.1)

open Percolator.Core.Audit.ClaimReward in
theorem claimReward_lend : LendStep IxOp.claimReward :=
  of_within (row IxOp.claimReward Impl.ClaimReward.claimEntry) fun d ok _ dex k is => by
    let call : Audit.ClaimReward.Call := { d with enough := Nat.le_of_eq (Audit.ClaimReward.exactCount d ok).symm }
    have done : call.ok := ok
    obtain ⟨now, -⟩ := Audit.ClaimReward.onlyTheRewardPays call done
    obtain ⟨only, -⟩ := Audit.ClaimReward.nothingElseChanges call done
    have moves := (Audit.ClaimReward.tokensArrive call done).2.2
    refine of_keys [call.mkt.key, call.dest.key, call.vault.key]
      (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here | here
    · refine of_record (a := marketNow call.c call.mkt.key) rfl (show marketNow call.after call.mkt.key = _ from now)
        (Nat.le_refl _) ⟨rfl, rfl, rfl, rfl⟩ here
    · exact absurd here (not_size is moves.destination.2.1 sizes.1)
    · exact absurd here (not_size is moves.source.2.1 sizes.1)

open Percolator.Core.Audit.OwnerOps in
theorem closeMarket_lend : LendStep IxOp.closeMarket :=
  of_within (row IxOp.closeMarket Impl.CloseMarket.closeMarketEntry) fun d ok _ dex k is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseMkt := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨closed, paid, -, only⟩ := market_closed call done
    refine of_keys [call.mkt.key, call.dest.key]
      (fun x out => call.after_of_onlyChanges done only out) fun m => ?_
    rcases List.mem_cons.mp m with here | m
    · have size := (gone call done _ closed.2.1 closed.2.2).1
      refine ⟨.le ?_, fun still => ?_⟩
      rotate_left
      · rw [here] at still
        exact absurd (size.symm.trans still) (by decide)
      have empty : (call.after.acctOrEmpty call.mkt.key).data = ByteArray.empty := ByteArray.size_eq_zero_iff.mp size
      have zero : lent call.after call.mkt.key = 0 := by
        unfold lent marketNow
        rw [empty]
        rfl
      change lent call.after k ≤ lent call.c k
      rw [here, zero]
      exact Nat.zero_le _
    · rw [List.mem_singleton.mp m]
      exact .data (congrArg (·.data) paid)

/-! ### Clearing a dead position -/

theorem clear_lend : LendStep IxOp.clearDeadLeg :=
  of_within (row IxOp.clearDeadLeg Impl.ClearPosition.clearEntry) fun d ok sane dex k is => by
    have ran := d.ran ok
    have allowed := Proofs.ClearPosition.ok_of_ran d.fits ran
    obtain ⟨mkt, pfl, shape, -, ⟨other, isPfl⟩, -⟩ :=
      (Proofs.ClearPosition.refusedChangesNothing d.c d.pid d.metas d.sg d.ix d.fits).2 allowed
    rw [shape] at ran allowed
    have bounds : AgaveTxBounds d.c [mkt, pfl] d.sg d.ix := shape ▸ d.fits
    let r : Audit.ClearPosition.Clear :=
      ⟨d.c, d.pid, other, d.sg, d.ix, mkt, pfl, bounds, d.opcode.2, allowed, sane other, isPfl⟩
    have same : ∀ x, d.committed.acctOrEmpty x = r.after.acctOrEmpty x := Never.clear_same r ran
    obtain ⟨⟨l, -, -, theirs⟩, -, market, -, lamports, rest, after⟩ := Proofs.ClearPosition.closesOnePosition r
    have eq : d.after.acctOrEmpty k = r.after.acctOrEmpty k := by
      by_cases mine : k ∈ [mkt.key, pfl.key]
      · rw [← same]
        refine d.after_acct ok (.inl ?_)
        rw [same, show (r.after.acctOrEmpty k).lamports = (d.c.acctOrEmpty k).lamports from lamports k mine]
        rcases List.mem_cons.mp mine with first | second
        · have now := (market.2.1)
          rw [first]
          exact first ▸ (sane dex).2.2.2 k (.inr (.inl is))
        · exact absurd (List.mem_singleton.mp second) (not_size is isPfl.2.1 sizes.2.1)
      · have kept : r.after.acctOrEmpty k = d.c.acctOrEmpty k := by
          have accts : r.after.accts k = d.c.accts k := rest k mine
          unfold Chain.acctOrEmpty
          rw [accts]
        rw [d.after_acct ok (.inr ((same k).trans kept)), same]
    by_cases mine : k ∈ [mkt.key, pfl.key]
    · rcases List.mem_cons.mp mine with first | second
      · rw [first] at eq
        refine of_record (a := r.m) (b := r.m') rfl ?_ ?_ ?_ first
        · unfold marketNow
          rw [eq]
          rfl
        · rw [theirs.1]
          exact Nat.le_refl _
        · rw [theirs.1]
          exact ⟨rfl, rfl, rfl, rfl⟩
      · exact absurd (List.mem_singleton.mp second) (not_size is isPfl.2.1 sizes.2.1)
    · have accts : r.after.accts k = d.c.accts k := rest k mine
      refine .account ?_
      rw [eq]
      unfold Chain.acctOrEmpty
      rw [accts]

/-! ### The refresh and mode 0 -/

theorem portfolio_within {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (sane : ∀ dex, Sane r.c r.pid dex) {dex k : Pubkey} (is : MarketOf r.c r.pid dex k) : Within r.c r.after k := by
  have happ : r.Happened := ⟨ok, sane _⟩
  obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  have whole := Proofs.PortfolioRan.wholePortfolio r which happ
  refine of_keys (r.portfolio.key :: r.markets.map (·.key))
    (fun x out => r.after_of_onlyChanges ok only out) fun m => ?_
  rcases List.mem_cons.mp m with first | listed
  · exact absurd first (not_size is whole.2.1.2.1 sizes.2.1)
  obtain ⟨l, inside, here⟩ := List.mem_map.mp (whole.2.2.1.mem_iff.mp listed)
  have money := Proofs.PortfolioMoney.marketMoney r which happ l inside
  have shape : (marketAt r.after l.market).maxFrontBps = (r.m l).maxFrontBps ∧
      SamePrices (r.m l) (marketAt r.after l.market) := by
    by_cases broke : r.Broke l
    · have close : r.isClose := which.resolve_left fun refresh =>
        Proofs.PortfolioMoney.brokeIsRefused r refresh happ l inside broke
      obtain ⟨moved, -⟩ := Proofs.PortfolioMoney.othersInTheMarket r close happ l inside broke
      unfold OnlyMoneyAndSides at moved
      rw [moved]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · have moved := ((Proofs.PortfolioThen.positionsStay r which happ).1 l inside broke).1
      unfold OnlyMoneyMoved at moved
      rw [moved]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [← here]
  obtain ⟨-, insurance, fronted, -⟩ := money
  refine ⟨fun grew => ?_, fun _ => shape.2⟩
  have before : lent r.c l.market = (r.m l).insFronted.toNat := rfl
  have after : lent r.after l.market = (marketAt r.after l.market).insFronted.toNat := rfl
  have view : marketNow r.after l.market = marketAt r.after l.market := rfl
  rw [before, after] at grew
  rw [after, view]
  -- a gain is paid only when the funds cover every gain
  have paid : r.paid l = 0 ∨ r.paid l ≤ funds (r.m l) := by
    unfold PortfolioText.Call.paid
    dsimp only
    split
    · rename_i can
      exact .inr (by omega)
    · exact .inl rfl
  have insured : (marketAt r.after l.market).insurance.toNat + (marketAt r.after l.market).insFronted.toNat =
      (r.m l).insurance.toNat + (r.m l).insFronted.toNat := by omega
  unfold funds at paid
  unfold limitOf
  rw [shape.1, insured, show BPS_DEN.toNat = 10000 from rfl] at *
  omega

theorem refresh_lend : LendStep IxOp.refreshLeg :=
  of_within (row IxOp.refreshLeg Impl.PortfolioProgram.refresh.entry) fun d ok sane dex k is => by
    obtain ⟨r, fine, c, pid, after, -⟩ := Never.refresh_call d ok
    rw [← c, ← pid] at sane is
    rw [← c, ← after]
    exact portfolio_within r (.inl rfl) fine sane is

theorem liquidate_lend : LendStep IxOp.liquidate :=
  of_within (row IxOp.liquidate Impl.PortfolioProgram.closeBroken.entry) fun d ok sane dex k is => by
    obtain ⟨r, close, fine, c, pid, after, -⟩ := Never.closeBroken_call d ok
    rw [← c, ← pid] at sane is
    rw [← c, ← after]
    exact portfolio_within r (.inr close) fine sane is

/-! ### Every row, and every history -/

/-- A new row of the table makes this fail until it has its own. -/
theorem lendSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, LendStep op := by
  intro op listed
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp listed
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals first
    | exact initDex_lend
    | exact createMarket_lend
    | exact price_lend
    | exact newPfl_lend
    | exact deposit_lend .portfolio (row IxOp.depositCollateral Impl.Deposit.collateralEntry)
    | exact withdraw_lend
    | exact deposit_lend .insurance (row IxOp.depositInsurance Impl.Deposit.insuranceEntry)
    | exact potPayout_lend .insurance (row IxOp.withdrawInsurance Impl.PotPayout.insuranceEntry)
    | exact refresh_lend
    | exact liquidate_lend
    | exact clear_lend
    | exact windDown_lend
    | exact resolve_lend
    | exact claim_lend
    | exact closePortfolio_lend
    | exact claimReward_lend
    | exact matcher_lend
    | exact deposit_lend .buffer (row IxOp.depositBuffer Impl.Deposit.bufferEntry)
    | exact potPayout_lend .buffer (row IxOp.withdrawBuffer Impl.PotPayout.bufferEntry)
    | exact closeMarket_lend

/-- Both sentences about one step. -/
theorem step {dep : Deployment} {dex k : Pubkey} {c c' : Chain} {e : TxEntry} (next : Next dep dex c e c')
    (is : MarketOf c dep.progId dex k) (now : MarketOf c' dep.progId dex k) :
    Within c c' k ∨ (Lends c c' k ∧ ∃ metas sg data calls, e = .ours metas sg data calls ∧
      Signed (byteArrayRead data 0) sg (marketNow c k)) := by
  obtain ⟨reached, -, one⟩ := next
  have sane := (reached_sane opsStep reached).2
  have numbered := reached_numbered opsStep reached
  cases e with
  | other p => exact .inl (.data (other_data reached.2.1 one k is.1).2.1)
  | ours metas sg data calls =>
    have saneAfter := (opsStep dep c c' metas sg data calls reached numbered sane one).2 dex
    have entry : dep.entrypoint = Percolator.Core.program := reached.1
    obtain ⟨bounds, ran⟩ := one.ran
    rw [entry] at ran
    have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
    obtain ⟨run, routed, each⟩ := lendSteps _ listed
    have all := Pays.of_call routed (Q := fun b => b = c' → Within c b k ∨
        (Lends c b k ∧ Signed (byteArrayRead data 0) sg (marketNow c k))) entry rfl one
      (fun d ok pid start _ signers done => by
        have within := each d ok (fun x => by rw [pid, start]; exact sane x) dex k (by rw [pid, start]; exact is)
        -- a market keeps its SOL, so the end of the transaction keeps it
        have eq : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
          refine d.after_acct ok (.inl ?_)
          rw [done]
          exact saneAfter.2.2.2 k (.inr (.inl now))
        unfold Within PricesStay Lends lent marketNow at within ⊢
        rw [← eq, ← start, ← signers]
        exact within) rfl
    exact all.imp_right fun ⟨lends, signed⟩ => ⟨lends, metas, sg, data, calls, rfl, signed⟩

/-- **Sentence 7 of the never page.** -/
theorem lendsOnlyUpToTheLimit : LendsOnlyUpToTheLimit := by
  intro dep dex k c c' e next is now grew
  exact (step next is now).elim (fun h => h.1 grew) fun h => h.1 grew

/-- **Sentence 8 of the never page.** -/
theorem pricesMoveOnlyInAPriceUpdate : PricesMoveOnlyInAPriceUpdate := by
  intro dep dex k c c' e next is now
  exact (step next is now).imp (fun h => h.2 now.2.1) fun ⟨_, metas, sg, data, calls, eq, signed⟩ =>
    ⟨metas, sg, data, calls, eq, signed⟩

end Percolator.Core.Proofs.Lend

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Lend.lendsOnlyUpToTheLimit"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Lend.pricesMoveOnlyInAPriceUpdate"
