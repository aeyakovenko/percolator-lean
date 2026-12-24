import Percolator.Core.Audit.Exit
import Percolator.Core.Proofs.ApartRows
import Percolator.Core.Proofs.Claim
import Percolator.Core.Proofs.Resolve
import Percolator.Core.Proofs.RowTables
import Percolator.Core.Proofs.WithdrawMargin

/-! The old exit game (row 16, `Verify/PromiseCoreOutageWindDown`, a model of one trader) from the new sentences, which
are about the program.

- `outage_winddown_permissionless_progress`: `progress`. weaker: a holder's other active markets must have a young
  price, or be wound down first
- `winddown_bounded_exit_game`: `progress`, `own_way_out`. weaker: for all holders at most `2 + 3 * holders` calls, not
  `legs + 2` (my own position: at most 3); one sequence of calls from any state, not a game against turns in between;
  no bound on fees; the full gain only if no gain is cut
- `exit_value_cases`: `value_kept`. weaker: the loss is that of every market of the holder
- `resolved_with_open_legs_excluded`: `resolved_without_units`
- `resolve_freezes_ratio`: `ratio_frozen`
- `pro_rata_claims_fit_pool`: `claims_fit`
- `payout_matches_compiled_claim`: `claim_pays`
- `compiled_startWindDown_needs_stale_oracle`: `needs_an_old_price`
- `compiled_withdraw_needs_owner_signature`: `owner_signs`
- `censorship_window_health_preservation`: `upTo200` of `wip-w143/derive/Censorship.lean` -/
set_option autoImplicit false

namespace OldExit
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Exit
open Percolator.Core.Audit.Resolve Percolator.Core.Audit.Positions

variable {dep : Deployment} {c : Chain} {dex mkt : Pubkey} {holders : List Pubkey}

/-- Anybody can release a dead market, in so many calls that nobody signs. Tokens leave the vault only to who signs. -/
theorem progress (stuck : NobodyStuckEver) (falls : Never.VaultFallsOnlyForSigners) (dead : DeadMarket dep c dex mkt)
    (all : Holders c dep.progId dex mkt holders) (young : ∀ p ∈ holders, OthersAreYoung c mkt p) :
    (∃ calls c', calls ≤ 2 + 3 * holders.length ∧ Unsigned dep.progId c calls c' ∧ Released c' dep.progId dex mkt) ∧
    Never.VaultFallsOnlyForSigners := by
  obtain ⟨calls, c', few, run, free, -⟩ := stuck dep c dex mkt holders dead all young
  exact ⟨⟨calls, c', few, run, free⟩, falls⟩

/-- My own position: at most three calls that nobody signs. -/
theorem own_way_out (own : OwnExitEver) {p : Pubkey} (dead : DeadMarket dep c dex mkt)
    (mine : PortfolioOf c dep.progId dex p) (young : OthersAreYoung c mkt p) :
    ∃ calls c', calls ≤ 3 ∧ Unsigned dep.progId c calls c' ∧
      (∀ l ∈ positions c' p, l.market = mkt → l.side = SIDE_FLAT ∧ l.lockedMm = 0) ∧
      Headline.money c p ≤ Headline.money c' p + lossNow c p := by
  obtain ⟨calls, c', few, run, flat, kept, -⟩ := own dep c dex mkt p dead mine young
  exact ⟨calls, c', few, run, flat, kept⟩

/-- What a holder keeps: their money less the loss, plus the gain at the ratio, which is all of it at ratio 1 and never
more than the gain. -/
theorem value_kept {c' : Chain} (paid : PaidOut c c' mkt holders) {p : Pubkey} (mem : p ∈ holders) :
    let m := marketAt c' mkt
    Headline.money c p - lossNow c p ≤ Headline.money c' p ∧
    Headline.money c p + gainNow c mkt p * m.resolvedNum.toNat / m.resolvedDen.toNat - lossNow c p ≤
      Headline.money c' p ∧
    gainNow c mkt p * m.resolvedNum.toNat / m.resolvedDen.toNat ≤ gainNow c mkt p ∧
    (m.resolvedNum = m.resolvedDen → 0 < m.resolvedDen.toNat →
      Headline.money c p + gainNow c mkt p - lossNow c p ≤ Headline.money c' p) := by
  obtain ⟨-, -, small, each⟩ := paid
  have kept := each p mem
  dsimp only
  have base : Headline.money c p ≤ Headline.money c' p + lossNow c p := Nat.le_trans (Nat.le_add_right _ _) kept
  refine ⟨Nat.sub_le_of_le_add base, Nat.sub_le_of_le_add kept, ?_, fun same some_ => ?_⟩
  · refine Nat.div_le_of_le_mul ?_
    rw [Nat.mul_comm (marketAt c' mkt).resolvedDen.toNat]
    exact Nat.mul_le_mul_left _ (UInt64.le_iff_toNat_le.mp small)
  · rw [same, Nat.mul_div_cancel _ some_] at kept
    exact Nat.sub_le_of_le_add kept

/-- A market is resolved only when it is winding down and no position in it is open. -/
theorem resolved_without_units (only : ResolveCall.OnlyIf) (d : ResolveCall) (ok : d.ok) :
    d.mkt.before.status = STATUS_WINDDOWN ∧ d.mkt.before.oiLong = 0 ∧ d.mkt.before.oiShort = 0 ∧
    d.mkt.before.rawBasisLong = 0 ∧ d.mkt.before.rawBasisShort = 0 := by
  obtain ⟨-, -, -, -, status, long, short, rawLong, rawShort, -⟩ := only d ok
  exact ⟨status, long, short, rawLong, rawShort⟩

/-- The ratio is what the pool holds, at most all that is owed, over all that is owed. The loan ends. -/
theorem ratio_frozen (effect : ResolveCall.Effect) (d : ResolveCall) (ok : d.ok) :
    d.mkt.after.resolvedNum = min d.mkt.before.realizedPool d.mkt.before.totalPosPnl ∧
    d.mkt.after.resolvedDen = d.mkt.before.totalPosPnl ∧ d.mkt.after.insFronted = 0 := by
  rw [(effect d ok).1]
  unfold settled handOn
  split
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- Claims of at most `den` together are paid out of `num`. In the program: the pool covers every pay, and still does
after each claim. -/
theorem claims_fit (num den : Nat) (claims : List Nat) (some_ : 0 < den) (fit : claims.sum ≤ den) :
    (claims.map fun g => g * num / den).sum ≤ num := by
  have key : ∀ gs : List Nat, (gs.map fun g => g * num / den).sum * den ≤ gs.sum * num := by
    intro gs
    induction gs with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) ih
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_trans (key claims) (Nat.mul_comm num den ▸ Nat.mul_le_mul_right num fit)) some_

theorem claims_fit_in_the_program : PoolCoversEveryPay ∧ ResolveCall.Covers ∧ ClaimCall.KeepsCovered :=
  ⟨Percolator.Core.Audit.Resolve.claim_poolCovers, Percolator.Core.Audit.Resolve.resolve_covers,
    Percolator.Core.Audit.Resolve.claim_keepsCovered⟩

/-- A claim adds the gain at the ratio to the owner's free money. -/
theorem claim_pays (effect : ClaimCall.Effect) (d : ClaimCall) (ok : d.ok) :
    d.pfl.after = { d.pfl.before with capital := d.pfl.before.capital + UInt64.ofNat d.pay } ∧
    d.pay = if d.mkt.before.resolvedDen = 0 then 0
      else d.leg.posPnl.toNat * d.mkt.before.resolvedNum.toNat / d.mkt.before.resolvedDen.toNat :=
  ⟨(effect d ok).1, rfl⟩

/-- Winding down needs an active market with a price that is too old, and changes only the status. No key is asked for:
`Works` names none. -/
theorem needs_an_old_price (works : Cranks.WindDown.Works) (effect : Cranks.WindDown.Effect) (d : Cranks.WindDown)
    (ok : d.ok) :
    d.mkt.before.status = STATUS_ACTIVE ∧
    d.mkt.before.lastOracleSlot.toNat + d.mkt.before.maxStaleness.toNat < d.c.slot.toNat ∧
    d.mkt.after = { d.mkt.before with status := STATUS_WINDDOWN } := by
  obtain ⟨-, -, -, -, active, old⟩ := (works d).mp ok
  exact ⟨active, old, (effect d ok).1⟩

theorem owner_signs (only : Withdraw.OnlyIf) (d : Withdraw.Call) (ok : d.ok) :
    d.pfl.before.owner = d.owner.key ∧ d.owner.signed := by
  obtain ⟨-, -, -, -, -, -, -, -, owner, signed, -⟩ := (only.1 d ok).1
  exact ⟨owner, signed⟩

/-- The sentences used above are proved. -/
theorem proved : NobodyStuckEver ∧ OwnExitEver ∧ Never.VaultFallsOnlyForSigners ∧ ResolveCall.OnlyIf ∧
    ResolveCall.Effect ∧ ClaimCall.Effect ∧ Cranks.WindDown.Works ∧ Cranks.WindDown.Effect ∧ Withdraw.OnlyIf :=
  ⟨Percolator.Core.Proofs.MarketEach.nobodyStuckEver, Percolator.Core.Proofs.MarketEach.ownExitEver,
    Percolator.Core.Proofs.Never.vaultFallsOnlyForSigners, Percolator.Core.Audit.Resolve.resolve_onlyIf,
    Percolator.Core.Audit.Resolve.resolve_effect, Percolator.Core.Audit.Resolve.claim_effect,
    Percolator.Core.Audit.Cranks.windDown_works, Percolator.Core.Audit.Cranks.windDown_effect,
    Percolator.Core.Proofs.Withdraw.promises.1⟩

end OldExit
