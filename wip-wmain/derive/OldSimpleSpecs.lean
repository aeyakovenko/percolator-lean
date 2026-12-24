import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Audit.OwnerOps
import Percolator.Core.Audit.Resolve
import Percolator.Core.Audit.CreateMarket
import Percolator.Core.Audit.Positions

/-!
Old file `Percolator/Verify/AbstractSimpleSpecs.lean`: one line per old theorem. Names without a file are in this file.
`w143:` means `wip-w143/derive/` of the branch `w143-derive`.

- startWindDown_checked: helper: used only by op14_startWindDown_constructive (w143: Cranks.windDownPermissionless)
- startWindDown_effect: helper: used only by handleStartWindDown_spec
- handleStartWindDown_spec: w143: Cranks.windDownPermissionless, Cranks.windDownRejectsFresh
- initPortfolio_record: helper: used only by initPortfolio_effect
- initPortfolio_effect: helper: used only by handleInitPortfolio_spec
- handleInitPortfolio_spec: w143: Cranks.exactlyAnEmptyPortfolio, neverOverwritesOwnerSigned, genuineDex,
  nothingElseChanges
- handleSetPortfolioMatcher_spec: w143: Owner.setPortfolioMatcher_effect
- handleResolveMarket_spec: w143: End.resolveMarket_effect; no gain left: resolve_noGain,
  resolve_pots here, w143: Owner.sweep_same
- clock_foot: helper: used only by clearDeadLegSettlesAndClears_proved
- wspan_field: helper: used only by oracle_writes
- updateOracle_safe: helper: used only by op4_updateOracle_empty_fwd
- updateOracle_bounded: helper: used only by updateOracle_backward
- byteArrayReadU64_and_ff: helper: used only by oracle_effect
- updateOracle_backward: helper: used only by oracle_effect
- oracle_writes: helper: used only by oracle_effect
- oracle_effect: helper: used only by handleUpdateOracle_spec and core_dispatch_funding_cap
- handleUpdateOracle_spec: w143: Cranks.updateOracleAuthAndBudget, oracleAuthAndClamp, fundingCap
- CloseCommit.dest: helper: used only by the close proofs (the name search that found it in the pages matched `dest`)
- closeTail: helper: used only by handleCloseAccount_spec
- closeAccount_bounded_aux: helper: used only by closeAccount_effect
- handleCloseAccount_spec: w143: Owner.closePortfolio_effect, Owner.closeMarket_effect; only an empty account:
  closePortfolio_empty, closeMarket_empty here
- initDex_effect: helper: used only by handleInitDex_spec
- handleInitDex_spec: w143: InitDex.old_success
- initDex_genesis_effect: w143: InitDex.old_genesis (the DEX sums are gone; `Sane` and `VaultCovers` take their place)
- handleCreateMarket_spec: w143: Create.createMarket_effect (the DEX sums are gone)
- handleInitDex_rejects_accounting_extensions: ended by the user's decision (Token-2022)
- handleInitDex_rejects_permanentDelegate: ended by the user's decision (Token-2022)
- handleInitDex_accepts_kyc_extension: ended by the user's decision (Token-2022)
- test92KycMint_layout: ended by the user's decision (Token-2022)
- test92PermDelMint_rejected: ended by the user's decision (Token-2022)
- test92KycMint_accepted: ended by the user's decision (Token-2022)
- test92_initializeAccount3_syscall_exists: ended by the user's decision (Token-2022)

The old audit rows of Ops 2, 16, 17 and 19 that said more than the theorems above:

- CloseAccountAuthAndRentReturn: closePortfolio_empty, closeMarket_empty
- CloseAccountRejectsUnauthorizedOrNonEmpty: closePortfolio_refused, closeMarket_refused (nobody signs for a market:
  decided by the user)
- ResolveMarketTransitions: w143: End.resolveMarket_effect; resolve_noGain
- ResolveMarketRejectsInvalid: resolve_refused
- ClaimResolvedPayoutAndSolvency: w143: End.op17_claimResolved; claim_last; the ratio stays: claim_keeps of the branch
  `wsteps-derive`
- ClaimResolvedRejectsNonResolved: claim_refused
- CreateMarketRejectsBadParams: createMarket_refused
-/
set_option autoImplicit false

namespace OldFromNewSimple
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit

/-! ### Op 19 and Op 26: only an empty account is closed -/

open Percolator.Core.Audit.OwnerOps

theorem closePortfolio_empty (only : ClosePfl.OnlyIf) (effect : ClosePfl.Effect) (d : ClosePfl) (ok : d.ok) :
    d.pfl.before.capital = 0 ∧ d.pfl.before.totalLockedMm = 0 ∧ d.pfl.before.totalMm = 0 ∧
    d.pfl.before.totalIm = 0 ∧ (∀ j < MAX_LEGS.toNat, (positionIn d.pfl.old.data j).active = 0) ∧ d.pfl.Closed ∧
    d.owner.new.lamports.toNat = d.owner.old.lamports.toNat + d.pfl.old.lamports.toNat := by
  obtain ⟨-, -, -, -, -, -, -, -, capital, locked, mm, im, free, -⟩ := only d ok
  obtain ⟨closed, paid, -⟩ := effect d ok
  exact ⟨capital, locked, mm, im, free, closed, paid⟩

theorem le_sum_map {α : Type} (f : α → Nat) {x : α} : ∀ {xs : List α}, x ∈ xs → f x ≤ (xs.map f).sum
  | _ :: _, h => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (le_sum_map f h) (Nat.le_add_left _ _)

/-- A closed market is resolved, holds no money, owes no gain, has lent nothing, and no portfolio of its DEX holds a
position or an unpaid gain there. The last two need `Sane`. -/
theorem closeMarket_empty (only : CloseMkt.OnlyIf) (effect : CloseMkt.Effect) (d : CloseMkt) (ok : d.ok)
    (sane : Positions.Sane d.c d.pid d.mkt.before.dex) :
    d.mkt.before.status = STATUS_RESOLVED ∧ d.mkt.before.activeLegs = 0 ∧ d.mkt.before.totalPosPnl = 0 ∧
    d.mkt.before.realizedPool = 0 ∧ d.mkt.before.insurance = 0 ∧ d.mkt.before.buffer = 0 ∧
    d.mkt.before.rewardAccrued = 0 ∧ d.mkt.before.insFronted = 0 ∧
    (∀ p, PortfolioOf d.c d.pid d.mkt.before.dex p → ∀ l ∈ Positions.positions d.c p, l.market ≠ d.mkt.key) ∧
    d.mkt.Closed ∧ d.dest.new.lamports.toNat = d.dest.old.lamports.toNat + d.mkt.old.lamports.toNat := by
  obtain ⟨-, -, -, -, -, genuine, resolved, -, legs, gains, pool, insurance, buffer, rewards, -⟩ := only d ok
  obtain ⟨closed, paid, -⟩ := effect d ok
  obtain ⟨sums, places, limits, -⟩ := sane
  have market : MarketOf d.c d.pid d.mkt.before.dex d.mkt.key :=
    ⟨genuine.2.1, genuine.2.2.1, genuine.2.2.2, rfl⟩
  have lim := limits d.mkt.key market
  have same : marketAt d.c d.mkt.key = d.mkt.before := rfl
  rw [same] at lim
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, lent, -⟩ := lim
  refine ⟨resolved, legs, gains, pool, insurance, buffer, rewards, lent resolved, ?_, closed, paid⟩
  intro p portfolio l held here
  obtain ⟨-, -, -, each⟩ := places p portfolio
  obtain ⟨-, -, some, -, -, unresolved, -⟩ := each l held
  rcases some with open_ | gain
  · refine unresolved open_ ?_
    rw [here, same]; exact resolved
  · have one := sums [p] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
      (fun q mem => List.mem_singleton.mp mem ▸ portfolio) d.mkt.key market
    have le := one.2.2.1
    rw [same, gains] at le
    have mine : l ∈ (Positions.positions d.c p).filter (·.market = d.mkt.key) :=
      List.mem_filter.mpr ⟨held, decide_eq_true here⟩
    have big := le_sum_map (fun l : Rec.Leg => l.posPnl.toNat) mine
    have : 0 < l.posPnl.toNat := UInt64.lt_iff_toNat_lt.mp gain
    unfold Positions.heldIn at le
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at le
    have zero : (0 : UInt64).toNat = 0 := rfl
    omega

/-- The old refusals of a portfolio close. -/
theorem closePortfolio_refused (only : ClosePfl.OnlyIf) (d : ClosePfl)
    (bad : ¬ d.Distinct ∨ ¬ d.owner.signed ∨ d.pfl.before.owner ≠ d.owner.key ∨ d.pfl.before.capital ≠ 0) :
    ¬ d.ok ∧ d.after = d.c := by
  have no : ¬ d.ok := fun ok => by
    obtain ⟨-, distinct, -, -, -, signed, -, owner, capital, -⟩ := only d ok
    rcases bad with h | h | h | h
    · exact h distinct
    · exact h signed
    · exact h owner
    · exact h capital
  exact ⟨no, d.refused no⟩

/-- A market that is not resolved is not closed. -/
theorem closeMarket_refused (only : CloseMkt.OnlyIf) (d : CloseMkt)
    (bad : ¬ d.Distinct ∨ d.mkt.before.status ≠ STATUS_RESOLVED) : ¬ d.ok ∧ d.after = d.c := by
  have no : ¬ d.ok := fun ok => by
    obtain ⟨-, distinct, -, -, -, -, resolved, -⟩ := only d ok
    rcases bad with h | h
    · exact h distinct
    · exact h resolved
  exact ⟨no, d.refused no⟩

/-! ### Op 16 and Op 17 -/

open Percolator.Core.Audit.Resolve

/-- Every resolve: at most 100% is paid and the DEX's money stays booked. With no gain left the market's loose money
goes home and the pool is empty; which part goes where is `handOn` (w143: Owner.sweep_same: as before). -/
theorem resolve_noGain (effect : ResolveCall.Effect) (covers : ResolveCall.Covers)
    (money : ResolveCall.TheMoneyIsThere) (d : ResolveCall) (ok : d.ok) :
    d.mkt.after.resolvedNum ≤ d.mkt.after.resolvedDen ∧
    (∀ dex vault, MoneyBooked d.pid dex vault [d.mkt.key] d.c d.after) ∧
    (d.mkt.before.totalPosPnl = 0 → d.mkt.after = handOn d.resolved ∧ d.mkt.after.realizedPool = 0) := by
  refine ⟨(covers d ok).2, money d ok, fun none => ?_⟩
  have after : d.mkt.after = handOn d.resolved := by
    rw [(effect d ok).1]
    unfold settled
    have : d.resolved.totalPosPnl = 0 := none
    rw [ite_eq_left this]
  refine ⟨after, ?_⟩
  rw [after]
  unfold handOn
  split <;> rfl

/-- With an insurance key the insurance does not fall; the buffer never grows. -/
theorem resolve_pots (only : ResolveCall.OnlyIf) (effect : ResolveCall.Effect) (d : ResolveCall) (ok : d.ok) :
    (d.mkt.before.insuranceAuth ≠ Pubkey.zero → d.mkt.before.insurance.toNat ≤ d.mkt.after.insurance.toNat) ∧
    d.mkt.after.buffer.toNat ≤ d.mkt.before.buffer.toNat := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, room⟩ := only d ok
  rw [(effect d ok).1]
  unfold settled
  split
  case isFalse => exact ⟨fun _ => Nat.le_refl _, Nat.le_refl _⟩
  rename_i none
  have room := room none
  have less : looseBuffer d.resolved ≤ d.resolved.buffer := by
    unfold looseBuffer
    split
    · exact UInt64.le_refl _
    · exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
  have buffer : (d.resolved.buffer - looseBuffer d.resolved).toNat ≤ d.mkt.before.buffer.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ less]
    exact Nat.sub_le _ _
  unfold handOn
  split
  case isFalse keyless => exact ⟨fun key => absurd key keyless, buffer⟩
  rename_i key
  refine ⟨fun _ => ?_, buffer⟩
  unfold Room at room
  rw [ite_eq_left key] at room
  have fits := room.1
  unfold Resolve.Fits at fits
  show d.resolved.insurance.toNat ≤
    (d.resolved.insurance + (d.resolved.realizedPool + looseToInsurance d.resolved)).toNat
  rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (a := _ + (looseToInsurance d.resolved).toNat) (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- The claim of the last gain leaves the pool empty. -/
theorem claim_last (effect : ClaimCall.Effect) (d : ClaimCall) (ok : d.ok) (last : d.paid.totalPosPnl = 0) :
    d.mkt.after.realizedPool = 0 := by
  have after : d.mkt.after = handOn d.paid := by
    rw [(effect d ok).2.1]
    unfold settled
    rw [ite_eq_left last]
  rw [after]
  unfold handOn
  split <;> rfl

theorem resolve_refused (only : ResolveCall.OnlyIf) (d : ResolveCall)
    (bad : d.mkt.before.status ≠ STATUS_WINDDOWN ∨ d.mkt.before.oiLong ≠ 0 ∨ d.mkt.before.oiShort ≠ 0 ∨
      d.mkt.before.rawBasisLong ≠ 0 ∨ d.mkt.before.rawBasisShort ≠ 0 ∨ d.mkt.before.activeLegs ≠ 0) :
    ¬ d.ok ∧ d.after = d.c := by
  have no : ¬ d.ok := fun ok => by
    obtain ⟨-, -, -, -, status, z1, z2, z3, z4, z5, -⟩ := only d ok
    rcases bad with h | h | h | h | h | h
    · exact h status
    · exact h z1
    · exact h z2
    · exact h z3
    · exact h z4
    · exact h z5
  exact ⟨no, d.refused no⟩

theorem claim_refused (only : ClaimCall.OnlyIf) (d : ClaimCall) (bad : d.mkt.before.status ≠ STATUS_RESOLVED) :
    ¬ d.ok ∧ d.after = d.c := by
  have no : ¬ d.ok := fun ok => by
    obtain ⟨-, -, -, -, -, -, -, -, status, -⟩ := only d ok
    exact bad status
  exact ⟨no, d.refused no⟩

/-! ### Op 2 -/

/-- Short data, or a market account that was used, is refused. -/
theorem createMarket_refused (works : CreateMarket.Works) (d : CreateMarket.Call)
    (bad : d.ix.size < 81 ∨ byteArrayReadU32 d.market.old.data 0 ≠ 0) : ¬ d.ok ∧ d.after = d.c := by
  have no : ¬ d.ok := fun ok => by
    obtain ⟨-, -, size, -, -, -, -, -, unused, -⟩ := (works.1 d).mp ok
    rcases bad with h | h
    · omega
    · exact h unused.2.2.2
  exact ⟨no, d.refused no⟩

end OldFromNewSimple

#print axioms OldFromNewSimple.closePortfolio_empty
#print axioms OldFromNewSimple.closeMarket_empty
#print axioms OldFromNewSimple.closePortfolio_refused
#print axioms OldFromNewSimple.closeMarket_refused
#print axioms OldFromNewSimple.resolve_noGain
#print axioms OldFromNewSimple.resolve_pots
#print axioms OldFromNewSimple.claim_last
#print axioms OldFromNewSimple.resolve_refused
#print axioms OldFromNewSimple.claim_refused
#print axioms OldFromNewSimple.createMarket_refused
