import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Audit.OwnerOps
import Percolator.Core.Audit.Resolve
import Percolator.Core.Audit.CreateMarket
import Percolator.Core.Audit.Positions
import Percolator.Core.Audit.Never

/-!
Old file `Percolator/Verify/AbstractSimpleSpecs.lean`: one line per old theorem. Names without a file are in this file.
`w143:` means `wip-w143/derive/` of the branch `w143-derive`. A `_record`, `_effect` or `_checked` theorem that is the
longer form of a `_spec` gets the line of its `_spec`; its memory words are not promises. Users of a helper are those
on `main`.

- startWindDown_checked, startWindDown_effect, handleStartWindDown_spec: w143: Cranks.windDownPermissionless,
  Cranks.windDownRejectsFresh
- initPortfolio_record, initPortfolio_effect, handleInitPortfolio_spec: w143: Cranks.exactlyAnEmptyPortfolio,
  neverOverwritesOwnerSigned, genuineDex, nothingElseChanges
- handleSetPortfolioMatcher_spec: w143: Owner.setPortfolioMatcher_effect
- handleResolveMarket_spec: w143: End.resolveMarket_effect, Owner.sweep_same; resolve_noGain, resolve_pots (the DEX
  sums are gone)
- clock_foot: helper: used only by clearDeadLegSettlesAndClears_proved
- wspan_field: helper: used only by oracle_writes
- updateOracle_safe: helper: used only by op4_updateOracle_empty_fwd, updateOracle_verified_slots
- updateOracle_bounded: helper: used only by updateOracle_backward, updateOracle_verified_slots
- byteArrayReadU64_and_ff: helper: used only by oracle_effect, oracle_tail_readback
- updateOracle_backward: helper: used only by oracle_effect, oracle_writes, oracle_tail_readback
- oracle_writes: helper: used only by oracle_effect
- oracle_effect, handleUpdateOracle_spec: w143: Cranks.updateOracleAuthAndBudget, updateOracleRejects,
  oracleAuthAndClamp, fundingCap
- CloseCommit.dest: helper: says only what the destination holds after a close: closePortfolio_empty,
  closeMarket_empty (no page names it; the name search matched `dest`)
- closeTail: helper: used only by handleCloseAccount_spec, closeAccountAuthAndRentReturn_proved, closeAndCommit
- closeAccount_bounded_aux: helper: used only by closeAccount_effect, op19_closeAccount_constructive
- handleCloseAccount_spec: w143: Owner.closePortfolio_effect, Owner.closeMarket_effect; closePortfolio_empty,
  closeMarket_empty
- closeAccount_effect: as handleCloseAccount_spec
- resolveMarket_effect: as handleResolveMarket_spec
- setPortfolioMatcher_effect: as handleSetPortfolioMatcher_spec
- createMarket_effect: as handleCreateMarket_spec
- initDex_effect, handleInitDex_spec: w143: InitDex.old_success
- initDex_genesis_effect: w143: InitDex.old_genesis (the DEX sums are gone; `Sane` and `VaultCovers` take their place)
- handleCreateMarket_spec: w143: Create.createMarket_effect (the DEX sums are gone)
- handleInitDex_rejects_accounting_extensions, handleInitDex_rejects_permanentDelegate,
  handleInitDex_accepts_kyc_extension, test92KycMint_layout, test92PermDelMint_rejected, test92KycMint_accepted,
  test92_initializeAccount3_syscall_exists: ended by the user's decision (Token-2022)

The old audit rows of Ops 2, 16, 17 and 19 that said more than the theorems above, and `close_reaped`:

- CloseAccountAuthAndRentReturn: w143: Owner.closePortfolio_effect, Owner.closeMarket_effect; closePortfolio_empty,
  closePortfolio_places, closeMarket_empty, closeMarket_counts
- close_reaped: w143: Owner.closePortfolio_effect, Owner.closeMarket_effect; closePortfolio_empty, closeMarket_empty
- CloseAccountRejectsUnauthorizedOrNonEmpty: closePortfolio_refused, closeMarket_refused (nobody signs for a market:
  decided by the user)
- ResolveMarketTransitions: w143: End.resolveMarket_effect; resolve_noGain, resolve_pots
- ResolveMarketRejectsInvalid: resolve_refused
- ClaimResolvedPayoutAndSolvency: w143: End.op17_claimResolved; claim_last; claim_both, claim_keeps, claim_auth and
  claim_frame of the branch `wsteps-derive`
- ClaimResolvedRejectsNonResolved: claim_refused
- CreateMarketRejectsBadParams: createMarket_refused

Three rows of `PromiseCoreMktInsLaw` and `AbstractInsuranceSpecs` that had no derivation (the other step lemmas under
`core_op_mktInsStepLaw` have `helper:` lines in w185's files):

- core_dispatch_buf_drop_only_authed_or_badDebt: w143: History.buffer_stays, Histories.resolved_stays ("no bad debt"
  is now "no portfolio of the DEX is short there": the counter is gone by the user's decision)
- insPoolTrace_res_implies_f_zero: helper: used only by the share-value theorems over the old model of a pool (on the
  chain, a resolved market has lent nothing: w143: Histories.insurance_law, first clause)
- core_mktInsStepLaw_refines_insPoolTrace: helper: used only by the share-value theorems over the old model of a pool
  (INVARIANTS row 18 is replaced by `Percolator/Insurance/Audit/ShareValue.lean` of `wdead-share-value`, in work)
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

/-- A free place of a closed portfolio is all zeros, so also flat. -/
theorem closePortfolio_places (only : ClosePfl.OnlyIf) (d : ClosePfl) (ok : d.ok) {dex : Pubkey}
    (sane : Positions.Sane d.c d.pid dex) (mine : PortfolioOf d.c d.pid dex d.pfl.key) :
    ∀ j < 8, positionIn d.pfl.old.data j = noPosition := fun j small => by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, free, -⟩ := only d ok
  exact (sane.2.1 d.pfl.key mine).2.1 j small (free j small)

/-- On a chain that the program reached, a closed market also counts no units and no open contracts. -/
theorem closeMarket_counts (only : CloseMkt.OnlyIf) (effect : CloseMkt.Effect) (stays : Headline.StaysSane)
    (counts : Never.CountsAreExact) (d : CloseMkt) (ok : d.ok) {dep : Deployment}
    (reached : Reached Percolator.Core.program dep d.c) (here : dep.progId = d.pid)
    (isDex : DexOf d.c d.pid d.mkt.before.dex) :
    d.mkt.before.rawBasisLong = 0 ∧ d.mkt.before.rawBasisShort = 0 ∧
    d.mkt.before.oiLong = 0 ∧ d.mkt.before.oiShort = 0 := by
  have sane : Positions.Sane d.c d.pid d.mkt.before.dex := here ▸ (stays dep d.c _ reached (here ▸ isDex)).1
  have exact_ : Exact.ExactCounts d.c d.pid d.mkt.before.dex := here ▸ counts dep d.c _ reached
  obtain ⟨-, -, -, -, -, genuine, -⟩ := only d ok
  have none := (closeMarket_empty only effect d ok sane).2.2.2.2.2.2.2.2.1
  have market : MarketOf d.c d.pid d.mkt.before.dex d.mkt.key := ⟨genuine.2.1, genuine.2.2.1, genuine.2.2.2, rfl⟩
  obtain ⟨⟨ps, -, are, -, counted⟩, -⟩ := exact_
  have zero : ∀ f : Rec.Leg → Nat, Positions.heldIn d.c ps d.mkt.key f = 0 := fun f => by
    unfold Positions.heldIn
    have each : ∀ p ∈ ps, (((Positions.positions d.c p).filter (·.market = d.mkt.key)).map f).sum = 0 := fun p in_ => by
      have empty : (Positions.positions d.c p).filter (·.market = d.mkt.key) = [] :=
        List.filter_eq_nil_iff.mpr fun l held => by
          simpa using none p (are p in_) l held
      rw [empty]; rfl
    rw [List.map_congr_left (g := fun _ => 0) each]
    rw [List.map_const', List.sum_replicate_nat, Nat.mul_zero]
  have counts := counted d.mkt.key market
  unfold Exact.Counted at counts
  have same : marketAt d.c d.mkt.key = d.mkt.before := rfl
  simp only [zero, same] at counts
  have raw1 : d.mkt.before.rawBasisLong = 0 := UInt64.toNat.inj counts.1.symm
  have raw2 : d.mkt.before.rawBasisShort = 0 := UInt64.toNat.inj counts.2.1.symm
  have lim := sane.2.2.1 d.mkt.key market
  rw [same] at lim
  obtain ⟨-, -, -, le1, le2, -⟩ := lim
  rw [raw1] at le1
  rw [raw2] at le2
  exact ⟨raw1, raw2, UInt64.le_antisymm le1 (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)),
    UInt64.le_antisymm le2 (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))⟩

/-- Two accounts that are all different have different keys. -/
theorem keys_apart {metas : List TxAccMeta} {h0 : 0 < metas.length} {h1 : 1 < metas.length}
    (distinct : (metas.map (·.key)).Nodup) (same : metas[0].key = metas[1].key) : False := by
  have l0 : 0 < (metas.map (·.key)).length := by rw [List.length_map]; exact h0
  have l1 : 1 < (metas.map (·.key)).length := by rw [List.length_map]; exact h1
  have keys : (metas.map (·.key))[0] = (metas.map (·.key))[1] := by
    rw [List.getElem_map, List.getElem_map]; exact same
  exact absurd ((List.Nodup.getElem_inj distinct).mp keys) (by decide)

/-- The old refusals of a portfolio close. -/
theorem closePortfolio_refused (only : ClosePfl.OnlyIf) (d : ClosePfl)
    (bad : d.pfl.key = d.owner.key ∨ ¬ d.owner.signed ∨ d.pfl.before.owner ≠ d.owner.key ∨ d.pfl.before.capital ≠ 0) :
    ¬ d.ok ∧ d.after = d.c := by
  have no : ¬ d.ok := fun ok => by
    obtain ⟨-, distinct, -, -, -, signed, -, owner, capital, -⟩ := only d ok
    rcases bad with h | h | h | h
    · exact keys_apart distinct h
    · exact h signed
    · exact h owner
    · exact h capital
  exact ⟨no, d.refused no⟩

/-- A market that is not resolved is not closed. -/
theorem closeMarket_refused (only : CloseMkt.OnlyIf) (d : CloseMkt)
    (bad : d.mkt.key = d.dest.key ∨ d.mkt.before.status ≠ STATUS_RESOLVED) : ¬ d.ok ∧ d.after = d.c := by
  have no : ¬ d.ok := fun ok => by
    obtain ⟨-, distinct, -, -, -, -, resolved, -⟩ := only d ok
    rcases bad with h | h
    · exact keys_apart distinct h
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
#print axioms OldFromNewSimple.closePortfolio_places
#print axioms OldFromNewSimple.closeMarket_counts
#print axioms OldFromNewSimple.closePortfolio_refused
#print axioms OldFromNewSimple.closeMarket_refused
#print axioms OldFromNewSimple.resolve_noGain
#print axioms OldFromNewSimple.resolve_pots
#print axioms OldFromNewSimple.claim_last
#print axioms OldFromNewSimple.resolve_refused
#print axioms OldFromNewSimple.claim_refused
#print axioms OldFromNewSimple.createMarket_refused
