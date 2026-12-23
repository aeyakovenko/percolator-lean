import DeriveExit
import Percolator.Insurance.Audit.InsuranceDeposit
import OldDeposit
set_option autoImplicit false
/-! The old promises 1 to 9 and 11 of `Deposit`, from the new ones only. The called program obeys the Solana rules. -/
namespace Percolator.Insurance.Derive.DeriveDeposit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.InsuranceModule
open Percolator.Insurance.Audit DeriveExit
open Percolator.Insurance.Audit (insCpiOkL runInsCpiL InsReceiptView InsPoolView insMktMatchesPool)

abbrev Old := Percolator.Insurance.Old.Deposit
abbrev asD (d : Old) : Percolator.Insurance.Audit.Deposit :=
  asCall 10 (ms := d.metas) d.bounds (Nat.le_refl 10) d.isDeposit d.rules.1 d.rules.2
theorem doneD (d : Old) : (asD d).ok ↔ d.ok :=
  ok_iff (ms := d.metas) d.bounds (Nat.le_refl 10) d.isDeposit d.rules.1 d.rules.2

theorem nothing_left_out (new : Percolator.Insurance.Audit.Deposit.OnlyAndAlwaysIfAllowed) (c pid ms sg ix cpi linked)
    (bounds : AgaveTxBounds c ms sg ix) (some_ : 0 < ix.size) (op : byteArrayRead ix 0 = 1)
    (policy : CpiPolicyNested pid cpi) (unlinked : PinnedUnlinked linked)
    (ok : insCpiOkL c pid ms sg ix cpi linked = true) : ms.length = 10 ∧ 17 ≤ ix.size := by
  have count : ms.length = 10 :=
    new.1 _ ((ok_iff (n := 0) bounds (Nat.zero_le _) ⟨some_, op⟩ policy unlinked).mpr ok)
  have enough : 10 ≤ ms.length := Nat.le_of_eq count.symm
  exact ⟨count, ((new.2 _).1 ((ok_iff (n := 10) bounds enough ⟨some_, op⟩ policy unlinked).mpr ok)).1.2.1⟩

theorem fair_price (one : Percolator.Insurance.Audit.Deposit.OnlyAndAlwaysIfAllowed) (three : Percolator.Insurance.Audit.Deposit.PoolHasMore) :
    Percolator.Insurance.Old.Deposit.FairPrice := fun d ok => by
  have done := (doneD d).mpr ok
  obtain ⟨well, _, some_, least, _⟩ := (one.2 _).1 done
  obtain ⟨pool, sum, _, stays, _, _, tag⟩ := three _ done
  have p := well.2.2.2.2.2.2.1.1
  have now : d.after.acctOrEmpty d.pool.key = (asD d).pool.new :=
    account_now (ms := d.metas) d.bounds (Nat.le_refl 10) d.isDeposit d.rules.1 d.rules.2 done d.pool.key stays
  refine ⟨some_, least, fun there => ?_, ?_, ?_⟩
  · refine Nat.pos_of_ne_zero fun none => ?_
    change 0 < (if (asD d).total = 0 then _ else (asD d).amount * (asD d).total / (asD d).cash) at some_
    rw [ite_eq_right (show (asD d).total ≠ 0 from there), show (asD d).cash = 0 from none, Nat.div_zero] at some_
    exact Nat.lt_irrefl _ some_
  · unfold Percolator.Insurance.Old.Deposit.total Percolator.Insurance.Old.Deposit.poolAt
    rw [now]
    exact sum
  · unfold Percolator.Insurance.Old.Deposit.poolAt
    rw [now]
    have field {β : Type} (f : Rec.Pool → β) := congrArg f pool
    exact pool_eq (tag.trans p.2.2.2.symm) (field (·.bump)) (field (·.poolKind)) (field (·.cooldownSlots)) rfl
      (field (·.percolatorProg)) (field (·.dex)) (field (·.market)) (field (·.quoteMint))
      (field (·.withdrawDelaySlots)) (field (·.marketId))

theorem only_rounding (new : Percolator.Insurance.Audit.Deposit.OnlyRoundingIsLost) : Percolator.Insurance.Old.Deposit.OnlyRoundingIsLost :=
  fun d ok => new (asD d) ((doneD d).mpr ok)

theorem receipt_is_the_owners (one : Percolator.Insurance.Audit.Deposit.OnlyAndAlwaysIfAllowed) (four : Percolator.Insurance.Audit.Deposit.ReceiptHasMore) :
    Percolator.Insurance.Old.Deposit.ReceiptIsTheOwners := fun d ok => by
  have done := (doneD d).mpr ok
  obtain ⟨⟨_, _, _, signed, ⟨_, owned, size⟩, use, _⟩, _⟩ := (one.2 _).1 done
  obtain ⟨fields, sum, _, stays, own, long, tag⟩ := four _ done
  have now : d.after.acctOrEmpty d.receipt.key = (asD d).receipt.new :=
    account_now (ms := d.metas) d.bounds (Nat.le_refl 10) d.isDeposit d.rules.1 d.rules.2 done d.receipt.key stays
  have field {β : Type} (f : Rec.Receipt → β) := congrArg f fields
  refine ⟨signed, ?_, ?_, fun used => ?_, fun unused => ?_⟩
  · unfold Percolator.Insurance.Audit.RecBound
    dsimp only
    rw [now]
    exact ⟨own, long, tag, field (·.pool), field (·.owner)⟩
  · unfold Percolator.Insurance.Old.Deposit.shares Percolator.Insurance.Old.Deposit.receiptAt
    rw [now]
    exact sum
  · obtain first | ⟨mark, pool, owner⟩ := use
    · exact absurd first.1 used
    · exact ⟨owned, size, mark, pool, owner⟩
  · obtain ⟨_, sig, rest⟩ | second := use
    · exact ⟨sig, rest⟩
    · exact absurd (second.1.symm.trans unused) (by decide)

theorem right_market (one : Percolator.Insurance.Audit.Deposit.OnlyAndAlwaysIfAllowed) : Percolator.Insurance.Old.Deposit.RightMarket :=
  fun d ok => by
  obtain ⟨⟨_, _, _, _, _, _, ⟨p, dex, market, mint, core, other⟩, _⟩, ⟨_, named, active, front⟩, _⟩ :=
    (one.2 _).1 ((doneD d).mpr ok)
  exact ⟨⟨p.2.1, Nat.le_of_eq p.2.2.1.symm, p.2.2.2, core, dex, market, mint⟩, (matches_iff ..).mpr named, active,
    front, other⟩

theorem asks_core (one : Percolator.Insurance.Audit.Deposit.OnlyAndAlwaysIfAllowed) (two : Percolator.Insurance.Audit.Deposit.AsksCoreForPayment) :
    Percolator.Insurance.Old.Deposit.AsksCoreForPayment := fun d ok => by
  have done := (doneD d).mpr ok
  obtain ⟨differ, made, calls, is⟩ := two _ done
  refine ⟨differ, .inl ((one.2 _).1 done).1.2.2.2.2.2.2.2.2, made, ?_, is⟩
  obtain ⟨post, run⟩ := done
  refine ⟨post, run, ?_⟩
  unfold Attempt.calls at calls
  rw [run] at calls
  exact calls

theorem waiting_time_restarts (four : Percolator.Insurance.Audit.Deposit.ReceiptHasMore) :
    Percolator.Insurance.Old.Deposit.WaitingTimeRestarts := fun d ok => by
  have done := (doneD d).mpr ok
  obtain ⟨fields, _, _, stays, _⟩ := four _ done
  have now : d.after.acctOrEmpty d.receipt.key = (asD d).receipt.new :=
    account_now (ms := d.metas) d.bounds (Nat.le_refl 10) d.isDeposit d.rules.1 d.rules.2 done d.receipt.key stays
  unfold Percolator.Insurance.Old.Deposit.receiptAt
  dsimp only
  rw [now]
  have field {β : Type} (f : Rec.Receipt → β) := congrArg f fields
  exact DeriveCancel.view_eq rfl rfl rfl rfl (field (·.lastDepositSlot)) (field (·.pendingWithdrawShares))
    (field (·.withdrawUnlockSlot)) (field (·.startSlot)) (field (·.withdrawRequestSlot)) (field (·.exitCapPayout))
    (field (·.minShares))

theorem accounts_stay (three : Percolator.Insurance.Audit.Deposit.PoolHasMore) (four : Percolator.Insurance.Audit.Deposit.ReceiptHasMore) :
    Percolator.Insurance.Old.Deposit.AccountsStay := fun d ok a listed => by
  have done := (doneD d).mpr ok
  obtain ⟨_, _, ⟨l1, s1, z1⟩, stays1, _⟩ := three _ done
  obtain ⟨_, _, ⟨l2, s2, z2⟩, stays2, _⟩ := four _ done
  have now (k : Pubkey) (live : ((asD d).after.acctOrEmpty k).lamports ≠ 0) :
      d.after.acctOrEmpty k = (asD d).after.acctOrEmpty k :=
    account_now (ms := d.metas) d.bounds (Nat.le_refl 10) d.isDeposit d.rules.1 d.rules.2 done k live
  dsimp only
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · rw [now d.pool.key stays1]
    exact ⟨s1, z1, l1⟩
  · rw [now d.receipt.key stays2]
    exact ⟨s2, z2, l2⟩

theorem nothing_else_changes (six : Percolator.Insurance.Audit.Deposit.NothingElseOfOurs) :
    Percolator.Insurance.Old.Deposit.NothingElseChanges := fun d k a ok pool receipt get own live => by
  have done := (doneD d).mpr ok
  have was : d.c.acctOrEmpty k = a := by rw [Chain.acctOrEmpty, get]
  obtain ⟨same, more⟩ := six (asD d) k done pool receipt (show (d.c.acctOrEmpty k).owner = d.pid from was ▸ own)
  change (asD d).committed.acctOrEmpty k =
    { d.c.acctOrEmpty k with lamports := ((asD d).committed.acctOrEmpty k).lamports } at same
  change (d.c.acctOrEmpty k).lamports ≤ _ at more
  rw [was] at same more
  have live' : ((asD d).committed.acctOrEmpty k).lamports ≠ 0 := fun none => live (UInt64.le_antisymm
    (none ▸ more) (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)))
  have now := (old_after (n := 10) (ms := d.metas) d.bounds (Nat.le_refl 10) d.isDeposit d.rules.1 d.rules.2 done k).2
    live'
  change d.after.accts k = some ((asD d).committed.acctOrEmpty k) at now
  have here : d.after.acctOrEmpty k = (asD d).committed.acctOrEmpty k := by
    conv => lhs; unfold Chain.acctOrEmpty
    rw [now]
  dsimp only
  rw [here]
  exact ⟨(congrArg ChainAcct.owner same).trans own, (congrArg ChainAcct.data same :), more⟩

/-- The old `Refused` said this of one example. It holds for every deposit: refused while insurance cash is lent out,
    and refused when the vault is its own source. -/
theorem refused (one : Percolator.Insurance.Audit.Deposit.OnlyAndAlwaysIfAllowed)
    (two : Percolator.Insurance.Audit.Deposit.AsksCoreForPayment) (d : Old) :
    ((d.poolAt d.c).kind = 0 → d.market.insFronted ≠ 0 → ¬ d.ok) ∧ (d.src.key = d.vault.key → ¬ d.ok) :=
  ⟨fun kind lent ok => lent ((right_market one d ok).2.2.2.1 kind), fun same ok => (asks_core one two d ok).1 same⟩
end Percolator.Insurance.Derive.DeriveDeposit

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Derive.DeriveDeposit."
