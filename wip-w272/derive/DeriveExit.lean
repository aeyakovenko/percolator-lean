import OldCall
import Percolator.Insurance.Audit.InsuranceRequest
import Percolator.Insurance.Audit.InsuranceForfeit
import DeriveCancel
import LeanSVM.Verify.HandlerMeets
import Percolator.Insurance.Proofs.Records
import OldForfeit
set_option autoImplicit false
/-! The old promises of `Request` and `Forfeit`, from the new ones only. The called program obeys the Solana rules. -/
namespace Percolator.Insurance.Derive.DeriveExit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.InsuranceModule
open Percolator.Insurance.Audit
open Percolator.Insurance.Audit (insCpiOkL runInsCpiL InsReceiptView InsPoolView insMktMatchesPool insPoolNav)

theorem pool_eq {a b : InsPoolView} (h1 : a.magic = b.magic) (h2 : a.bump = b.bump) (h3 : a.kind = b.kind)
    (h4 : a.cooldown = b.cooldown) (h5 : a.totalShares = b.totalShares) (h6 : a.core = b.core) (h7 : a.dex = b.dex)
    (h8 : a.market = b.market) (h9 : a.quoteMint = b.quoteMint) (h10 : a.delay = b.delay)
    (h11 : a.marketId = b.marketId) : a = b := by
  cases a
  cases b
  simp_all

theorem sat_add (u v : UInt64) :
    (InsuranceModule.satAdd64 u v).toNat = min (u.toNat + v.toNat) (2 ^ 64 - 1) := by
  unfold InsuranceModule.satAdd64
  have hu := u.toNat_lt
  have hv := v.toNat_lt
  have most : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have sub : (0xFFFFFFFFFFFFFFFF - v : UInt64).toNat = 2 ^ 64 - 1 - v.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  split
  · next big =>
    have := UInt64.lt_iff_toNat_lt.mp big
    omega
  · next fit =>
    have : u.toNat ≤ (0xFFFFFFFFFFFFFFFF - v : UInt64).toNat :=
      Nat.le_of_not_lt fun more => fit (UInt64.lt_iff_toNat_lt.mpr more)
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega

/-! ### Requests -/
abbrev OldR := Percolator.Insurance.Old.Request
abbrev asR (d : OldR) (policy : CpiPolicyNested d.pid d.cpi) (unlinked : PinnedUnlinked d.linked) : Percolator.Insurance.Audit.Request :=
  asCall 4 (ms := d.metas) d.bounds (Nat.le_refl 4) d.isRequest policy unlinked
theorem doneR (d : OldR) (policy : CpiPolicyNested d.pid d.cpi) (unlinked : PinnedUnlinked d.linked) :
    (asR d policy unlinked).ok ↔ d.ok :=
  ok_iff (ms := d.metas) d.bounds (Nat.le_refl 4) d.isRequest policy unlinked

theorem matches_iff (c : Chain) (p m : Pubkey) : insMktMatchesPool c p m = true ↔
    (c.acctOrEmpty m).owner = (InsPoolView.readBytes (c.acctOrEmpty p).data).core ∧
    Percolator.Market.size.toNat ≤ (c.acctOrEmpty m).data.size ∧
    byteArrayReadU32 (c.acctOrEmpty m).data 0 = MAGIC_MARKET ∧
    (Percolator.Market.readBytes (c.acctOrEmpty m).data).marketId =
      (InsPoolView.readBytes (c.acctOrEmpty p).data).marketId := by
  unfold insMktMatchesPool
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]
  exact Iff.rfl

/-- Old 1, 2, 3: the count, the data length, who, and when. -/
theorem request_conditions (new : Percolator.Insurance.Audit.Request.Promises) (d : OldR) (policy : CpiPolicyNested d.pid d.cpi)
    (unlinked : PinnedUnlinked d.linked) (ok : d.ok) :
    9 ≤ d.ix.size ∧ d.owner.key ∈ d.sg ∧ d.Bound ∧ 0 < d.amount ∧ d.amount ≤ (d.receiptAt d.c).shares ∧
      d.pool0.delay ≠ 0 ∧ (d.receiptAt d.c).pending = 0 ∧ d.pool0.totalShares ≠ 0 ∧ 0 < d.worth := by
  obtain ⟨⟨_, long, _, signed, _, record, h1, h2, pool, h3⟩, market, h4, h5, h6, h7, h8, h9, _⟩ :=
    (new.1.2 _).mp ((doneR d policy unlinked).mpr ok)
  exact ⟨long, signed, ⟨⟨record.2.1, record.2.2.1, record.2.2.2, h1, h2⟩,
    ⟨pool.2.1, Nat.le_of_eq pool.2.2.1.symm, pool.2.2.2, rfl, rfl, h3, rfl⟩, (matches_iff ..).mpr market⟩,
    h4, h5, h8, h9, h6, h7⟩

theorem request_count (new : Percolator.Insurance.Audit.Request.Promises) (c pid ms sg ix cpi linked) (bounds : AgaveTxBounds c ms sg ix)
    (long : 0 < ix.size) (op : byteArrayRead ix 0 = 4) (policy : CpiPolicyNested pid cpi)
    (unlinked : PinnedUnlinked linked) (ok : insCpiOkL c pid ms sg ix cpi linked = true) : ms.length = 4 :=
  new.1.1 _ ((ok_iff (n := 0) bounds (Nat.zero_le _) ⟨long, op⟩ policy unlinked).mpr ok)

/-- Old 7. The pool must have exactly the size of a pool now. -/
theorem owner_can_request (new : Percolator.Insurance.Audit.Request.Promises) (d : OldR) (policy : CpiPolicyNested d.pid d.cpi)
    (unlinked : PinnedUnlinked d.linked) (long : 9 ≤ d.ix.size) (signed : d.owner.key ∈ d.sg) (bound : d.Bound)
    (exact_ : (d.c.acctOrEmpty d.pool.key).data.size = Rec.Pool.size.toNat)
    (apart : (d.metas.map TxAccMeta.key).Nodup) (writable : metaIsWritable d.metas d.receipt.key = true)
    (l1 : (d.c.acctOrEmpty d.pool.key).lamports ≠ 0) (l2 : (d.c.acctOrEmpty d.receipt.key).lamports ≠ 0)
    (h4 : 0 < d.amount) (h5 : d.amount ≤ (d.receiptAt d.c).shares) (h8 : d.pool0.delay ≠ 0)
    (h9 : (d.receiptAt d.c).pending = 0) (h6 : d.pool0.totalShares ≠ 0) (h7 : 0 < d.worth)
    (fits : d.worth < 2 ^ 64) (room : d.c.slot.toNat + d.pool0.delay.toNat < 2 ^ 64) : d.ok := by
  obtain ⟨⟨r1, r2, r3, r4, r5⟩, ⟨p1, _, p3, _, _, p6, _⟩, market⟩ := bound
  exact (doneR d policy unlinked).mp ((new.1.2 _).mpr ⟨⟨rfl, long, apart, signed, writable, ⟨l2, r1, r2, r3⟩, r4, r5,
    ⟨l1, p1, exact_, p3⟩, p6⟩, (matches_iff ..).mp market, h4, h5, h6, h7, h8, h9, fits, room⟩)

/-! ### Forfeit -/
abbrev OldF := Percolator.Insurance.Old.Forfeit
abbrev asF (d : OldF) (policy : CpiPolicyNested d.pid d.cpi) (unlinked : PinnedUnlinked d.linked) : Percolator.Insurance.Audit.Forfeit :=
  asCall 4 (ms := d.metas) d.bounds (Nat.le_refl 4) d.isForfeit policy unlinked
theorem doneF (d : OldF) (policy : CpiPolicyNested d.pid d.cpi) (unlinked : PinnedUnlinked d.linked) :
    (asF d policy unlinked).ok ↔ d.ok :=
  ok_iff (ms := d.metas) d.bounds (Nat.le_refl 4) d.isForfeit policy unlinked

/-- For any old-style call: an account that the call leaves with lamports is the same in both views. -/
theorem account_now {op : UInt8} {n : Nat} {c pid ms sg ix cpi linked} (bounds : AgaveTxBounds c ms sg ix)
    (enough : n ≤ ms.length) (opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op) (policy : CpiPolicyNested pid cpi)
    (unlinked : PinnedUnlinked linked) (ok : (asCall n bounds enough opcode policy unlinked).ok) (k : Pubkey)
    (live : ((asCall n bounds enough opcode policy unlinked).after.acctOrEmpty k).lamports ≠ 0) :
    (runInsCpiL c pid ms sg ix cpi linked).acctOrEmpty k =
      (asCall n bounds enough opcode policy unlinked).after.acctOrEmpty k := by
  have same := (asCall n bounds enough opcode policy unlinked).after_survivor ok live
  have get := (old_after bounds enough opcode policy unlinked ok k).2 (same ▸ live)
  rw [same]
  conv => lhs; unfold Chain.acctOrEmpty
  rw [get]

/-- For any old-style call: what `OnlyChanges` says, on the old chain. -/
theorem others_now {op : UInt8} {n : Nat} {c pid ms sg ix cpi linked} (bounds : AgaveTxBounds c ms sg ix)
    (enough : n ≤ ms.length) (opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op) (policy : CpiPolicyNested pid cpi)
    (unlinked : PinnedUnlinked linked) (ok : (asCall n bounds enough opcode policy unlinked).ok) (k : Pubkey)
    (only : (asCall n bounds enough opcode policy unlinked).committed.acctOrEmpty k = c.acctOrEmpty k)
    (live : (c.acctOrEmpty k).lamports ≠ 0) : (runInsCpiL c pid ms sg ix cpi linked).accts k = c.accts k := by
  have now := (old_after bounds enough opcode policy unlinked ok k).2
    (fun none => live ((congrArg ChainAcct.lamports only).symm.trans none))
  refine now.trans ((congrArg some only).trans ?_)
  cases get : c.accts k with
  | none => simp [Chain.acctOrEmpty, get] at live
  | some a => simp [Chain.acctOrEmpty, get]

/-- Old `worth` is the new one. -/
theorem worth_eq (d : OldF) (policy : CpiPolicyNested d.pid d.cpi) (unlinked : PinnedUnlinked d.linked) :
    (asF d policy unlinked).worth = d.worth := by
  have market : IsMarketOf (asF d policy unlinked).pool.before (asF d policy unlinked).mkt ↔
      insMktMatchesPool d.c d.pool.key d.mkt.key = true := (matches_iff ..).symm
  unfold Percolator.Insurance.Audit.Forfeit.worth Percolator.Insurance.Old.Forfeit.worth
  by_cases there : insMktMatchesPool d.c d.pool.key d.mkt.key = true
  · have nav : (insPoolNav d.c d.pool.key d.mkt.key).toNat =
        moneyBehind (asF d policy unlinked).pool.before (asF d policy unlinked).mkt.before := by
      unfold insPoolNav moneyBehind
      rw [ite_eq_left there]
      change (if ((asF d policy unlinked).pool.before.poolKind == 0) = true then
        InsuranceModule.satAdd64 (asF d policy unlinked).mkt.before.insurance (asF d policy unlinked).mkt.before.insFronted
        else (asF d policy unlinked).mkt.before.buffer).toNat = _
      by_cases kind : (asF d policy unlinked).pool.before.poolKind = 0
      · rw [ite_eq_left (beq_iff_eq.mpr kind), ite_eq_left kind]
        exact sat_add _ _
      · rw [ite_eq_right (fun h => kind (beq_iff_eq.mp h)), ite_eq_right kind]
    rw [ite_eq_left (market.mpr there), nav]
    rfl
  · have zero : (insPoolNav d.c d.pool.key d.mkt.key).toNat = 0 := by
      unfold insPoolNav
      rw [ite_eq_right there]
      rfl
    rw [ite_eq_right (fun h => there (market.mp h)), zero, Nat.mul_zero, Nat.zero_div]

/-- Old 1, 2, 3. -/
theorem forfeit_conditions (new : Percolator.Insurance.Audit.Forfeit.Promises) (d : OldF) (policy : CpiPolicyNested d.pid d.cpi)
    (unlinked : PinnedUnlinked d.linked) (ok : d.ok) :
    d.owner.key ∈ d.sg ∧ d.Bound ∧ 0 < (d.receiptAt d.c).shares ∧ d.worth = 0 := by
  obtain ⟨⟨_, _, signed, _, _, record, h1, h2, pool, h3⟩, h4, _, h6⟩ :=
    (new.1.2 _).mp ((doneF d policy unlinked).mpr ok)
  exact ⟨signed, ⟨⟨record.2.1, record.2.2.1, record.2.2.2, h1, h2⟩,
    pool.2.1, Nat.le_of_eq pool.2.2.1.symm, pool.2.2.2, rfl, rfl, h3, rfl⟩, h4, (worth_eq d policy unlinked) ▸ h6⟩

theorem forfeit_count (new : Percolator.Insurance.Audit.Forfeit.Promises) (c pid ms sg ix cpi linked) (bounds : AgaveTxBounds c ms sg ix)
    (long : 0 < ix.size) (op : byteArrayRead ix 0 = 6) (policy : CpiPolicyNested pid cpi)
    (unlinked : PinnedUnlinked linked) (ok : insCpiOkL c pid ms sg ix cpi linked = true) : ms.length = 4 :=
  new.1.1 _ ((ok_iff (n := 0) bounds (Nat.zero_le _) ⟨long, op⟩ policy unlinked).mpr ok)

/-- Old 8. The pool must have exactly the size of a pool now. -/
theorem owner_can_forfeit (new : Percolator.Insurance.Audit.Forfeit.Promises) (d : OldF) (policy : CpiPolicyNested d.pid d.cpi)
    (unlinked : PinnedUnlinked d.linked)
    (signed : d.owner.key ∈ d.sg) (bound : d.Bound) (apart : (d.metas.map TxAccMeta.key).Nodup)
    (exact_ : (d.c.acctOrEmpty d.pool.key).data.size = Rec.Pool.size.toNat)
    (both : ∀ a ∈ [d.pool, d.receipt], metaIsWritable d.metas a.key = true ∧ (d.c.acctOrEmpty a.key).lamports ≠ 0)
    (h4 : 0 < (d.receiptAt d.c).shares) (h5 : (d.receiptAt d.c).shares ≤ (d.poolAt d.c).totalShares)
    (h6 : d.worth = 0) : d.ok := by
  obtain ⟨⟨r1, r2, r3, r4, r5⟩, p1, _, p3, _, _, p6, _⟩ := bound
  obtain ⟨w1, l1⟩ := both _ (.head _)
  obtain ⟨w2, l2⟩ := both _ (.tail _ (.head _))
  exact (doneF d policy unlinked).mp ((new.1.2 _).mpr ⟨⟨rfl, apart, signed, w2, w1, ⟨l2, r1, r2, r3⟩, r4, r5,
    ⟨l1, p1, exact_, p3⟩, p6⟩, h4, h5, (worth_eq d policy unlinked).trans h6⟩)

/-! ### What the calls did, on the old chain -/

/-- Old 4 and 5 of `Request`. -/
theorem request_effects (new : Percolator.Insurance.Audit.Request.Promises) (d : OldR) (policy : CpiPolicyNested d.pid d.cpi)
    (unlinked : PinnedUnlinked d.linked) (ok : d.ok) :
    let r := d.receiptAt d.after
    r = { d.receiptAt d.c with
      pending := d.amount, requestSlot := d.c.slot, unlock := r.unlock, exitCap := r.exitCap } ∧
    r.unlock.toNat = d.c.slot.toNat + d.pool0.delay.toNat ∧ r.exitCap.toNat = d.worth ∧
    d.after.acctOrEmpty d.receipt.key = { d.c.acctOrEmpty d.receipt.key with
      data := (d.after.acctOrEmpty d.receipt.key).data } ∧
    (d.after.acctOrEmpty d.receipt.key).data.size = (d.c.acctOrEmpty d.receipt.key).data.size ∧
    (d.c.acctOrEmpty d.receipt.key).lamports ≠ 0 := by
  have done := (doneR d policy unlinked).mpr ok
  obtain ⟨_, ⟨live, same, size⟩, ⟨stays, _, _, tag⟩, _⟩ := new.2.2.1 _ done
  obtain ⟨queued, unlock, limit⟩ := new.2.1 _ done
  have was := ((new.1.2 _).mp done).1.2.2.2.2.2.1.2.2.2
  have now : d.after.acctOrEmpty d.receipt.key = (asR d policy unlinked).receipt.new :=
    account_now (ms := d.metas) d.bounds (Nat.le_refl 4) d.isRequest policy unlinked done d.receipt.key stays
  unfold Percolator.Insurance.Old.Request.receiptAt
  rw [now]
  have field {β : Type} (f : Rec.Receipt → β) := congrArg f queued
  exact ⟨DeriveCancel.view_eq (tag.trans was.symm) (field (·.shares)) (field (·.pool)) (field (·.owner))
    (field (·.lastDepositSlot)) (field (·.pendingWithdrawShares)) rfl (field (·.startSlot))
    (field (·.withdrawRequestSlot)) rfl (field (·.minShares)), unlock, limit, same, size, live⟩

/-- Old 6 of `Request`, for an address with lamports. -/
theorem request_others (new : Percolator.Insurance.Audit.Request.Promises) (d : OldR) (policy : CpiPolicyNested d.pid d.cpi)
    (unlinked : PinnedUnlinked d.linked) (ok : d.ok) (k : Pubkey) (other : k ≠ d.receipt.key)
    (live : (d.c.acctOrEmpty k).lamports ≠ 0) : d.after.accts k = d.c.accts k := by
  have done := (doneR d policy unlinked).mpr ok
  exact others_now (ms := d.metas) d.bounds (Nat.le_refl 4) d.isRequest policy unlinked done k
    ((new.2.2.1 _ done).1 k fun listed => other (List.mem_singleton.mp listed)) live

/-- Old 4, 5 and 6 of `Forfeit`. -/
theorem forfeit_effects (new : Percolator.Insurance.Audit.Forfeit.Promises) (d : OldF) (policy : CpiPolicyNested d.pid d.cpi)
    (unlinked : PinnedUnlinked d.linked) (ok : d.ok) :
    d.receiptAt d.after = { d.receiptAt d.c with
      shares := 0, minShares := 0, pending := 0, requestSlot := 0, unlock := 0, exitCap := 0 } ∧
    d.poolAt d.after = { d.poolAt d.c with totalShares := (d.poolAt d.after).totalShares } ∧
    (d.poolAt d.after).totalShares.toNat + (d.receiptAt d.c).shares.toNat = (d.poolAt d.c).totalShares.toNat ∧
    ∀ a ∈ [d.pool, d.receipt],
      d.after.acctOrEmpty a.key = { d.c.acctOrEmpty a.key with data := (d.after.acctOrEmpty a.key).data } ∧
      (d.after.acctOrEmpty a.key).data.size = (d.c.acctOrEmpty a.key).data.size ∧
      (d.c.acctOrEmpty a.key).lamports ≠ 0 := by
  have done := (doneF d policy unlinked).mpr ok
  obtain ⟨_, ⟨l1, s1, z1⟩, ⟨l2, s2, z2⟩, ⟨stays1, _, _, tag1⟩, ⟨stays2, _, _, tag2⟩, _⟩ := new.2.2.2.1 _ done
  have gone := new.2.1 _ done
  obtain ⟨pool, sum⟩ := new.2.2.1 _ done
  obtain ⟨⟨_, _, _, _, _, r, _, _, p, _⟩, _⟩ := (new.1.2 _).mp done
  have now1 : d.after.acctOrEmpty d.pool.key = (asF d policy unlinked).pool.new :=
    account_now (ms := d.metas) d.bounds (Nat.le_refl 4) d.isForfeit policy unlinked done d.pool.key stays1
  have now2 : d.after.acctOrEmpty d.receipt.key = (asF d policy unlinked).receipt.new :=
    account_now (ms := d.metas) d.bounds (Nat.le_refl 4) d.isForfeit policy unlinked done d.receipt.key stays2
  unfold Percolator.Insurance.Old.Forfeit.receiptAt Percolator.Insurance.Old.Forfeit.poolAt
  rw [now1, now2]
  have field {β : Type} (f : Rec.Receipt → β) := congrArg f gone
  have pfield {β : Type} (f : Rec.Pool → β) := congrArg f pool
  refine ⟨DeriveCancel.view_eq (tag2.trans r.2.2.2.symm) (field (·.shares)) (field (·.pool)) (field (·.owner))
    (field (·.lastDepositSlot)) (field (·.pendingWithdrawShares)) (field (·.withdrawUnlockSlot)) (field (·.startSlot))
    (field (·.withdrawRequestSlot)) (field (·.exitCapPayout)) (field (·.minShares)),
    pool_eq (tag1.trans p.2.2.2.symm) (pfield (·.bump)) (pfield (·.poolKind)) (pfield (·.cooldownSlots)) rfl
      (pfield (·.percolatorProg)) (pfield (·.dex)) (pfield (·.market)) (pfield (·.quoteMint))
      (pfield (·.withdrawDelaySlots)) (pfield (·.marketId)), sum, fun a listed => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · rw [now1]
    exact ⟨s1, z1, l1⟩
  · rw [now2]
    exact ⟨s2, z2, l2⟩

/-- Old 7 of `Forfeit`, for an address with lamports. -/
theorem forfeit_others (new : Percolator.Insurance.Audit.Forfeit.Promises) (d : OldF) (policy : CpiPolicyNested d.pid d.cpi)
    (unlinked : PinnedUnlinked d.linked) (ok : d.ok) (k : Pubkey) (h1 : k ≠ d.pool.key) (h2 : k ≠ d.receipt.key)
    (live : (d.c.acctOrEmpty k).lamports ≠ 0) : d.after.accts k = d.c.accts k := by
  have done := (doneF d policy unlinked).mpr ok
  refine others_now (ms := d.metas) d.bounds (Nat.le_refl 4) d.isForfeit policy unlinked done k
    ((new.2.2.2.1 _ done).1 k fun listed => ?_) live
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  exact listed.elim h1 h2
end Percolator.Insurance.Derive.DeriveExit

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Derive.DeriveExit."
