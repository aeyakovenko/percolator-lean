import DeriveExit
set_option autoImplicit false
/-! The old examples of `Request`, `Cancel` and `Forfeit`, and `RequestOrForfeit`, from the new promises only. -/
namespace Percolator.Insurance.Derive.DeriveRest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.InsuranceModule
open Percolator.Insurance.Audit DeriveExit

abbrev OldC := Percolator.Insurance.Old.Cancel

theorem four {ms : List TxAccMeta} (count : ms.length = 4) : ∃ p r o m, ms = [p, r, o, m] := by
  match ms, count with
  | [p, r, o, m], _ => exact ⟨p, r, o, m, rfl⟩
theorem two {ms : List TxAccMeta} (count : ms.length = 2) : ∃ r o, ms = [r, o] := by
  match ms, count with
  | [r, o], _ => exact ⟨r, o, rfl⟩

theorem ok_request (new : Request.Promises) (c pid sg ix cpi linked returns) (p r o m : TxAccMeta) (enough fits opcode policy unlinked)
    (allowed : Request.Allowed ⟨c, pid, sg, ix, [p, r, o, m], cpi, linked, returns, enough, fits, opcode, policy, unlinked⟩) :
    Percolator.Insurance.Old.Request.ok ⟨c, pid, sg, ix, cpi, linked, p, r, o, m, fits, opcode⟩ := by
  refine (doneR ⟨c, pid, sg, ix, cpi, linked, p, r, o, m, fits, opcode⟩ policy unlinked).mp ((new.1.2 _).mpr ?_)
  exact allowed

theorem old_request (new : Request.Promises) (d : Request) (ok : d.ok) : ∃ o : Percolator.Insurance.Old.Request, o.ok ∧ o.c = d.c ∧
    o.pool.key = d.pool.key ∧ o.mkt.key = d.mkt.key := by
  have allowed := (new.1.2 _).mp ok
  have count : d.metas.length = 4 := allowed.1.1
  clear ok
  obtain ⟨c, pid, sg, ix, metas, cpi, linked, returns, enough, fits, opcode, policy, unlinked⟩ := d
  obtain ⟨p, r, o, m, eq⟩ := four count
  dsimp only at eq
  subst eq
  exact ⟨⟨c, pid, sg, ix, cpi, linked, p, r, o, m, fits, opcode⟩, ok_request new _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ allowed,
    rfl, rfl, rfl⟩

theorem ok_forfeit (new : Forfeit.Promises) (c pid sg ix cpi linked returns) (p r o m : TxAccMeta) (enough fits opcode policy unlinked)
    (allowed : Forfeit.Allowed ⟨c, pid, sg, ix, [p, r, o, m], cpi, linked, returns, enough, fits, opcode, policy, unlinked⟩) :
    Percolator.Insurance.Old.Forfeit.ok ⟨c, pid, sg, ix, cpi, linked, p, r, o, m, fits, opcode⟩ := by
  refine (doneF ⟨c, pid, sg, ix, cpi, linked, p, r, o, m, fits, opcode⟩ policy unlinked).mp ((new.1.2 _).mpr ?_)
  exact allowed

theorem old_forfeit (new : Forfeit.Promises) (d : Forfeit) (ok : d.ok) : ∃ o : Percolator.Insurance.Old.Forfeit, o.ok ∧ o.c = d.c ∧
    o.pool.key = d.pool.key ∧ o.mkt.key = d.mkt.key := by
  have allowed := (new.1.2 _).mp ok
  have count : d.metas.length = 4 := allowed.1.1
  clear ok
  obtain ⟨c, pid, sg, ix, metas, cpi, linked, returns, enough, fits, opcode, policy, unlinked⟩ := d
  obtain ⟨p, r, o, m, eq⟩ := four count
  dsimp only at eq
  subst eq
  exact ⟨⟨c, pid, sg, ix, cpi, linked, p, r, o, m, fits, opcode⟩, ok_forfeit new _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ allowed,
    rfl, rfl, rfl⟩

theorem request_works (new : Request.Promises) : Percolator.Insurance.Old.Request.Works := by
  obtain ⟨⟨d, ok, kind, lent⟩, e, okE, kindE⟩ := new.2.2.2
  obtain ⟨o, okO, hc, hp, hm⟩ := old_request new d ok
  obtain ⟨q, okQ, hcQ, hpQ, _⟩ := old_request new e okE
  refine ⟨⟨o, okO, ?_, ?_⟩, q, okQ, ?_⟩
  · unfold Percolator.Insurance.Old.Request.pool0
    rw [hc, hp]
    exact kind
  · unfold Percolator.Insurance.Old.Request.market
    rw [hc, hm]
    exact lent
  · unfold Percolator.Insurance.Old.Request.pool0
    rw [hcQ, hpQ]
    exact kindE

theorem cancel_works (new : Cancel.Promises) : Percolator.Insurance.Old.Cancel.Works := by
  obtain ⟨d, ok, some_⟩ := new.2.2.2
  have allowed := (new.1.2 _).mp ok
  have count : d.metas.length = 2 := allowed.1
  clear ok
  obtain ⟨c, pid, sg, ix, metas, cpi, linked, returns, enough, fits, opcode, policy, unlinked⟩ := d
  obtain ⟨r, o, eq⟩ := two count
  dsimp only at eq
  subst eq
  exact ⟨⟨c, pid, sg, ix, cpi, linked, r, o, fits, opcode⟩,
      (DeriveCancel.done_iff ⟨c, pid, sg, ix, cpi, linked, r, o, fits, opcode⟩ policy unlinked).mp ((new.1.2 _).mpr allowed), some_⟩

theorem forfeit_works (new : Forfeit.Promises) : Percolator.Insurance.Old.Forfeit.Works := by
  obtain ⟨⟨d, ok, gone⟩, e, okE, market⟩ := new.2.2.2.2.1
  obtain ⟨o, okO, hc, _, hm⟩ := old_forfeit new d ok
  obtain ⟨q, okQ, hcQ, hpQ, hmQ⟩ := old_forfeit new e okE
  refine ⟨⟨o, okO, ?_⟩, q, okQ, ?_⟩
  · rw [hc, hm]
    exact gone
  · rw [hcQ, hpQ, hmQ]
    exact (matches_iff ..).mpr market

/-- Both attempts, seen as new ones, in the words of the old promise. The pool has exactly the size of a pool. -/
theorem request_or_forfeit (new : Forfeit.Promises) (f : OldF) (r : OldR)
    (pf : CpiPolicyNested f.pid f.cpi) (uf : PinnedUnlinked f.linked) (pr : CpiPolicyNested r.pid r.cpi)
    (ur : PinnedUnlinked r.linked) (exact_ : (f.c.acctOrEmpty f.pool.key).data.size = Rec.Pool.size.toNat)
    (same : f.SameAs r) (signedF : f.owner.key ∈ f.sg) (signedR : r.owner.key ∈ r.sg) (bound : f.Bound)
    (apart : (f.metas.map TxAccMeta.key).Nodup)
    (both : ∀ a ∈ [f.pool, f.receipt], metaIsWritable f.metas a.key = true ∧ (f.c.acctOrEmpty a.key).lamports ≠ 0)
    (writable : metaIsWritable r.metas r.receipt.key = true) (long : 9 ≤ r.ix.size)
    (all : r.amount = (f.receiptAt f.c).shares) (h1 : 0 < (f.receiptAt f.c).shares)
    (h2 : (f.receiptAt f.c).shares ≤ (f.poolAt f.c).totalShares) (h3 : (f.receiptAt f.c).pending = 0)
    (h4 : 0 < (f.poolAt f.c).delay) (h5 : f.c.slot.toNat + (f.poolAt f.c).delay.toNat < 2 ^ 64) : r.ok ↔ ¬ f.ok := by
  obtain ⟨rc, rpid, rsg, rix, rcpi, rlinked, rp, rr, ro, rm, rbounds, rop⟩ := r
  obtain ⟨fc, fpid, fsg, fix_, fcpi, flinked, fp, fr, fo, fm, fbounds, fop⟩ := f
  simp only [Percolator.Insurance.Old.Forfeit.SameAs, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, kp, kr, ko, km⟩ := same
  obtain ⟨⟨r1, r2, r3, r4, r5⟩, p1, _, p3, _, _, p6, _⟩ := bound
  obtain ⟨w1, l1⟩ := both _ (.head _)
  obtain ⟨w2, l2⟩ := both _ (.tail _ (.head _))
  have keys : ([rp, rr, ro, rm] : List TxAccMeta).map TxAccMeta.key = [fp, fr, fo, fm].map TxAccMeta.key := by
    simp only [List.map_cons, List.map_nil, kp, kr, ko, km]
  rw [← doneR _ pr ur, ← doneF _ pf uf]
  refine new.2.2.2.2.2.1 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · change (rc, rpid, rp.key, rr.key, ro.key, rm.key) = (rc, rpid, fp.key, fr.key, fo.key, fm.key)
    rw [kp, kr, ko, km]
  · exact ⟨rfl, apart, signedF, w2, w1, ⟨l2, r1, r2, r3⟩, r4, r5, ⟨l1, p1, exact_, p3⟩, p6⟩
  · refine ⟨rfl, long, ?_, signedR, writable, ?_, ?_, ?_, ?_, ?_⟩
    · change (List.map TxAccMeta.key [rp, rr, ro, rm]).Nodup
      rw [keys]
      exact apart
    · change IsRecord (rc.acctOrEmpty rr.key) _ _ _
      rw [kr]
      exact ⟨l2, r1, r2, r3⟩
    · change (Rec.Receipt.readBytes (rc.acctOrEmpty rr.key).data).pool = rp.key
      rw [kr, kp]
      exact r4
    · change (Rec.Receipt.readBytes (rc.acctOrEmpty rr.key).data).owner = ro.key
      rw [kr, ko]
      exact r5
    · change IsRecord (rc.acctOrEmpty rp.key) _ _ _
      rw [kp]
      exact ⟨l1, p1, exact_, p3⟩
    · change (Rec.Pool.readBytes (rc.acctOrEmpty rp.key).data).market = rm.key
      rw [kp, km]
      exact p6
  · change byteArrayReadU64 rix 1 = (Rec.Receipt.readBytes (rc.acctOrEmpty rr.key).data).shares
    rw [kr]
    exact all
  · exact lt_of_lt_of_eq h1 all.symm
  · change byteArrayReadU64 rix 1 ≤ (Rec.Pool.readBytes (rc.acctOrEmpty rp.key).data).totalShares
    rw [kp]
    exact le_of_eq_of_le all h2
  · change (Rec.Receipt.readBytes (rc.acctOrEmpty rr.key).data).pendingWithdrawShares = 0
    rw [kr]
    exact h3
  · change (Rec.Pool.readBytes (rc.acctOrEmpty rp.key).data).withdrawDelaySlots ≠ 0
    rw [kp]
    exact UInt64.pos_iff_ne_zero.mp h4
  · change rc.slot.toNat + (Rec.Pool.readBytes (rc.acctOrEmpty rp.key).data).withdrawDelaySlots.toNat < _
    rw [kp]
    exact h5

/-- Shares that a request accepts are worth something, so the same accounts allow no Forfeit. -/
theorem not_both (f : Forfeit) (q : Request) (sc : f.c = q.c) (kp : f.pool.key = q.pool.key)
    (kr : f.receipt.key = q.receipt.key) (km : f.mkt.key = q.mkt.key) (can : q.Allowed) : f.worth ≠ 0 := by
  have pool : f.pool.before = q.pool.before := by
    change Rec.Pool.readBytes (f.c.acctOrEmpty f.pool.key).data = Rec.Pool.readBytes (q.c.acctOrEmpty q.pool.key).data
    rw [sc, kp]
  have receipt : f.receipt.before = q.receipt.before := by
    change Rec.Receipt.readBytes (f.c.acctOrEmpty f.receipt.key).data =
      Rec.Receipt.readBytes (q.c.acctOrEmpty q.receipt.key).data
    rw [sc, kr]
  have mkt : f.mkt.old = q.mkt.old := by
    change f.c.acctOrEmpty f.mkt.key = q.c.acctOrEmpty q.mkt.key
    rw [sc, km]
  have now : f.mkt.before = q.mkt.before := congrArg (fun a : ChainAcct => Percolator.Core.Rec.Market.readBytes a.data) mkt
  obtain ⟨_, market, _, most, _, some_, _⟩ := can
  have there : IsMarketOf f.pool.before f.mkt := by
    unfold IsMarketOf at market ⊢
    rw [pool, mkt, now]
    exact market
  unfold Forfeit.worth
  rw [ite_eq_left there, pool, receipt, now]
  unfold Request.worth at some_
  exact Nat.ne_of_gt (Nat.lt_of_lt_of_le some_
    (Nat.div_le_div_right (Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp most))))

/-- The example: the same accounts as the request, with the data of a Forfeit. -/
theorem lent_is_not_lost (newR : Request.Promises) (new : Forfeit.Promises) :
    Percolator.Insurance.Old.Forfeit.LentIsNotLost := by
  obtain ⟨_, d, _, none_, ok, _⟩ := new.2.2.2.2.2.2
  have allowed := (newR.1.2 _).mp ok
  have count : d.metas.length = 4 := allowed.1.1
  clear ok
  obtain ⟨c, pid, sg, ix, metas, cpi, linked, returns, enough, fits, opcode, policy, unlinked⟩ := d
  obtain ⟨p, r, o, m, eq⟩ := four count
  dsimp only at eq
  subst eq
  let f : OldF := ⟨c, pid, sg, ⟨#[6]⟩, cpi, linked, p, r, o, m,
    ⟨fits.1, fits.2.1, Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left
      (show 1 ≤ ix.size from opcode.1) _) _) fits.2.2⟩, by decide, by decide⟩
  let q : OldR := ⟨c, pid, sg, ix, cpi, linked, p, r, o, m, fits, opcode⟩
  refine ⟨f, q, rfl, none_, ok_request newR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ allowed, fun gone => ?_⟩
  obtain ⟨_, _, _, zero⟩ := (new.1.2 _).mp ((doneF f policy unlinked).mpr gone)
  exact not_both _ _ rfl rfl rfl rfl allowed zero

end Percolator.Insurance.Derive.DeriveRest

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Derive.DeriveRest."
