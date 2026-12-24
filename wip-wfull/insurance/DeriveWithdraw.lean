import OldWithdraw
import Percolator.Insurance.Proofs.Records
set_option autoImplicit false
/-! The old statements about `Withdraw`, from the new promises only. -/
namespace Percolator.Insurance.Derive.DeriveWithdraw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.InsuranceModule
open Percolator.Insurance.Audit
open Percolator.Insurance.Audit (insCpiOkL runInsCpiL InsReceiptView InsPoolView PoolBound RecBound)
open Percolator.Insurance.Old.Withdraw (Matches cash payout)
open Percolator.Core.Audit (marketAt)

theorem pool_eq {a b : InsPoolView} (h1 : a.magic = b.magic) (h2 : a.bump = b.bump) (h3 : a.kind = b.kind)
    (h4 : a.cooldown = b.cooldown) (h5 : a.totalShares = b.totalShares) (h6 : a.core = b.core) (h7 : a.dex = b.dex)
    (h8 : a.market = b.market) (h9 : a.quoteMint = b.quoteMint) (h10 : a.delay = b.delay)
    (h11 : a.marketId = b.marketId) : a = b := by
  cases a
  cases b
  simp_all
theorem view_eq {a b : InsReceiptView} (h1 : a.magic = b.magic) (h2 : a.shares = b.shares) (h3 : a.pool = b.pool)
    (h4 : a.owner = b.owner) (h5 : a.depositSlot = b.depositSlot) (h6 : a.pending = b.pending)
    (h7 : a.unlock = b.unlock) (h8 : a.startSlot = b.startSlot) (h9 : a.requestSlot = b.requestSlot)
    (h10 : a.exitCap = b.exitCap) (h11 : a.minShares = b.minShares) : a = b := by
  cases a
  cases b
  simp_all

variable {kind : PoolKind} (d : Percolator.Insurance.Audit.Withdraw kind)

/-- The cash that the old text means. -/
theorem cash_eq (byte : d.pool.before.poolKind = kind.byte) (named : IsMarketOf d.pool.before d.mkt) :
    (cash d.c d.pool.key d.mkt.key).toNat = d.cash := by
  have is : Matches d.c d.pool.key d.mkt.key := named
  unfold cash
  rw [ite_eq_left is]
  have byte' : (InsPoolView.readBytes (d.c.acctOrEmpty d.pool.key).data).kind = kind.byte := byte
  dsimp only
  rw [byte']
  cases kind <;> rfl

theorem part_fits {a b n : Nat} (le : a ≤ n) (_ : 0 < n) : a * b / n ≤ b :=
  Nat.div_le_of_le_mul (Nat.mul_le_mul_right b le)

/-- The payout that the old text means. -/
theorem payout_eq (byte : d.pool.before.poolKind = kind.byte) (named : IsMarketOf d.pool.before d.mkt) (due : d.Due) :
    (payout d.c d.pool.key d.receipt.key d.mkt.key (byteArrayReadU64 d.ix 1)).toNat = d.payout := by
  obtain ⟨some_, few, held, _, wait⟩ := due
  have total : d.total ≠ 0 := by omega
  have all : d.shares ≤ d.total := Nat.le_trans few held
  have cashEq := cash_eq d byte named
  have small : d.cash < 2 ^ 64 := cashEq ▸ (cash d.c d.pool.key d.mkt.key).toNat_lt
  have live : (UInt64.ofNat (floorMulDivNat (byteArrayReadU64 d.ix 1).toNat (cash d.c d.pool.key d.mkt.key).toNat
      (InsPoolView.readBytes (d.c.acctOrEmpty d.pool.key).data).totalShares.toNat)).toNat =
      d.shares * d.cash / d.total := by
    rw [cashEq]
    unfold floorMulDivNat
    rw [ite_eq_right (show ¬ (InsPoolView.readBytes (d.c.acctOrEmpty d.pool.key).data).totalShares.toNat = 0 from total)]
    exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (part_fits all (Nat.pos_of_ne_zero total)) small)
  unfold payout Percolator.Insurance.Audit.Withdraw.payout
  dsimp only
  by_cases waits : d.waits
  · have ask := (wait waits).1
    have delay : (InsPoolView.readBytes (d.c.acctOrEmpty d.pool.key).data).delay > 0 :=
      UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun none => waits (UInt64.toNat_inj.mp none))
    have asked : d.requested ≠ 0 := by omega
    have limit : (UInt64.ofNat (floorMulDivNat (byteArrayReadU64 d.ix 1).toNat
        (InsReceiptView.readBytes (d.c.acctOrEmpty d.receipt.key).data).exitCap.toNat
        (InsReceiptView.readBytes (d.c.acctOrEmpty d.receipt.key).data).pending.toNat)).toNat =
        d.shares * d.receipt.before.exitCapPayout.toNat / d.requested := by
      unfold floorMulDivNat
      rw [ite_eq_right (show ¬ (InsReceiptView.readBytes (d.c.acctOrEmpty d.receipt.key).data).pending.toNat = 0 from asked)]
      exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (part_fits ask (Nat.pos_of_ne_zero asked))
        d.receipt.before.exitCapPayout.toNat_lt)
    rw [ite_eq_left delay, ite_eq_left waits]
    split
    · next le =>
      rw [UInt64.le_iff_toNat_le, live, limit] at le
      rw [live, Nat.min_eq_left le]
    · next more =>
      rw [UInt64.le_iff_toNat_le, live, limit] at more
      rw [limit, Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_le more))]
  · have delay : ¬ (InsPoolView.readBytes (d.c.acctOrEmpty d.pool.key).data).delay > 0 := fun more =>
      waits fun none => by
        rw [show (InsPoolView.readBytes (d.c.acctOrEmpty d.pool.key).data).delay = 0 from none] at more
        exact absurd more (by decide)
    rw [ite_eq_right delay, ite_eq_right waits, ite_eq_left, live]
    rw [UInt64.le_iff_toNat_le]
    exact Nat.le_of_lt_succ (UInt64.toNat_lt _)

theorem lt_iff_ne (x : UInt64) : 0 < x ↔ x ≠ 0 := by
  rw [UInt64.lt_iff_toNat_lt]
  exact ⟨fun h e => by simp [e] at h, fun h => Nat.pos_of_ne_zero fun e => h (UInt64.toNat_inj.mp e)⟩

/-- The pool after the call, in the old words. -/
theorem pool_after (new : Percolator.Insurance.Audit.Withdraw.Promises) (ok : d.ok) :
    InsPoolView.readBytes d.pool.new.data =
      withdrawnPool (byteArrayReadU64 d.ix 1) (InsPoolView.readBytes d.pool.old.data) := by
  obtain ⟨formed, _⟩ := (new.1.2 d).1 ok
  obtain ⟨_, _, _, _, _, _, _, p, _⟩ := formed
  obtain ⟨pool, sum, _, _, _, _, tag⟩ := new.2.2.1 d ok
  have field {β : Type} (f : Rec.Pool → β) := congrArg f pool
  refine pool_eq (tag.trans p.2.2.2.symm) (field (·.bump)) (field (·.poolKind)) (field (·.cooldownSlots)) ?_
    (field (·.percolatorProg)) (field (·.dex)) (field (·.market)) (field (·.quoteMint)) (field (·.withdrawDelaySlots))
    (field (·.marketId))
  change d.pool.after.totalShares = d.pool.before.totalShares - byteArrayReadU64 d.ix 1
  unfold Withdraw.shares Withdraw.total at sum
  rw [← UInt64.toNat_inj, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
  omega

/-- The receipt after the call, in the old words. -/
theorem receipt_after (new : Percolator.Insurance.Audit.Withdraw.Promises) (ok : d.ok) :
    InsReceiptView.readBytes d.receipt.new.data = withdrawnReceipt (InsPoolView.readBytes d.pool.old.data)
      (byteArrayReadU64 d.ix 1) (InsReceiptView.readBytes d.receipt.old.data) := by
  obtain ⟨⟨_, _, _, _, r, _⟩, _, ⟨some_, _, _, _, wait⟩, _⟩ := (new.1.2 d).1 ok
  obtain ⟨sum, _, ⟨_, _, _, tag⟩, quick, slow⟩ := new.2.2.2.1 d ok
  have shares : d.receipt.after.shares = d.receipt.before.shares - byteArrayReadU64 d.ix 1 := by
    unfold Withdraw.shares at sum
    rw [← UInt64.toNat_inj, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    omega
  have least : min d.receipt.before.minShares d.receipt.after.shares =
      if d.receipt.after.shares == 0 then 0 else
        if d.receipt.before.minShares <= d.receipt.after.shares then d.receipt.before.minShares else
          d.receipt.after.shares := by
    by_cases none : d.receipt.after.shares = 0
    · rw [none]
      simp only [beq_self_eq_true, ite_true]
      exact UInt64.toNat_inj.mp (by
        change (if _ then _ else _ : UInt64).toNat = _
        split
        · next le => exact Nat.le_zero.mp (UInt64.le_iff_toNat_le.mp le)
        · rfl)
    · rw [ite_eq_right (by simpa using none)]
      rfl
  have marker := tag.trans r.2.2.2.symm
  by_cases waits : d.waits
  · obtain ⟨left, all, limit⟩ := slow waits
    have delay : (InsPoolView.readBytes d.pool.old.data).delay > 0 := (lt_iff_ne _).mpr waits
    have pending : d.receipt.after.pendingWithdrawShares =
        d.receipt.before.pendingWithdrawShares - byteArrayReadU64 d.ix 1 := by
      unfold Withdraw.shares Withdraw.requested at left
      rw [← UInt64.toNat_inj, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
      omega
    have few := (wait waits).1
    have asked : d.requested ≠ 0 := by omega
    have part : d.shares * d.receipt.before.exitCapPayout.toNat / d.requested ≤ d.receipt.before.exitCapPayout.toNat :=
      part_fits few (Nat.pos_of_ne_zero asked)
    have cap : d.receipt.after.exitCapPayout = if d.receipt.after.pendingWithdrawShares == 0 then 0 else
        d.receipt.before.exitCapPayout - UInt64.ofNat (floorMulDivNat (byteArrayReadU64 d.ix 1).toNat
          d.receipt.before.exitCapPayout.toNat d.receipt.before.pendingWithdrawShares.toNat) := by
      have small : (UInt64.ofNat (floorMulDivNat (byteArrayReadU64 d.ix 1).toNat
          d.receipt.before.exitCapPayout.toNat d.receipt.before.pendingWithdrawShares.toNat)).toNat =
          d.shares * d.receipt.before.exitCapPayout.toNat / d.requested := by
        unfold floorMulDivNat
        rw [ite_eq_right (show ¬ d.receipt.before.pendingWithdrawShares.toNat = 0 from asked)]
        exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt part d.receipt.before.exitCapPayout.toNat_lt)
      rw [← UInt64.toNat_inj, limit]
      by_cases gone : d.receipt.after.pendingWithdrawShares = 0
      · simp only [gone, beq_self_eq_true, ite_true]
        rfl
      · rw [ite_eq_right gone, ite_eq_right (by simpa using gone),
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (small ▸ part)), small]
    have field {β : Type} (f : Rec.Receipt → β) := congrArg f all
    have slot (x : UInt64) : (if d.receipt.after.pendingWithdrawShares = 0 then 0 else x) =
        if (decide ((InsPoolView.readBytes d.pool.old.data).delay > 0) &&
          d.receipt.after.pendingWithdrawShares == 0) = true then 0 else x := by
      simp only [delay, decide_true, Bool.true_and, beq_iff_eq]
    unfold withdrawnReceipt
    dsimp only
    refine view_eq marker shares (field (·.pool)) (field (·.owner)) (field (·.lastDepositSlot)) ?_ ?_
      (field (·.startSlot)) ?_ ?_ ?_
    · dsimp only
      rw [ite_eq_left delay]
      exact pending
    · dsimp only
      rw [ite_eq_left delay]
      exact (field (·.withdrawUnlockSlot)).trans ((slot _).trans (by rw [pending]; rfl))
    · dsimp only
      rw [ite_eq_left delay]
      exact (field (·.withdrawRequestSlot)).trans ((slot _).trans (by rw [pending]; rfl))
    · dsimp only
      rw [ite_eq_left delay, ite_eq_left delay]
      exact cap.trans (by rw [pending]; rfl)
    · exact (field (·.minShares)).trans (least.trans (by rw [shares]; rfl))
  · have all := quick waits
    have delay : ¬ (InsPoolView.readBytes d.pool.old.data).delay > 0 := fun more => waits ((lt_iff_ne _).mp more)
    have field {β : Type} (f : Rec.Receipt → β) := congrArg f all
    unfold withdrawnReceipt
    dsimp only
    refine view_eq marker shares (field (·.pool)) (field (·.owner)) (field (·.lastDepositSlot)) ?_ ?_
      (field (·.startSlot)) ?_ ?_ ?_
    · dsimp only
      rw [ite_eq_right delay]
      exact field (·.pendingWithdrawShares)
    · dsimp only
      simp only [delay, decide_false, Bool.false_and, ite_false]
      exact field (·.withdrawUnlockSlot)
    · dsimp only
      simp only [delay, decide_false, Bool.false_and, ite_false]
      exact field (·.withdrawRequestSlot)
    · dsimp only
      rw [ite_eq_right delay]
      exact field (·.exitCapPayout)
    · exact (field (·.minShares)).trans (least.trans (by rw [shares]; rfl))

theorem ten {ms : List TxAccMeta} (count : ms.length = 10) :
    ∃ a b c d e f g h i j, ms = [a, b, c, d, e, f, g, h, i, j] := by
  match ms, count with
  | [a, b, c, d, e, f, g, h, i, j], _ => exact ⟨a, b, c, d, e, f, g, h, i, j, rfl⟩

theorem cash_only_and_bounds (new : Percolator.Insurance.Audit.Withdraw.Promises) :
    Percolator.Insurance.Old.Withdraw.CashOnlyAndBounds := by
  intro kind c pid ms sg ix cpi linked bounds policy unlinked some_ op ok
  have count : ms.length = 10 := new.1.1 kind _
    ((ok_iff (n := 0) bounds (Nat.zero_le _) ⟨some_, op⟩ policy unlinked).mpr ok)
  obtain ⟨pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core, rfl⟩ := ten count
  have enough : 10 ≤ [pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core].length := Nat.le_refl 10
  let d : Percolator.Insurance.Audit.Withdraw kind := asCall 10 bounds enough ⟨some_, op⟩ policy unlinked
  have done : d.ok := (ok_iff (n := 10) bounds enough ⟨some_, op⟩ policy unlinked).mpr ok
  obtain ⟨formed, lives, due, least, enough'⟩ := (new.1.2 d).1 done
  obtain ⟨_, long, _, signed, r, r1, r2, p, p1, p2, p3, p4, _, byte, _⟩ := formed
  have cashEq : (cash c pool.key mkt.key).toNat = d.cash := cash_eq d byte lives.2
  have payEq : (payout c pool.key receipt.key mkt.key (byteArrayReadU64 ix 1)).toNat = d.payout :=
    payout_eq d byte lives.2 due
  obtain ⟨atMost, stay⟩ := new.2.2.2.2.1 d done
  obtain ⟨h1, h2, h3, h4, h5⟩ := due
  obtain ⟨_, _, _, livePool, _⟩ := new.2.2.1 d done
  obtain ⟨_, _, ⟨liveReceipt, _⟩, _⟩ := new.2.2.2.1 d done
  have here (k : Pubkey) (live : (d.after.acctOrEmpty k).lamports ≠ 0) :
      (runInsCpiL c pid [pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core] sg ix cpi linked).accts k = some (d.after.acctOrEmpty k) := by
    have same := d.after_survivor done live
    rw [same]
    exact (old_after (n := 10) bounds enough ⟨some_, op⟩ policy unlinked done k).2 (same ▸ live)
  have total : d.total ≠ 0 := by omega
  have floor (a b : Nat) : floorMulDivNat a b (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares.toNat =
      a * b / d.total := ite_eq_right (show ¬ d.total = 0 from total)
  refine ⟨pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core, d.pool.new, d.receipt.new, rfl, long, signed,
    ⟨p.2.1, Nat.le_of_eq p.2.2.1.symm, p.2.2.2, p4, p2, p1, p3⟩, ⟨r.2.1, r.2.2.1, r.2.2.2, r1, r2⟩,
    UInt64.lt_iff_toNat_lt.mpr h1, UInt64.le_iff_toNat_le.mpr h2, UInt64.le_iff_toNat_le.mpr h3,
    fun more => h4 ((lt_iff_ne _).mp more), fun more => ?_, ?_, ?_, fun none => ?_, ?_, ?_, ?_,
    here _ livePool, here _ liveReceipt, pool_after d new done, receipt_after d new done⟩
  · obtain ⟨few, over⟩ := h5 ((lt_iff_ne _).mp more)
    exact ⟨UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le h1 few), UInt64.le_iff_toNat_le.mpr few, over⟩
  · rw [floor]
    refine Nat.le_trans (Nat.le_of_eq payEq) ?_
    rw [cashEq]
    unfold Percolator.Insurance.Audit.Withdraw.payout
    dsimp only
    split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _
  · rw [UInt64.le_iff_toNat_le]
    exact payEq ▸ cashEq ▸ atMost
  · rw [floor]
    refine payEq.trans ?_
    rw [cashEq]
    exact ite_eq_right fun waits => waits none
  · rw [UInt64.le_iff_toNat_le]
    exact payEq ▸ enough'
  · rw [UInt64.lt_iff_toNat_lt]
    exact payEq ▸ Nat.lt_of_lt_of_le least enough'
  · exact payEq ▸ cashEq ▸ stay

theorem rejects_invalid_call (new : Percolator.Insurance.Audit.Withdraw.Promises) :
    Percolator.Insurance.Old.Withdraw.RejectsInvalidCall := by
  intro kind c pid pool receipt owner dex mkt dest mint vault tok core rest sg ix cpi linked ms p0 r0 burn bounds policy
    unlinked some_ op bad
  refine Bool.eq_false_iff.mpr fun ok => ?_
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, eq, long, signed, _, r, h1, h2, h3, h4, h5, _, _, _, h6, _⟩ :=
    cash_only_and_bounds new kind c pid ms sg ix cpi linked bounds policy unlinked some_ op ok
  simp only [ms, List.cons.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := eq
  have no {a b : UInt64} (le : a ≤ b) : ¬ b < a := UInt64.not_lt.mpr le
  rcases bad with bad | bad | bad | bad | bad | bad | bad | ⟨more, bad⟩ | ⟨more, bad⟩
  · exact bad signed
  · exact bad r.2.2.2.2
  · exact no h3 bad
  · omega
  · exact (lt_iff_ne _).mp h1 bad
  · exact no h2 bad
  · exact no h6 bad
  · exact Nat.not_lt.mpr (h4 more) bad
  · obtain ⟨a, b, e⟩ := h5 more
    rcases bad with bad | bad | bad
    · exact (lt_iff_ne _).mp a bad
    · exact no b bad
    · exact no e bad

theorem there_lives {c : Chain} {ms : List TxAccMeta} (live : InsLive c ms) {k : Pubkey}
    (writable : metaIsWritable ms k = true) (some_ : 0 < (c.acctOrEmpty k).data.size) :
    (c.acctOrEmpty k).lamports ≠ 0 := by
  cases get : c.accts k with
  | none =>
    rw [Chain.acctOrEmpty, get] at some_
    exact absurd some_ (Nat.lt_irrefl 0)
  | some a =>
    have := live k writable a get
    simpa [Chain.acctOrEmpty, get] using this

theorem live (new : Percolator.Insurance.Audit.Withdraw.Promises) : Percolator.Insurance.Old.Withdraw.Live := by
  intro kind c pid pool receipt owner dex mkt dest mint vault tok core sg ix cpi linked ms p0 r0 burn pay bounds op
    policy unlinked apart signed long ready h1 h2 h3 h4 h5 least enough accepts
  let d : Percolator.Insurance.Audit.Withdraw kind := asCall 10 (ms := ms) bounds (Nat.le_refl 10) op policy unlinked
  obtain ⟨all, ⟨p1, _, p2, p3, p4, p5, p6⟩, size, ⟨r1, r2, r3, r4, r5⟩, byte, token, other, signs, there⟩ := ready
  have writable (k : Pubkey) (h : k ∈ [pool, receipt, mkt, dest, vault]) : metaIsWritable ms k = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp [ms, withdrawMetas, depositMetas, metaIsWritable]
  have poolLives : (c.acctOrEmpty pool).lamports ≠ 0 :=
    there_lives all (writable _ (by simp)) (size ▸ by decide)
  have receiptLives : (c.acctOrEmpty receipt).lamports ≠ 0 :=
    there_lives all (writable _ (by simp)) (r2 ▸ by decide)
  have mktLives : (c.acctOrEmpty mkt).lamports ≠ 0 :=
    there_lives all (writable _ (by simp)) (Nat.lt_of_lt_of_le (by decide) there.2.1)
  have due : d.Due := ⟨UInt64.lt_iff_toNat_lt.mp h1, UInt64.le_iff_toNat_le.mp h2, UInt64.le_iff_toNat_le.mp h3,
    fun more => h4 ((lt_iff_ne _).mpr more), fun waits =>
      have ⟨_, few, over⟩ := h5 ((lt_iff_ne _).mpr waits)
      ⟨UInt64.le_iff_toNat_le.mp few, over⟩⟩
  have payEq : pay.toNat = d.payout := payout_eq d byte there due
  have formed : d.WellFormed := by
    refine ⟨rfl, long, apart, signed, ⟨receiptLives, r1, r2, r3⟩, r4, r5, ⟨poolLives, p1, size, p2⟩, p5, p4, p6, p3,
      other, byte, ?_, ⟨writable pool (by simp), writable receipt (by simp), writable mkt (by simp),
        writable dest (by simp), writable vault (by simp)⟩, token⟩
    unfold Percolator.Insurance.Audit.Withdraw.PoolCanSign
    dsimp only
    rw [show d.pool.before.market = mkt from p5]
    exact signs
  have done : d.ok := (new.1.2 d).2 ⟨formed, ⟨mktLives, there⟩, due, UInt64.lt_iff_toNat_lt.mp least,
    payEq ▸ UInt64.le_iff_toNat_le.mp enough⟩ accepts
  have ok : insCpiOkL c pid ms sg ix cpi linked = true :=
    (ok_iff (n := 10) bounds (Nat.le_refl 10) op policy unlinked).mp done
  refine ⟨ok, ?_, fun deployed => ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, p', r', eq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a, b, e, f⟩ :=
      cash_only_and_bounds new kind c pid ms sg ix cpi linked bounds policy unlinked op.1 op.2 ok
    simp only [ms, withdrawMetas, depositMetas, List.cons.injEq] at eq
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := eq
    exact ⟨p', r', a, b, e, f⟩
  · obtain ⟨moved, less, _⟩ := new.2.2.2.2.2.2.2.1 d done (by
      unfold Percolator.Insurance.Audit.Withdraw.CoreIsDeployed
      exact deployed)
    obtain ⟨post, run⟩ := done
    have committed : d.committed = commitIx c ms sg post := by
      unfold Attempt.committed
      rw [run]
    rw [committed, show d.pool.before.quoteMint = mint from p6, ← payEq, UInt64.ofNat_toNat] at moved
    rw [committed, ← payEq] at less
    exact ⟨post, run, moved, less⟩

/-- What a request leaves on the old chain: the receipt with the request, and every other account with lamports. -/
theorem request_leaves (new : Request.Promises) {c : Chain} {pid pool receipt owner mkt : Pubkey} {sg : List Pubkey}
    {ix : ByteArray} {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    (bounds : AgaveTxBounds c (requestWithdrawMetas pool receipt owner mkt) sg ix)
    (op : 0 < ix.size ∧ byteArrayRead ix 0 = 4) (policy : CpiPolicyNested pid cpi) (unlinked : PinnedUnlinked linked)
    (done : (asCall 4 (ms := requestWithdrawMetas pool receipt owner mkt) bounds (Nat.le_refl 4) op policy
      unlinked).ok) :
    let r : Request := asCall 4 (ms := requestWithdrawMetas pool receipt owner mkt) bounds (Nat.le_refl 4) op policy
      unlinked
    let after := runInsCpiL c pid (requestWithdrawMetas pool receipt owner mkt) sg ix cpi linked
    after.accts receipt = some r.receipt.new ∧ r.receipt.new.lamports ≠ 0 ∧
    ∀ k, k ≠ receipt → (c.acctOrEmpty k).lamports ≠ 0 → after.accts k = c.accts k := by
  intro r after
  obtain ⟨only, ⟨was, data, _⟩, _⟩ := new.2.2.1 r done
  have stays : r.receipt.new.lamports ≠ 0 := by
    rw [data]
    exact was
  have same := r.after_survivor done stays
  refine ⟨?_, stays, fun k other live => ?_⟩
  · have get := (old_after (n := 4) bounds (Nat.le_refl 4) op policy unlinked done receipt).2 (same ▸ stays)
    exact get.trans (congrArg some same.symm)
  · have kept : r.committed.acctOrEmpty k = c.acctOrEmpty k := only k fun h => other (List.mem_singleton.mp h)
    have now := (old_after (n := 4) bounds (Nat.le_refl 4) op policy unlinked done k).2
      (fun none => live ((congrArg ChainAcct.lamports kept).symm.trans none))
    refine now.trans ((congrArg some kept).trans ?_)
    cases get : c.accts k with
    | none => simp [Chain.acctOrEmpty, get] at live
    | some a => simp [Chain.acctOrEmpty, get]

/-- `DelayedExitLive`: a request, the waiting time, and the withdrawal of all that was requested. Different: as in
`Live`, and that the shares are worth something is said by the least that is accepted. -/
theorem delayed_exit_live (asks : Request.Promises) (new : Percolator.Insurance.Audit.Withdraw.Promises)
    (kind : PoolKind) (c : Chain) (pid pool receipt owner dex mkt dest mint vault tok core : Pubkey)
    (sg sg' : List Pubkey) (ix ix' : ByteArray) (cpi cpi' : VerifyCpiHandler) (linked linked' : List (List UInt8))
    (slot2 : UInt64) :
    let reqMs := requestWithdrawMetas pool receipt owner mkt
    let ms := withdrawMetas pool receipt owner dex mkt dest mint vault tok core
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
    let req := byteArrayReadU64 ix 1
    let c2 : Chain := { runInsCpiL c pid reqMs sg ix cpi linked with slot := slot2 }
    let pay := payout c2 pool receipt mkt req
    ∀ (bounds : AgaveTxBounds c reqMs sg ix) (op : 0 < ix.size ∧ byteArrayRead ix 0 = 4)
      (policy : CpiPolicyNested pid cpi) (unlinked : PinnedUnlinked linked)
      (bounds' : AgaveTxBounds c2 ms sg' ix') (op' : 0 < ix'.size ∧ byteArrayRead ix' 0 = kind.withdrawOp)
      (policy' : CpiPolicyNested pid cpi') (unlinked' : PinnedUnlinked linked'),
    (ms.map TxAccMeta.key).Nodup → owner ∈ sg → owner ∈ sg' → 9 ≤ ix.size → 17 ≤ ix'.size →
    byteArrayReadU64 ix' 1 = req →
    Old.Withdraw.Ready kind c pid pool receipt owner dex mkt dest mint vault tok core →
    0 < p0.delay → r0.pending = 0 → 0 < req → req ≤ r0.shares → r0.shares ≤ p0.totalShares →
    let r : Request := asCall 4 (ms := reqMs) bounds (Nat.le_refl 4) op policy unlinked
    0 < r.worth → r.worth < 2 ^ 64 →
    c.slot.toNat + p0.delay.toNat < 2 ^ 64 → c.slot.toNat + p0.delay.toNat ≤ slot2.toNat →
    (0 < p0.cooldown → r0.depositSlot.toNat + p0.cooldown.toNat ≤ slot2.toNat) →
    0 < byteArrayReadU64 ix' 9 → byteArrayReadU64 ix' 9 ≤ pay →
    Percolator.Insurance.Audit.Withdraw.CoreAccepts (kind := kind)
      (asCall 10 (ms := ms) bounds' (Nat.le_refl 10) op' policy' unlinked') →
    insCpiOkL c pid reqMs sg ix cpi linked = true ∧
    insCpiOkL c2 pid ms sg' ix' cpi' linked' = true ∧
    Old.Withdraw.Settled kind c2 pid ms sg' ix' cpi' linked' pool receipt mkt dest mint vault core pay
      (withdrawnPool req p0) (withdrawnReceipt p0 req (InsReceiptView.readBytes r.receipt.new.data)) := by
  intro reqMs ms p0 r0 req c2 pay bounds op policy unlinked bounds' op' policy' unlinked' apart signed signed' long
    long' same ready waits none_ h1 h2 h3 r worth fits room over cool least enough accepts
  obtain ⟨all, ⟨p1, p1', p2, p3, p4, p5, p6⟩, size, ⟨r1, r2, r3, r4, r5⟩, byte, token, other, signs, there⟩ := ready
  have writable (k : Pubkey) (h : k ∈ [pool, receipt, mkt, dest, vault]) : metaIsWritable ms k = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp [ms, withdrawMetas, depositMetas, metaIsWritable]
  have poolLives : (c.acctOrEmpty pool).lamports ≠ 0 :=
    there_lives all (writable _ (by simp)) (size ▸ by decide)
  have receiptLives : (c.acctOrEmpty receipt).lamports ≠ 0 :=
    there_lives all (writable _ (by simp)) (r2 ▸ by decide)
  have mktLives : (c.acctOrEmpty mkt).lamports ≠ 0 :=
    there_lives all (writable _ (by simp)) (Nat.lt_of_lt_of_le (by decide) there.2.1)
  have keys : [pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core].Nodup := apart
  have poolNot : pool ≠ receipt := fun e => by simp [e] at keys
  have mktNot : mkt ≠ receipt := fun e => by simp [e] at keys
  have four_ : (reqMs.map TxAccMeta.key).Nodup := by
    refine List.Sublist.nodup ?_ keys
    exact .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (.cons_cons _ (List.nil_sublist _)))))
  have asked : r.ok := (asks.1.2 r).mpr ⟨⟨rfl, long, four_, signed, by
      change metaIsWritable reqMs receipt = true
      simp [reqMs, requestWithdrawMetas, metaIsWritable], ⟨receiptLives, r1, r2, r3⟩, r4, r5,
    ⟨poolLives, p1, size, p2⟩, p5⟩, there, h1, h2, fun none => by
      have := UInt64.le_iff_toNat_le.mp h3
      have := UInt64.le_iff_toNat_le.mp h2
      have := UInt64.lt_iff_toNat_lt.mp h1
      have zero : p0.totalShares.toNat = 0 := congrArg UInt64.toNat none
      simp only [UInt64.toNat_zero] at *
      omega, worth, (lt_iff_ne _).mp waits, none_, fits, room⟩
  obtain ⟨got, stays, kept⟩ := request_leaves asks bounds op policy unlinked asked
  have poolSame : c2.acctOrEmpty pool = c.acctOrEmpty pool := by
    unfold Chain.acctOrEmpty
    rw [show c2.accts pool = c.accts pool from kept pool poolNot poolLives]
  have mktSame : c2.acctOrEmpty mkt = c.acctOrEmpty mkt := by
    unfold Chain.acctOrEmpty
    rw [show c2.accts mkt = c.accts mkt from kept mkt mktNot mktLives]
  have receiptNew : c2.acctOrEmpty receipt = r.receipt.new := by
    unfold Chain.acctOrEmpty
    rw [show c2.accts receipt = some r.receipt.new from got]
  obtain ⟨queued, unlock, _⟩ := asks.2.1 r asked
  obtain ⟨_, _, ⟨_, own, long2, tag⟩, _⟩ := asks.2.2.1 r asked
  have field {β : Type} (f : Rec.Receipt → β) := congrArg f queued
  have ready2 : Old.Withdraw.Ready kind c2 pid pool receipt owner dex mkt dest mint vault tok core := by
    refine ⟨fun k w a get => ?_, ?_, ?_, ?_, ?_, token, other, ?_, ?_⟩
    · by_cases here : k = receipt
      · subst here
        have := got.symm.trans get
        cases this
        exact stays
      · obtain ⟨was, _⟩ := (old_after (n := 4) bounds (Nat.le_refl 4) op policy unlinked asked k).1 a get
        have keep : r.committed.acctOrEmpty k = c.acctOrEmpty k :=
          (asks.2.2.1 r asked).1 k fun h => here (List.mem_singleton.mp h)
        have isA : c.acctOrEmpty k = a := by
          rw [← keep, Chain.acctOrEmpty, was]
        obtain live | same := ((old_after (n := 4) bounds (Nat.le_refl 4) op policy unlinked asked k).1 a get).2
        · exact live
        · exact all k w a same
    · rw [PoolBound, poolSame]
      exact ⟨p1, p1', p2, p3, p4, p5, p6⟩
    · rw [poolSame]
      exact size
    · rw [RecBound, receiptNew]
      exact ⟨own, long2, tag, (field (·.pool)).trans r4, (field (·.owner)).trans r5⟩
    · rw [poolSame]
      exact byte
    · rw [poolSame]
      exact signs
    · unfold Old.Withdraw.Matches
      rw [poolSame, mktSame]
      exact there
  have shares : (InsReceiptView.readBytes r.receipt.new.data).shares = r0.shares := field (·.shares)
  have pending : (InsReceiptView.readBytes r.receipt.new.data).pending = req := field (·.pendingWithdrawShares)
  have deposit : (InsReceiptView.readBytes r.receipt.new.data).depositSlot = r0.depositSlot :=
    field (·.lastDepositSlot)
  have result := live new kind c2 pid pool receipt owner dex mkt dest mint vault tok core sg' ix' cpi' linked' bounds'
    op' policy' unlinked' apart signed' long' ready2
  simp only [same, poolSame, receiptNew, shares, pending, deposit] at result
  exact ⟨(ok_iff (n := 4) bounds (Nat.le_refl 4) op policy unlinked).mp asked, result h1 h2 h3 cool
    (fun _ => ⟨h1, UInt64.le_refl _, UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_eq unlock) over)⟩) least
    enough accepts⟩

/-! ### `AbstractInsuranceSpecs`, `PromiseInsuranceTxSpecs` and `PromiseCompBackwardSafety`

The timers, the consumed request, the bounds, the named minimum and the market's id are in `cash_only_and_bounds`:
they are its conclusion, on whole transactions. What it does not say is here. -/

def coreOp : PoolKind → UInt8
  | .insurance => 9
  | .buffer => 25

/-- `compiled_withdraw_exact_payout`, `tx_withdraw_exact_payout`: Core is asked for exactly the payout, with the opcode
of the kind (9, or 25 as in `compiled_buffer_pool_withdraw_cpi_op25`), and only when the market is the pool's own
(`compiled_withdraw_live_binds_marketId`). -/
theorem asks_for_the_payout (new : Percolator.Insurance.Audit.Withdraw.Promises) (ok : d.ok) :
    Matches d.c d.pool.key d.mkt.key ∧ ∃ made, d.calls = [made] ∧ made.Is d.core.key d.asked
      (coreOp kind ::
        u64ToLeBytes (payout d.c d.pool.key d.receipt.key d.mkt.key (byteArrayReadU64 d.ix 1))) := by
  obtain ⟨formed, lives, due, _⟩ := (new.1.2 d).1 ok
  have byte := formed.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have same : payout d.c d.pool.key d.receipt.key d.mkt.key (byteArrayReadU64 d.ix 1) = UInt64.ofNat d.payout := by
    rw [← payout_eq d byte lives.2 due, UInt64.ofNat_toNat]
  rw [same]
  refine ⟨lives.2, ?_⟩
  have asks := new.2.1 d ok
  unfold Percolator.Insurance.Audit.Withdraw.request at asks
  cases kind
  all_goals exact asks

/-- `tx_insWithdraw_refines_insPoolStep`: cash, lent money, shares, and whether the market is resolved. -/
theorem is_a_pool_step (new : Percolator.Insurance.Audit.Withdraw.Promises)
    (d : Percolator.Insurance.Audit.Withdraw .insurance) (ok : d.ok) (deployed : d.CoreIsDeployed)
    (some_stay : d.shares < d.total) (bps : Nat) :
    let state (m : Percolator.Rec.Market) (shares : UInt64) :=
      (m.insurance.toNat, m.insFronted.toNat, shares.toNat, decide (m.status = STATUS_RESOLVED))
    Percolator.Insurance.Old.Withdraw.InsPoolStep bps
      (state d.mkt.before d.pool.before.totalShares)
      (state (marketAt d.committed d.mkt.key) d.pool.after.totalShares) := by
  obtain ⟨_, less, only, _⟩ := new.2.2.2.2.2.2.2.1 d ok deployed
  have shares := (new.2.2.1 d ok).2.1
  have cashNow : (marketAt d.committed d.mkt.key).insurance.toNat = d.mkt.before.insurance.toNat - d.payout := by
    change (marketAt d.committed d.mkt.key).insurance.toNat + d.payout = d.mkt.before.insurance.toNat at less
    omega
  have sharesNow : d.pool.after.totalShares.toNat = d.pool.before.totalShares.toNat - d.shares := by
    change _ = d.pool.before.totalShares.toNat at shares
    omega
  have field {β : Type} (f : Percolator.Rec.Market → β) := congrArg f only
  have lent : (marketAt d.committed d.mkt.key).insFronted = d.mkt.before.insFronted := field (·.insFronted)
  have status : (marketAt d.committed d.mkt.key).status = d.mkt.before.status := field (·.status)
  dsimp only
  rw [cashNow, sharesNow, lent, status]
  refine .withdraw _ _ _ _ _ _ some_stay ?_
  change d.payout ≤ d.shares * d.cash / d.total
  unfold Percolator.Insurance.Audit.Withdraw.payout
  dsimp only
  split
  · exact Nat.min_le_left _ _
  · exact Nat.le_refl _
end Percolator.Insurance.Derive.DeriveWithdraw

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Derive.DeriveWithdraw."
