import Percolator.Core.Proofs.SaneLimits
import Percolator.Core.Proofs.Cranks
import Percolator.Core.Proofs.Program
import Percolator.Core.Proofs.PriceMove

/-! # Proofs of `Percolator.Core.Audit.Cranks`: Op 4, the call -/
set_option autoImplicit false

namespace Percolator.Core.Audit.Cranks
open Percolator.Core.Proofs (MoneyBooked)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBranch LeanSVM.Verify.DslArith
open LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Impl
open Percolator.Core.Impl.NewPrice Percolator.Core.Proofs.PriceArith

/-! ## Op 4: the call -/

/-- The clock that the call reads. -/
abbrev clockOf (d : Price) : Handler.ClockNow := ⟨d.c.slot, d.c.unixTimestamp⟩

theorem priceEntry_eq : priceEntry =
    exactly Impl.NewPrice.Oracle.count (Handler.entryTimed newPrice Handler.getClockNow 1) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 2 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem routes_price : Attempt.Routes Percolator.Core.program IxOp.updateOracle
    (exactly Impl.NewPrice.Oracle.count (Handler.entryTimed newPrice Handler.getClockNow 1) Err.invalidArgument) :=
  priceEntry_eq ▸ Percolator.Core.routes (by simp [Percolator.Core.rows])

theorem price_safe (now : Handler.ClockNow) : (newPrice now).toUpdateN.Safe := by
  refine (newPrice now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => Rec.Market.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  exact Rec.Market.set_fits _ _ (by decide)

theorem price_bounded (now : Handler.ClockNow) : (newPrice now).toUpdateN.Bounded := by
  refine (newPrice now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [newPrice, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ Rec.Market.size.toNat by decide⟩
    · exact ⟨trivial, trivial⟩
  · have held : UInt64.ofNat (x.acct Impl.NewPrice.Oracle.mkt).data.size = Rec.Market.size :=
      (sat _ (List.Mem.head _)).exactSize _ rfl
    simp only [newPrice]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals first
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct Impl.NewPrice.Oracle.mkt).data.size).toNat
         rw [held]
         decide)
      | exact Nat.le_trans (show _ ≤ UInt64.toNat 9 by decide) (by assumption)

private theorem price_reads (d : Price) (v : Impl.NewPrice.Seen)
    (read : (newPrice (clockOf d)).read.eval d.inputs = .ok v) :
    (UInt64.ofNat d.ix.size = 9 ∧ d.mkt.before.status = STATUS_ACTIVE ∧ d.mkt.before.oracleAuth = d.oracle.key) ∧
      v = priceSeen d := by
  simp only [newPrice] at read
  reads_ok [Rec.Market.q.status, Rec.Market.q.oracleAuth, Rec.Market.q.lastOracleSlot, Rec.Market.q.markPrice,
    Rec.Market.q.maxMoveBps, Rec.Market.q.fundingCfg, Rec.Market.q.oiLong, Rec.Market.q.oiShort,
    Rec.Market.q.holdersLong, Rec.Market.q.holdersShort, Rec.Market.q.factorLong, Rec.Market.q.factorShort,
    Rec.Market.q.kLong, Rec.Market.q.kShort,
    Rec.Market.q.remLong, Rec.Market.q.remShort, Rec.Market.q.premiumEwma, Rec.Market.q.premiumSlot,
    Rec.Market.q.fundingOwed, Rec.Market.q.newMoney, Rec.Market.q.newNow, Rec.Market.q.newWindow, Query.arg] at read
  obtain ⟨len, status, auth, _, _, _, value⟩ := read
  exact ⟨⟨len, status, auth⟩, value.symm⟩

private theorem price_reads_ok (d : Price) (len : UInt64.ofNat d.ix.size = 9)
    (status : d.mkt.before.status = STATUS_ACTIVE) (auth : d.mkt.before.oracleAuth = d.oracle.key) :
    (newPrice (clockOf d)).read.eval d.inputs = .ok (priceSeen d) := by
  simp only [newPrice]
  reads_ok [Rec.Market.q.status, Rec.Market.q.oracleAuth, Rec.Market.q.lastOracleSlot, Rec.Market.q.markPrice,
    Rec.Market.q.maxMoveBps, Rec.Market.q.fundingCfg, Rec.Market.q.oiLong, Rec.Market.q.oiShort,
    Rec.Market.q.holdersLong, Rec.Market.q.holdersShort, Rec.Market.q.factorLong, Rec.Market.q.factorShort,
    Rec.Market.q.kLong, Rec.Market.q.kShort,
    Rec.Market.q.remLong, Rec.Market.q.remShort, Rec.Market.q.premiumEwma, Rec.Market.q.premiumSlot,
    Rec.Market.q.fundingOwed, Rec.Market.q.newMoney, Rec.Market.q.newNow, Rec.Market.q.newWindow, Query.arg]
  exact ⟨len, status, auth, (), (), (), rfl⟩

private theorem price_specs (d : Price) : (∀ p ∈ (newPrice (clockOf d)).specs, p.2.Sat d.inputs p.1) ↔
    (d.mkt.writable ∧ MarketAt d.mkt.old d.pid) ∧ d.oracle.signed := by
  spec_facts [newPrice, Rec.Market.account, Rec.Market.accountOf]
  exact Iff.rfl

theorem price_met (d : Price) (ok : d.ok) : d.Meets (newPrice (clockOf d)) :=
  Proofs.NewMoney.met_timed d newPrice routes_price (price_safe _) (price_bounded _) ok

/-- What an accepted call has passed, whatever the market holds. -/
theorem price_checks (d : Price) (ok : d.ok) : d.metas.length = 2 ∧ d.Distinct ∧ d.ix.size = 9 ∧
    d.mkt.writable ∧ d.oracle.signed ∧ MarketAt d.mkt.old d.pid ∧ d.mkt.before.status = STATUS_ACTIVE ∧
    d.mkt.before.oracleAuth = d.oracle.key := by
  obtain ⟨count, distinct, sat, v, w, read, -⟩ := price_met d ok
  obtain ⟨⟨len, status, auth⟩, -⟩ := price_reads d v read
  obtain ⟨⟨writable, record⟩, signed⟩ := (price_specs d).mp sat
  exact ⟨count, distinct, (d.ix_size_iff 9 (by decide)).mp len, writable, signed, record, status, auth⟩

private theorem price_meets_iff (d : Price) (lim : Limits d.mkt.before) : d.Meets (newPrice (clockOf d)) ↔
    d.metas.length = 2 ∧ d.Distinct ∧ ((d.mkt.writable ∧ MarketAt d.mkt.old d.pid) ∧ d.oracle.signed) ∧
    (UInt64.ofNat d.ix.size = 9 ∧ d.mkt.before.status = STATUS_ACTIVE ∧ d.mkt.before.oracleAuth = d.oracle.key) ∧
    d.Calc := by
  constructor
  · rintro ⟨count, distinct, sat, v, w, read, done⟩
    obtain ⟨checks, value⟩ := price_reads d v read
    rw [value] at done
    exact ⟨count, distinct, (price_specs d).mp sat, checks, ((move_iff d lim w).mp done).1⟩
  · rintro ⟨count, distinct, sat, ⟨len, status, auth⟩, calc_⟩
    exact ⟨count, distinct, (price_specs d).mpr sat, _, _, price_reads_ok d len status auth,
      (move_iff d lim _).mpr ⟨calc_, rfl⟩⟩

theorem price_works : Price.Works := by
  intro d lim
  constructor
  · intro ok
    obtain ⟨count, distinct, size, writable, signed, record, status, auth⟩ := price_checks d ok
    exact ⟨count, distinct, size, writable, signed, record, status, auth,
      ((price_meets_iff d lim).mp (price_met d ok)).2.2.2.2⟩
  · intro ⟨count, distinct, size, writable, signed, record, status, auth, calc_⟩
    refine Proofs.NewMoney.meets_timed d newPrice routes_price (price_safe _) (price_bounded _) (fun _ _ _ => rfl)
      (fun p listed => (List.not_mem_nil listed).elim) (show UInt64.toNat 9 ≤ d.ix.size by rw [size]; decide) ?_
    exact (price_meets_iff d lim).mpr ⟨count, distinct, ⟨⟨writable, record⟩, signed⟩,
      ⟨(d.ix_size_iff 9 (by decide)).mpr size, status, auth⟩, calc_⟩

/-- The market with what a call of Op 4 stores. -/
def priceStored (d : Price) (w : Impl.NewPrice.Moved) : Rec.Market :=
  { d.mkt.before with
    markPrice := d.new, lastOracleSlot := d.c.slot, fundingOwed := w.owed, premiumStood := PREM_ZERO,
    kLong := w.kLong, kShort := w.kShort, remLong := w.remLong, remShort := w.remShort,
    newMoney := w.newMoney.money, newNow := w.newMoney.now, newWindow := w.newMoney.window }

/-- What an accepted call writes: the market, with what the calculation gave. -/
theorem price_written (d : Price) (ok : d.ok) : ∃ w,
    (Impl.NewPrice.move (priceSeen d) d.c.slot).eval = .ok w ∧ d.mkt.after = priceStored d w ∧
    d.mkt.OnlyDataChanges ∧ MarketAt d.mkt.new d.pid ∧ d.OnlyChanges [d.mkt.key] := by
  have record := (price_checks d ok).2.2.2.2.2.1
  obtain ⟨_, ran⟩ := Proofs.NewMoney.ran_timed d newPrice routes_price ok
  obtain ⟨count, v, w, saw, _, read, computed, _, _, wrote⟩ := Handler.ran_quiet
    (fun slot => newPrice ⟨slot, d.c.unixTimestamp⟩) (price_safe _) (price_bounded _) (fun _ _ _ _ => rfl) d.fits ran
    (show 2 < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have target : d.key Impl.NewPrice.Oracle.mkt =
      (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 2 count) 2).key Impl.NewPrice.Oracle.mkt := key _
  have value : v = priceSeen d := (price_reads d v read).2
  subst value
  obtain ⟨live, owned, size, marker⟩ := record
  have big : Rec.Market.size.toNat ≤ d.mkt.old.data.size := Nat.le_of_eq size.symm
  have listed : (d.key Impl.NewPrice.Oracle.mkt, (Rec.Market.set [.kLong w.kLong, .kShort w.kShort,
      .remLong w.remLong, .remShort w.remShort, .fundingOwed w.owed, .markPrice d.new,
      .lastOracleSlot d.c.slot, .premiumStood PREM_ZERO, .newMoney w.newMoney.money, .newNow w.newMoney.now,
      .newWindow w.newMoney.window]).words) ∈
      List.ofFn (fun i : Fin 1 =>
        ((trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 2 count) 2).key
          ((newPrice (clockOf d)).targets i),
         ((newPrice (clockOf d)).fields i (priceSeen d) d.c.slot w).words)) := by
    rw [target]
    exact List.mem_cons_self
  have data := d.newData ok wrote listed (List.not_mem_nil) live Rec.Market.readBytes
  have newData := (congrArg ChainAcct.data data).trans (TypedRecord.afterWrites_eq _ _)
  have after : d.mkt.after = priceStored d w := by
    change Rec.Market.readBytes d.mkt.new.data = _
    rw [show d.mkt.new.data = _ from newData, Rec.Market.readBytes_set d.mkt.old.data _ big]
    rfl
  refine ⟨w, computed, after, d.onlyData ok wrote listed (List.not_mem_nil) live Rec.Market.readBytes,
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · change d.mkt.new.lamports ≠ 0
    rw [data]
    exact live
  · rw [data]
    exact owned
  · rw [show d.mkt.new.data = _ from newData, DslLifecycle.applyWordsBytes_size]
    exact size
  · rw [show d.mkt.new.data = _ from newData]
    exact Rec.Market.set_marker _ _ big marker
  · refine d.onlyChanges wrote (fun p member => ?_) (fun k member => (List.not_mem_nil member).elim)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    change _ ∈ [d.key Impl.NewPrice.Oracle.mkt]
    rw [target]
    exact List.mem_singleton.mpr rfl

theorem price_effect : Price.Effect := by
  intro d lim ok
  obtain ⟨w, computed, after, rest⟩ := price_written d ok
  refine ⟨?_, rest⟩
  rw [after, ((move_iff d lim w).mp computed).2, Proofs.NewMoney.rolled_eq]
  rfl

/-! ## What the market keeps -/

theorem price_money (d : Price) (ok : d.ok) (dex vault : Pubkey) :
    MoneyBooked d.pid dex vault [d.mkt.key] d.c d.after := by
  obtain ⟨w, -, after, _, record, only⟩ := price_written d ok
  have old := (price_checks d ok).2.2.2.2.2.1
  have changed : Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data = priceStored d w := after
  obtain ⟨_, owned, size, marker⟩ := record
  obtain ⟨_, oldOwned, oldSize, oldMarker⟩ := old
  refine Resolve.balanced_market d only ok (owned.trans oldOwned.symm) (size.trans oldSize.symm)
    ⟨oldOwned, oldSize, oldMarker⟩ marker ?_ ?_ ?_ dex vault
  · have same := congrArg Rec.Market.dex changed
    exact same
  · have key := congrArg Rec.Market.oracleAuth changed
    exact congrArg Pubkey.w2 key
  · simp only [changed]
    rfl

/-- **The price update keeps a market within the limits**, the premium and what is owed included. -/
theorem limits_after (d : Price) (lim : Limits d.mkt.before) (ok : d.ok) : Limits d.mkt.after := by
  have allowed := (price_works d lim).mp ok
  obtain ⟨-, -, -, -, -, -, -, -, -, positive, most, -, notional, -⟩ := allowed
  have left := left_le d
  have stored := stored_owed d.left (Nat.le_trans left (cap_le_word lim))
  -- what is left over is the rest of a division by `FACTOR_ONE`
  have under : ∀ t : Int, (UInt64.ofNat (t % (FACTOR_ONE : Int)).toNat).toNat < FACTOR_ONE := fun t => by
    have some : (0 : Int) < (FACTOR_ONE : Int) := by decide
    have low := Int.emod_nonneg t (Int.ne_of_gt some)
    have high := Int.emod_lt_of_pos t some
    have wide : FACTOR_ONE < 2 ^ 64 := by decide
    rw [ofNat_toNat' (by omega)]
    omega
  rw [(price_effect d lim ok).1, Proofs.NewMoney.rolled_eq]
  obtain ⟨a, b, c, e, f, _, _, h8, h9, h10, _, k, l, m, n, o, p, _, premium, _, _, _, resolved, share, authority, id_, lent⟩ := lim
  refine ⟨a, b, c, e, f, under d.long, under d.short, h8, h9, h10, ?_, k, l, m, n, o, p, most, premium, ?_, ?_, fun zero => ?_, resolved, share,
    authority, id_, lent⟩
  · have scale : POS_SCALE.toNat = 1000000 := rfl
    change max d.mkt.before.oiLong.toNat d.mkt.before.oiShort.toNat * d.new.toNat ≤ _
    rw [scale] at notional ⊢
    omega
  · change (((UInt64.ofNat (PREM_ZERO.toNat + d.left).toNat).toNat : Int) - PREM_ZERO.toNat).natAbs ≤
      Funding.top d.mkt.before * (SLOTS_PER_8H.toNat * 10 +
        min (SLOTS_PER_8H.toNat * 10) (d.mkt.before.premiumSlot.toNat - d.c.slot.toNat))
    rw [stored]
    exact Nat.le_trans left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  · change ((PREM_ZERO.toNat : Int) - PREM_ZERO.toNat).natAbs ≤ _
    rw [Int.sub_self]
    exact Nat.zero_le _
  · have none : d.new = 0 := zero
    rw [none] at positive
    exact absurd positive (by decide)

theorem price_sane (d : Price) (ok : d.ok) (dex : Pubkey) (sane : Positions.Sane d.c d.pid dex) :
    Positions.Sane d.after d.pid dex := by
  have record := (price_checks d ok).2.2.2.2.2.1
  obtain ⟨w, -, after, _, record', only⟩ := price_written d ok
  have size : (d.c.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := record.2.2.1
  have size' : (d.after.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := record'.2.2.1
  have now : marketAt d.after d.mkt.key = priceStored d w := after
  have marker : byteArrayReadU32 (d.after.acctOrEmpty d.mkt.key).data 0 =
      byteArrayReadU32 (d.c.acctOrEmpty d.mkt.key).data 0 := record'.2.2.2.trans record.2.2.2.symm
  have owner : (d.after.acctOrEmpty d.mkt.key).owner = (d.c.acctOrEmpty d.mkt.key).owner :=
    record'.2.1.trans record.2.1.symm
  have same : MarketOf d.after d.pid dex d.mkt.key ↔ MarketOf d.c d.pid dex d.mkt.key := by
    unfold MarketOf
    rw [now, owner, size', size, marker]
    rfl
  refine sane_market (m := d.mkt.key) sane (slot_after d) size (.inl size')
    (fun k ne => .inl (d.after_of_onlyChanges ok only (by simpa using ne))) same.mp (fun h => ?_)
  have lim : Limits d.mkt.before := sane.limits _ h
  have kept := limits_after d lim ok
  refine ⟨same.mpr h, record'.1, ?_⟩
  rw [now]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, rfl, (show d.mkt.after = priceStored d w from after) ▸ kept⟩

end Percolator.Core.Audit.Cranks
