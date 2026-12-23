import Percolator.Core.Proofs.Claim
import Percolator.Core.Proofs.SaneStep
import Percolator.Core.Proofs.Words

/-! # Ops 16 and 17 keep `Sane` -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.EndSane
open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Resolve Percolator.Core.Proofs.SaneStep
open Percolator.Core.Impl (legAt)

/-- A place read as the old record is the place read as the new one. -/
theorem legAt_place (d : ByteArray) (j : Nat) (small : j < 8) :
    legAt d j = Rec.Leg.toLayout (Resolve.place d j) := by
  rw [Words.legAt_eq]
  match j, small with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl

theorem marketRec_eq (c : Chain) (k : Pubkey) : marketRec c k =
    Rec.Market.toLayout (byteArrayReadU32 (c.acctOrEmpty k).data 0) (Rec.Market.readBytes (c.acctOrEmpty k).data) :=
  Rec.Market.layout_readBytes _

theorem same_places {c c' : Chain} {p : Pubkey}
    (h : ∀ j < 8, legAt (c'.acctOrEmpty p).data j = legAt (c.acctOrEmpty p).data j) :
    positions c' p = positions c p := by
  unfold positions
  exact congrArg (List.filter _) (List.map_congr_left fun j hj => h j (List.mem_range.mp hj))

/-- A market is never a portfolio: the lengths differ. -/
theorem not_portfolio {c : Chain} {pid dex k : Pubkey} (size : (c.acctOrEmpty k).data.size = Rec.Market.size.toNat) :
    ¬ IsPortfolio c pid dex k := fun p => absurd (size.symm.trans p.2.1) (by decide)

theorem not_market {c : Chain} {pid dex k : Pubkey} (size : (c.acctOrEmpty k).data.size = PflOff.size.toNat) :
    ¬ IsMarket c pid dex k := fun p => absurd (size.symm.trans p.2.1) (by decide)

theorem le_sum_mem {n : Nat} {l : List Nat} (h : n ∈ l) : n ≤ l.sum := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

/-- A position of one portfolio counts in what that portfolio holds. -/
theorem open_counts {c : Chain} {p k : Pubkey} {l : Leg} (mem : l ∈ positions c p) (at_ : l.market = k)
    (notFlat : l.side ≠ SIDE_FLAT) : 1 ≤ heldIn c [p] k (fun l => if l.side = SIDE_FLAT then 0 else 1) := by
  have listed : 1 ∈ ((positions c p).filter (·.market = k)).map fun l => if l.side = SIDE_FLAT then 0 else 1 :=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨mem, by simpa using at_⟩, by rw [ite_eq_right notFlat]⟩
  have le := le_sum_mem listed
  simpa [heldIn] using le

/-! ## Op 16 -/

theorem resolve_sane (d : ResolveCall) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex) :
    Sane d.after d.pid dex := by
  obtain ⟨_, _, _, record, winding, _, _, _, _, noLegs, _⟩ := resolve_onlyIf d ok
  obtain ⟨after, data, record', only⟩ := resolve_effect d ok
  obtain ⟨sums, shapes, limits, rich⟩ := sane
  have same : ∀ k, k ≠ d.mkt.key → d.after.acctOrEmpty k = d.c.acctOrEmpty k := fun k ne =>
    d.after_of_onlyChanges ok only (by simpa using ne)
  have size : (d.c.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := record.2.2.1
  have size' : (d.after.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := record'.2.2.1
  have now : Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data = settled d.resolved := after
  have kept : (settled d.resolved).dex = d.mkt.before.dex ∧ (settled d.resolved).marketId = d.mkt.before.marketId ∧
      (settled d.resolved).rawBasisLong = d.mkt.before.rawBasisLong ∧
      (settled d.resolved).rawBasisShort = d.mkt.before.rawBasisShort ∧
      (settled d.resolved).totalPosPnl = d.mkt.before.totalPosPnl ∧
      (settled d.resolved).activeLegs = d.mkt.before.activeLegs := by
    unfold settled Percolator.Core.Audit.Resolve.handOn
    split
    · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have marker : byteArrayReadU32 (d.after.acctOrEmpty d.mkt.key).data 0 =
      byteArrayReadU32 (d.c.acctOrEmpty d.mkt.key).data 0 := record'.2.2.2.trans record.2.2.2.symm
  -- which accounts are markets and portfolios does not change
  have markets : ∀ k, IsMarket d.after d.pid dex k ↔ IsMarket d.c d.pid dex k := fun k => by
    by_cases e : k = d.mkt.key
    · subst e
      have dexSame : (marketRec d.after d.mkt.key).dex = (marketRec d.c d.mkt.key).dex := by
        rw [marketRec_eq, marketRec_eq, now]
        exact kept.1
      have magicSame : (marketRec d.after d.mkt.key).magic = (marketRec d.c d.mkt.key).magic := by
        rw [marketRec_eq, marketRec_eq]
        exact marker
      have owner : (d.after.acctOrEmpty d.mkt.key).owner = (d.c.acctOrEmpty d.mkt.key).owner :=
        record'.2.1.trans record.2.1.symm
      unfold IsMarket
      rw [dexSame, magicSame, owner, size', size]
    · simp only [IsMarket, marketRec, same k e]
  have portfolios : ∀ p, IsPortfolio d.after d.pid dex p ↔ IsPortfolio d.c d.pid dex p := fun p => by
    by_cases e : p = d.mkt.key
    · subst e
      exact ⟨fun h => absurd h (not_portfolio size'), fun h => absurd h (not_portfolio size)⟩
    · simp only [IsPortfolio, portfolioRec, same p e]
  have data_ : ∀ p, IsPortfolio d.c d.pid dex p → d.after.acctOrEmpty p = d.c.acctOrEmpty p := fun p h =>
    same p fun e => not_portfolio size (e ▸ h)
  have places : ∀ p, IsPortfolio d.c d.pid dex p → positions d.after p = positions d.c p := fun p h =>
    same_places fun j _ => by rw [data_ p h]
  have other : ∀ k, k ≠ d.mkt.key → marketRec d.after k = marketRec d.c k := fun k ne => by
    simp only [marketRec, same k ne]
  -- what a position needs of its market
  have rules : ∀ k, (marketRec d.after k).marketId = (marketRec d.c k).marketId := fun k => by
    by_cases e : k = d.mkt.key
    · subst e
      rw [marketRec_eq, marketRec_eq, now]
      exact kept.2.1
    · rw [other k e]
  refine ⟨fun ps once all k hk => ?_, fun p hp => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have all' := fun p hp => (portfolios p).mp (all p hp)
    have held : ∀ f, heldIn d.after ps k f = heldIn d.c ps k f := fun f => by
      unfold heldIn
      exact congrArg List.sum (List.map_congr_left fun p hp => by rw [places p (all' p hp)])
    have old := sums ps once all' k ((markets k).mp hk)
    simp only [held]
    by_cases e : k = d.mkt.key
    · subst e
      have l : (marketRec d.after d.mkt.key).rawBasisLong = (marketRec d.c d.mkt.key).rawBasisLong ∧
          (marketRec d.after d.mkt.key).rawBasisShort = (marketRec d.c d.mkt.key).rawBasisShort ∧
          (marketRec d.after d.mkt.key).totalPosPnl = (marketRec d.c d.mkt.key).totalPosPnl ∧
          (marketRec d.after d.mkt.key).activeLegs = (marketRec d.c d.mkt.key).activeLegs := by
        rw [marketRec_eq, marketRec_eq, now]
        exact ⟨kept.2.2.1, kept.2.2.2.1, kept.2.2.2.2.1, kept.2.2.2.2.2⟩
      rw [l.1, l.2.1, l.2.2.1, l.2.2.2]
      exact old
    · rw [other k e]
      exact old
  · have hp' := (portfolios p).mp hp
    obtain ⟨totals, free, once, each⟩ := shapes p hp'
    rw [data_ p hp', places p hp']
    refine ⟨totals, free, once, fun x hx => ?_⟩
    obtain ⟨a, b, c1, c2, c3, c4⟩ := each x hx
    refine ⟨(markets _).mpr a, b.trans (rules _).symm, c1, c2, c3, fun notFlat => ?_⟩
    by_cases e : x.market = d.mkt.key
    · exfalso
      have held := (sums [p] (by simp) (fun q hq => (List.mem_singleton.mp hq) ▸ hp') d.mkt.key (e ▸ a)).2.2.2
      have one := open_counts hx e notFlat
      have zero : (marketRec d.c d.mkt.key).activeLegs = 0 := by
        rw [marketRec_eq]
        exact noLegs
      rw [zero] at held
      exact absurd (Nat.le_trans one held) (by decide)
    · rw [other _ e]
      exact c4 notFlat
  · by_cases e : k = d.mkt.key
    · subst e
      have old := limits d.mkt.key ((markets _).mp hk)
      rw [marketRec_eq] at old ⊢
      rw [now, marker]
      have was : Rec.Market.readBytes (d.c.acctOrEmpty d.mkt.key).data = d.mkt.before := rfl
      rw [was] at old
      unfold settled Percolator.Core.Audit.Resolve.handOn
      unfold ResolveCall.resolved
      obtain ⟨_, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, -, -⟩ := old
      have idle : STATUS_RESOLVED ≠ STATUS_ACTIVE := by decide
      split
      · split
        all_goals exact ⟨fun h => absurd h idle,
          c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, fun _ => rfl,
          fun h => absurd h idle⟩
      · exact ⟨fun h => absurd h idle,
          c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, fun _ => rfl,
          fun h => absurd h idle⟩
    · rw [other k e]
      exact limits k ((markets k).mp hk)
  · have before := rich k (hk.imp (markets k).mp (portfolios k).mp)
    by_cases e : k = d.mkt.key
    · subst e
      change d.mkt.new.lamports ≠ 0
      rw [data.2.1]
      exact data.1
    · rw [same k e]
      exact before

/-! ## Op 17 -/

/-- Emptying one place leaves a part of the list of positions. -/
theorem filter_emptied (keep : Leg → Bool) (f g : Nat → Leg) (xs : List Nat)
    (h : ∀ j ∈ xs, g j = f j ∨ keep (g j) = false) :
    List.Sublist ((xs.map g).filter keep) ((xs.map f).filter keep) := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons j xs ih =>
    have rest := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    simp only [List.map_cons, List.filter_cons]
    rcases h j List.mem_cons_self with same | gone
    · rw [same]
      split
      · exact rest.cons_cons _
      · exact rest
    · rw [gone, ite_eq_right Bool.false_ne_true]
      split
      · exact rest.cons _
      · exact rest

theorem claim_sane (d : ClaimCall) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex) :
    Sane d.after d.pid dex := by
  obtain ⟨_, _, _, _, _, mktRec, pflRec, _, _, small, used, here, flat, raw, locked, _, gains, _, _⟩ :=
    claim_onlyIf d ok
  obtain ⟨pflAfter, mktAfter, emptied, others, mktData, pflData, mktRec', pflRec', only⟩ := claim_effect d ok
  obtain ⟨sums, shapes, limits, rich⟩ := sane
  have small : d.index < 8 := small
  have same : ∀ k, k ≠ d.mkt.key → k ≠ d.pfl.key → d.after.acctOrEmpty k = d.c.acctOrEmpty k := fun k a b =>
    d.after_of_onlyChanges ok only (by simp [a, b])
  have mSize : (d.c.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := mktRec.2.2.1
  have mSize' : (d.after.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := mktRec'.2.2.1
  have pSize : (d.c.acctOrEmpty d.pfl.key).data.size = PflOff.size.toNat := pflRec.2.2.1
  have pSize' : (d.after.acctOrEmpty d.pfl.key).data.size = PflOff.size.toNat := pflRec'.2.2.1
  have apart : d.pfl.key ≠ d.mkt.key := fun e => by
    rw [e] at pSize
    exact absurd (mSize.symm.trans pSize) (by decide)
  have now : Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data = settled d.paid := mktAfter
  have was : Rec.Market.readBytes (d.c.acctOrEmpty d.mkt.key).data = d.mkt.before := rfl
  have kept : (settled d.paid).dex = d.mkt.before.dex ∧ (settled d.paid).marketId = d.mkt.before.marketId ∧
      (settled d.paid).status = d.mkt.before.status ∧
      (settled d.paid).rawBasisLong = d.mkt.before.rawBasisLong ∧
      (settled d.paid).rawBasisShort = d.mkt.before.rawBasisShort ∧
      (settled d.paid).activeLegs = d.mkt.before.activeLegs ∧
      (settled d.paid).totalPosPnl = d.mkt.before.totalPosPnl - d.leg.posPnl := by
    unfold settled Percolator.Core.Audit.Resolve.handOn
    split
    · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have marker : byteArrayReadU32 (d.after.acctOrEmpty d.mkt.key).data 0 =
      byteArrayReadU32 (d.c.acctOrEmpty d.mkt.key).data 0 := mktRec'.2.2.2.trans mktRec.2.2.2.symm
  -- the portfolio that was paid
  have head : portfolioRec d.after d.pfl.key =
      { portfolioRec d.c d.pfl.key with capital := d.pfl.before.capital + UInt64.ofNat d.pay } := by
    have m : byteArrayReadU32 (d.after.acctOrEmpty d.pfl.key).data 0 =
        byteArrayReadU32 (d.c.acctOrEmpty d.pfl.key).data 0 := pflRec'.2.2.2.trans pflRec.2.2.2.symm
    have r : Rec.Portfolio.readBytes (d.after.acctOrEmpty d.pfl.key).data =
        { d.pfl.before with capital := d.pfl.before.capital + UInt64.ofNat d.pay } := pflAfter
    unfold portfolioRec
    rw [Rec.Portfolio.layout_readBytes, Rec.Portfolio.layout_readBytes, m, r]
    rfl
  have legHere : legAt (d.c.acctOrEmpty d.pfl.key).data d.index = Rec.Leg.toLayout d.leg :=
    legAt_place _ _ small
  have legGone : legAt (d.after.acctOrEmpty d.pfl.key).data d.index = Positions.noPosition := by
    rw [legAt_place _ _ small]
    change Rec.Leg.toLayout (Resolve.place d.pfl.new.data d.index) = _
    rw [emptied]
    rfl
  have legKept : ∀ j < 8, j ≠ d.index →
      legAt (d.after.acctOrEmpty d.pfl.key).data j = legAt (d.c.acctOrEmpty d.pfl.key).data j := fun j hj ne => by
    rw [legAt_place _ _ hj, legAt_place _ _ hj]
    exact congrArg Rec.Leg.toLayout (others j hj ne)
  -- which accounts are markets and portfolios does not change
  have markets : ∀ k, IsMarket d.after d.pid dex k ↔ IsMarket d.c d.pid dex k := fun k => by
    by_cases e : k = d.mkt.key
    · subst e
      have dexSame : (marketRec d.after d.mkt.key).dex = (marketRec d.c d.mkt.key).dex := by
        rw [marketRec_eq, marketRec_eq, now]
        exact kept.1
      have magicSame : (marketRec d.after d.mkt.key).magic = (marketRec d.c d.mkt.key).magic := by
        rw [marketRec_eq, marketRec_eq]
        exact marker
      have owner : (d.after.acctOrEmpty d.mkt.key).owner = (d.c.acctOrEmpty d.mkt.key).owner :=
        mktRec'.2.1.trans mktRec.2.1.symm
      unfold IsMarket
      rw [dexSame, magicSame, owner, mSize', mSize]
    by_cases e' : k = d.pfl.key
    · subst e'
      exact ⟨fun h => absurd h (not_market pSize'), fun h => absurd h (not_market pSize)⟩
    · simp only [IsMarket, marketRec, same k e e']
  have portfolios : ∀ p, IsPortfolio d.after d.pid dex p ↔ IsPortfolio d.c d.pid dex p := fun p => by
    by_cases e : p = d.mkt.key
    · subst e
      exact ⟨fun h => absurd h (not_portfolio mSize'), fun h => absurd h (not_portfolio mSize)⟩
    by_cases e' : p = d.pfl.key
    · subst e'
      have owner : (d.after.acctOrEmpty d.pfl.key).owner = (d.c.acctOrEmpty d.pfl.key).owner :=
        pflRec'.2.1.trans pflRec.2.1.symm
      unfold IsPortfolio
      rw [head, owner, pSize', pSize]
    · simp only [IsPortfolio, portfolioRec, same p e e']
  have market : ∀ k, IsMarket d.c d.pid dex k → (marketRec d.after k).marketId = (marketRec d.c k).marketId ∧
      (marketRec d.after k).status = (marketRec d.c k).status ∧
      (marketRec d.after k).rawBasisLong = (marketRec d.c k).rawBasisLong ∧
      (marketRec d.after k).rawBasisShort = (marketRec d.c k).rawBasisShort ∧
      (marketRec d.after k).activeLegs = (marketRec d.c k).activeLegs := fun k hk => by
    by_cases e : k = d.mkt.key
    · subst e
      rw [marketRec_eq, marketRec_eq, now]
      exact ⟨kept.2.1, kept.2.2.1, kept.2.2.2.1, kept.2.2.2.2.1, kept.2.2.2.2.2.1⟩
    have e' : k ≠ d.pfl.key := fun h => not_market pSize (h ▸ hk)
    simp only [marketRec, same k e e', and_self]
  have others_ : ∀ q, q ≠ d.pfl.key → IsPortfolio d.c d.pid dex q → d.after.acctOrEmpty q = d.c.acctOrEmpty q :=
    fun q ne h => same q (fun e => not_portfolio mSize (e ▸ h)) ne
  have otherPositions : ∀ q, q ≠ d.pfl.key → IsPortfolio d.c d.pid dex q → positions d.after q = positions d.c q :=
    fun q ne h => same_places fun j _ => by rw [others_ q ne h]
  -- the sums of the paid portfolio
  have part_ : ∀ (k : Pubkey) (f : Leg → Nat), own d.after d.pfl.key k f + (if d.mkt.key = k then
      f (Rec.Leg.toLayout d.leg) else 0) = own d.c d.pfl.key k f := fun k f => by
    let before := part (d.c.acctOrEmpty d.pfl.key).data k f
    let after_ := fun j => if j = d.index then part (d.after.acctOrEmpty d.pfl.key).data k f j else before j
    have h := sum_change (a := before) (b := after_) small fun j ne => ite_eq_right ne
    have eq : (List.range 8).map (part (d.after.acctOrEmpty d.pfl.key).data k f) = (List.range 8).map after_ :=
      List.map_congr_left fun j hj => by
        by_cases e : j = d.index
        · exact (ite_eq_left e).symm
        · rw [show after_ j = before j from ite_eq_right e]
          simp only [before, part, legKept j (List.mem_range.mp hj) e]
    have a : before d.index = (if d.mkt.key = k then f (Rec.Leg.toLayout d.leg) else 0) := by
      simp only [before]
      unfold part
      rw [legHere]
      have u : (Rec.Leg.toLayout d.leg).active ≠ 0 := used
      have m : (Rec.Leg.toLayout d.leg).market = d.mkt.key := here
      simp only [ne_eq, u, not_false_eq_true, true_and, m]
    have b : after_ d.index = 0 := by
      simp only [after_, ite_eq_left]
      unfold part
      rw [legGone]
      exact ite_eq_right fun h => h.1 rfl
    rw [own_eq, own_eq, eq]
    rw [a, b] at h
    simp only [before] at h ⊢
    omega
  have isFlat : (Rec.Leg.toLayout d.leg).side = SIDE_FLAT := flat
  refine ⟨fun ps once all k hk => ?_, fun p hp => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have hk' := (markets k).mp hk
    have all' := fun q hq => (portfolios q).mp (all q hq)
    have m := market k hk'
    have bound : ∀ (f : Leg → Nat) (T T' : Nat),
        (∀ qs : List Pubkey, qs.Nodup → (∀ q ∈ qs, IsPortfolio d.c d.pid dex q) → heldIn d.c qs k f ≤ T) →
        T ≤ (if d.mkt.key = k then f (Rec.Leg.toLayout d.leg) else 0) + T' → heldIn d.after ps k f ≤ T' := by
      intro f T T' before le
      by_cases isP : IsPortfolio d.c d.pid dex d.pfl.key
      · refine held_le (P := IsPortfolio d.c d.pid dex) (p := d.pfl.key) isP before otherPositions ?_ ps once all'
        have h := part_ k f
        omega
      have out : ¬ d.mkt.key = k := fun e => by
        subst e
        have dx : d.mkt.before.dex = dex := by
          have h := hk'.2.2.2
          rw [marketRec_eq] at h
          exact h
        refine isP ⟨pflRec.2.1, pSize, ?_, ?_⟩
        · unfold portfolioRec
          rw [Rec.Portfolio.layout_readBytes]
          exact pflRec.2.2.2
        · unfold portfolioRec
          rw [Rec.Portfolio.layout_readBytes]
          have h : d.pfl.before.dex = d.mkt.before.dex := by
            exact (claim_onlyIf d ok).2.2.2.2.2.2.2.1
          exact h.trans dx
      have held : heldIn d.after ps k f = heldIn d.c ps k f := by
        unfold heldIn
        refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
        rw [otherPositions q (fun e => isP (e ▸ all' q hq)) (all' q hq)]
      rw [ite_eq_right out, Nat.zero_add] at le
      rw [held]
      exact Nat.le_trans (before ps once all') le
    have zero : ∀ f : Leg → Nat, f (Rec.Leg.toLayout d.leg) = 0 →
        (if d.mkt.key = k then f (Rec.Leg.toLayout d.leg) else 0) = 0 := fun f h => by rw [h, ite_self]
    have flatUnits : ∀ side, side ≠ SIDE_FLAT → units side (Rec.Leg.toLayout d.leg) = 0 := fun side ne => by
      unfold units
      rw [isFlat]
      exact ite_eq_right (Ne.symm ne)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [m.2.2.1]
      exact bound _ _ _ (fun qs o a => (sums qs o a k hk').1) (by rw [zero _ (flatUnits _ (by decide))]; omega)
    · rw [m.2.2.2.1]
      exact bound _ _ _ (fun qs o a => (sums qs o a k hk').2.1) (by rw [zero _ (flatUnits _ (by decide))]; omega)
    · refine bound _ (marketRec d.c k).totalPosPnl.toNat _ (fun qs o a => (sums qs o a k hk').2.2.1) ?_
      by_cases e : d.mkt.key = k
      · subst e
        have pos : (Rec.Leg.toLayout d.leg).posPnl = d.leg.posPnl := rfl
        have t : (marketRec d.after d.mkt.key).totalPosPnl = d.mkt.before.totalPosPnl - d.leg.posPnl := by
          rw [marketRec_eq, now]
          exact kept.2.2.2.2.2.2
        have t0 : (marketRec d.c d.mkt.key).totalPosPnl = d.mkt.before.totalPosPnl := by
          rw [marketRec_eq]
          rfl
        rw [ite_eq_left rfl, t, t0, pos, UInt64.toNat_sub_of_le _ _ gains]
        omega
      · have e' : k ≠ d.pfl.key := fun h => not_market pSize (h ▸ hk')
        have r : marketRec d.after k = marketRec d.c k := by simp only [marketRec, same k (Ne.symm e) e']
        rw [r]
        omega
    · rw [m.2.2.2.2]
      refine bound _ _ _ (fun qs o a => (sums qs o a k hk').2.2.2) ?_
      rw [zero (fun l => if l.side = SIDE_FLAT then 0 else 1) (ite_eq_left isFlat)]
      omega
  · have hp' := (portfolios p).mp hp
    obtain ⟨exact_, free, once, each⟩ := shapes p hp'
    have old : ∀ x ∈ positions d.c p, IsMarket d.after d.pid dex x.market ∧
        x.marketId = (marketRec d.after x.market).marketId ∧ (x.side ≠ SIDE_FLAT ∨ 0 < x.posPnl) ∧
        (x.side = SIDE_FLAT ∨ x.side = SIDE_LONG ∨ x.side = SIDE_SHORT) ∧ (x.side = SIDE_FLAT ↔ x.rawBasis = 0) ∧
        (x.side ≠ SIDE_FLAT → (marketRec d.after x.market).status ≠ STATUS_RESOLVED) := fun x hx => by
      obtain ⟨a, b, c1, c2, c3, c4⟩ := each x hx
      have m := market _ a
      rw [m.1, m.2.1]
      exact ⟨(markets _).mpr a, b, c1, c2, c3, c4⟩
    by_cases e : p = d.pfl.key
    · subst e
      have lockedGone : ∀ g : Percolator.Leg → UInt64, g Positions.noPosition = 0 →
          g (Rec.Leg.toLayout d.leg) = 0 → sumActiveLegField g (d.after.acctOrEmpty d.pfl.key).data =
            sumActiveLegField g (d.c.acctOrEmpty d.pfl.key).data := fun g _ here0 => by
        rw [header_sum, header_sum]
        refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
        unfold active
        by_cases e : j = d.index
        · subst e
          rw [legGone, legHere, ite_eq_left (show Positions.noPosition.active = 0 from rfl), here0]
          split <;> rfl
        · rw [legKept j (List.mem_range.mp hj) e]
      obtain ⟨t1, t2, t3, t4⟩ := exact_
      have zeros := t4 d.index small
      rw [legHere] at zeros
      obtain ⟨z1, z2, z3⟩ := zeros (.inr isFlat)
      have h1 : (PortfolioHeader.readBytes (d.after.acctOrEmpty d.pfl.key).data).totalLockedMm =
          (PortfolioHeader.readBytes (d.c.acctOrEmpty d.pfl.key).data).totalLockedMm := by
        have h := congrArg PortfolioHeader.totalLockedMm head
        exact h
      have h2 : (PortfolioHeader.readBytes (d.after.acctOrEmpty d.pfl.key).data).totalMm =
          (PortfolioHeader.readBytes (d.c.acctOrEmpty d.pfl.key).data).totalMm := by
        have h := congrArg PortfolioHeader.totalMm head
        exact h
      have h3 : (PortfolioHeader.readBytes (d.after.acctOrEmpty d.pfl.key).data).totalIm =
          (PortfolioHeader.readBytes (d.c.acctOrEmpty d.pfl.key).data).totalIm := by
        have h := congrArg PortfolioHeader.totalIm head
        exact h
      refine ⟨⟨?_, ?_, ?_, fun j hj => ?_⟩, fun j hj z => ?_, ?_, fun x hx => ?_⟩
      · rw [h1, lockedGone _ rfl z1]
        exact t1
      · rw [h2, lockedGone _ rfl z2]
        exact t2
      · rw [h3, lockedGone _ rfl z3]
        exact t3
      · by_cases e : j = d.index
        · subst e
          rw [legGone]
          exact fun _ => ⟨rfl, rfl, rfl⟩
        · rw [legKept j hj e]
          exact t4 j hj
      · by_cases e : j = d.index
        · subst e
          exact legGone
        · rw [legKept j hj e] at z ⊢
          exact free j hj z
      all_goals
        have sub : List.Sublist (positions d.after d.pfl.key) (positions d.c d.pfl.key) := by
          unfold positions
          refine filter_emptied _ _ _ _ fun j hj => ?_
          by_cases e : j = d.index
          · subst e
            rw [legGone]
            exact .inr rfl
          · exact .inl (legKept j (List.mem_range.mp hj) e)
      · exact (sub.map _).nodup once
      · exact old x (sub.subset hx)
    · rw [others_ p e hp', otherPositions p e hp']
      exact ⟨exact_, free, once, old⟩
  · have hk' := (markets k).mp hk
    have old := limits k hk'
    by_cases e : k = d.mkt.key
    · subst e
      rw [marketRec_eq] at old ⊢
      rw [now, marker]
      rw [was] at old
      have resolved : d.mkt.before.status = STATUS_RESOLVED := (claim_onlyIf d ok).2.2.2.2.2.2.2.2.1
      have active : ¬ d.mkt.before.status = STATUS_ACTIVE := by
        rw [resolved]
        decide
      unfold settled Percolator.Core.Audit.Resolve.handOn
      unfold ClaimCall.paid
      obtain ⟨_, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8, b9, none_, lent, -⟩ := old
      -- without a price the market owes nothing, and nothing was paid
      have none_ : d.mkt.before.markPrice = 0 → d.mkt.before.oiLong = 0 ∧ d.mkt.before.oiShort = 0 ∧
          d.mkt.before.rawBasisLong = 0 ∧ d.mkt.before.rawBasisShort = 0 ∧ d.mkt.before.activeLegs = 0 ∧
          d.mkt.before.totalPosPnl - d.leg.posPnl = 0 := fun z => by
        obtain ⟨n1, n2, n3, n4, n5, n6⟩ := none_ z
        change d.mkt.before.totalPosPnl = 0 at n6
        have gain : d.leg.posPnl = 0 := UInt64.le_zero_iff.mp (n6 ▸ gains)
        exact ⟨n1, n2, n3, n4, n5, by rw [n6, gain]; rfl⟩
      split
      · split
        all_goals exact ⟨fun h => absurd h active, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8, b9,
          none_, fun _ => lent resolved, fun h => absurd h active⟩
      · exact ⟨fun h => absurd h active, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8, b9, none_,
          fun _ => lent resolved, fun h => absurd h active⟩
    · have e' : k ≠ d.pfl.key := fun h => not_market pSize (h ▸ hk')
      have r : marketRec d.after k = marketRec d.c k := by simp only [marketRec, same k e e']
      rw [r]
      exact old
  · have before := rich k (hk.imp (markets k).mp (portfolios k).mp)
    by_cases e : k = d.mkt.key
    · subst e
      change d.mkt.new.lamports ≠ 0
      rw [mktData.2.1]
      exact mktData.1
    by_cases e' : k = d.pfl.key
    · subst e'
      change d.pfl.new.lamports ≠ 0
      rw [pflData.2.1]
      exact pflData.1
    · rw [same k e e']
      exact before

end Percolator.Core.Proofs.EndSane
