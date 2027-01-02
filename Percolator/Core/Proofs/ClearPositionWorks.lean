import Percolator.Core.Proofs.ClearPositionSane
import LeanSVM.Verify.TransactionHandlerWorks

/-! # ClearDeadLeg: that it works for everybody (sentence 6) -/
namespace Percolator.Core.Proofs.ClearPosition
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.Query
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Impl.ClearPosition Percolator.Core.Proofs.Words
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.ClearPosition Percolator.Core.Proofs.SaneStep

theorem term_le {a : Nat → Nat} {i n : Nat} (hi : i < n) : a i ≤ ((List.range n).map a).sum := by
  have h := sum_change (a := fun _ => 0) (b := fun j => if j = i then a i else 0) hi fun j ne => ite_eq_right ne
  simp only [Nat.add_zero, ↓reduceIte] at h
  have : ((List.range n).map fun j => if j = i then a i else 0).sum ≤ ((List.range n).map a).sum := by
    clear h hi
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero]
      split
      · next e =>
        subst e
        omega
      · omega
  omega

/-- The one place of a position, as the handler finds it. -/
theorem find_it {c : Chain} {p : Pubkey} {j : Nat} {mid : UInt64} (once : ((positions c p).map (·.marketId)).Nodup)
    (hj : j < 8) (used : (positionIn (c.acctOrEmpty p).data j).active ≠ 0)
    (number : (positionIn (c.acctOrEmpty p).data j).marketId = mid) :
    [0, 1, 2, 3, 4, 5, 6, 7].find? (hit (c.acctOrEmpty p).data mid) = some (UInt64.ofNat j) := by
  have all : ∀ j, (hj : j < 8) → [(0 : UInt64), 1, 2, 3, 4, 5, 6, 7][j] = UInt64.ofNat j := by decide
  have nat {a : Nat} (ha : a < 8) : (UInt64.ofNat a).toNat = a :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans ha (by decide))
  have hit_eq {i : UInt64} (small : i.toNat < 8) : hit (c.acctOrEmpty p).data mid i = true ↔
      (positionIn (c.acctOrEmpty p).data i.toNat).active ≠ 0 ∧ (positionIn (c.acctOrEmpty p).data i.toNat).marketId =
          mid := by
    rw [position_at _ small]
    unfold hit
    rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  refine List.find?_eq_some_iff_getElem.mpr ⟨(hit_eq (by rw [nat hj]; exact hj)).mpr ?_, j, hj, all j hj,
    fun a ha => ?_⟩
  · rw [nat hj]
    exact ⟨used, number⟩
  · have small : a < 8 := Nat.lt_trans ha hj
    rw [all a small, Bool.not_eq_true']
    refine Bool.eq_false_iff.mpr fun yes => ?_
    have h := (hit_eq (by rw [nat small]; exact small)).mp yes
    rw [nat small] at h
    exact Nat.ne_of_lt ha (one_place once small hj h.1 used (h.2.trans number.symm))

/-- Sentence 6. -/
theorem itWorks : ItWorks := by
  intro r l vault two w0 w1 sane backed isPfl ⟨long, isMkt, member, market, open_, settled, allowed⟩
  obtain ⟨j, hj, here, used⟩ := mem_positions.mp member
  obtain ⟨totals, -, once, each⟩ := sane.2.1 r.pfl.key isPfl
  obtain ⟨-, number, -, sides, -, written, -⟩ := each l member
  rw [market] at number
  have apart : r.mkt.key ≠ r.pfl.key := fun e => by
    have sa : (r.c.acctOrEmpty r.mkt.key).data.size = Rec.Market.size.toNat := isMkt.2.1
    rw [e, show (r.c.acctOrEmpty r.pfl.key).data.size = 968 from isPfl.2.1] at sa
    exact absurd sa (by decide)
  have saw : Saw r.inputs r.c r.metas r.sg r.ix r.pid :=
    have s := Saw.of_inputs (c := r.c) (sg := r.sg) (ix := r.ix) (pid := r.pid) r.enough
    ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  have k0 : r.inputs.key Clear.mkt = r.mkt.key := (r.key_eq saw Clear.mkt).symm
  have k1 : r.inputs.key Clear.pfl = r.pfl.key := (r.key_eq saw Clear.pfl).symm
  have a0 : r.inputs.acct Clear.mkt = r.c.acctOrEmpty r.mkt.key := k0 ▸ saw.acct Clear.mkt
  have a1 : r.inputs.acct Clear.pfl = r.c.acctOrEmpty r.pfl.key := k1 ▸ saw.acct Clear.pfl
  have nat : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hj (by decide))
  have small : (UInt64.ofNat j).toNat < 8 := by rw [nat]; exact hj
  have leg := position_at (r.c.acctOrEmpty r.pfl.key).data small
  rw [nat, here] at leg
  have mr : marketAt r.c r.mkt.key = Rec.Market.readBytes (r.c.acctOrEmpty r.mkt.key).data := rfl
  have read : Read r.inputs (UInt64.ofNat j) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [saw.data, long]
      rfl
    · rw [a0]
      have al : (marketAt r.c r.mkt.key).status = STATUS_WINDDOWN ∨
          ((marketAt r.c r.mkt.key).status = STATUS_ACTIVE ∧ contracts l (marketAt r.c r.mkt.key) = 0) := allowed
      rw [mr] at al
      exact al.elim .inr fun h => .inl h.1
    · rw [a0, a1]
      rw [mr] at number
      exact find_it once hj (here ▸ used) ((congrArg Rec.Leg.marketId here).trans number)
    · rw [a1, k0, ← market, leg]
    · rw [a1]
      rw [leg] at open_
      exact open_
  obtain ⟨ex, en⟩ := seen_eq a0 a1 small
  rw [nat, here] at ex en
  -- the sums hold the position
  have inOwn (g : Rec.Leg → Nat) : g l ≤ heldIn r.c [r.pfl.key] r.mkt.key g := by
    have h := term_le (a := part (r.c.acctOrEmpty r.pfl.key).data r.mkt.key g) hj
    rw [← own_eq] at h
    have e : part (r.c.acctOrEmpty r.pfl.key).data r.mkt.key g j = g l := by
      unfold part
      rw [here, ite_eq_left ⟨used, market⟩]
    rw [e] at h
    simpa [heldIn_eq] using h
  have inHeader (g : Rec.Leg → UInt64) : (g l).toNat ≤ sumOf g (r.c.acctOrEmpty r.pfl.key).data := by
    have h := term_le (a := active (r.c.acctOrEmpty r.pfl.key).data g) hj
    rw [← header_sum, active_used g (here ▸ used), here] at h
    exact h
  have room : (portfolioAt r.c r.pfl.key).capital.toNat + l.lockedMm.toNat < 2 ^ 64 := by
    have paid := backed [r.pfl.key] (by simp)
    simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at paid
    rw [Booked.owedBy_portfolio isPfl, ite_eq_left rfl] at paid
    have small : tokens r.c vault < 2 ^ 64 := by
      unfold tokens
      dsimp only
      split
      · exact UInt64.toNat_lt _
      · decide
    have mine : l.lockedMm.toNat ≤ (portfolioAt r.c r.pfl.key).totalLockedMm.toNat :=
      Nat.le_trans (inHeader Rec.Leg.lockedMm) (Nat.le_of_eq totals.1.symm)
    omega
  obtain ⟨sL, sS, wL, wS, -, sN⟩ := sane.1 [r.pfl.key] (by simp) (by simpa using isPfl) r.mkt.key isMkt
  have nL := inOwn (holds SIDE_LONG)
  have nS := inOwn (holds SIDE_SHORT)
  have nN := inOwn (fun l => if l.side = SIDE_FLAT then 0 else 1)
  rw [ite_eq_right open_] at nN
  have sided := sides.resolve_left open_
  have was := written open_
  rw [market] at was
  have pos : 0 < l.factor.toNat := UInt64.lt_iff_toNat_lt.mp was.1
  have numbers : (numbersOf l (marketAt r.c r.mkt.key) (portfolioAt r.c r.pfl.key)).factor =
      sideFactor l (marketAt r.c r.mkt.key) ∧
      (numbersOf l (marketAt r.c r.mkt.key) (portfolioAt r.c r.pfl.key)).holders.toNat =
        (if l.side = SIDE_LONG then (marketAt r.c r.mkt.key).holdersLong
          else (marketAt r.c r.mkt.key).holdersShort).toNat ∧
      (numbersOf l (marketAt r.c r.mkt.key) (portfolioAt r.c r.pfl.key)).contracts.toNat =
        (if l.side = SIDE_LONG then (marketAt r.c r.mkt.key).oiLong
          else (marketAt r.c r.mkt.key).oiShort).toNat ∧
      (numbersOf l (marketAt r.c r.mkt.key) (portfolioAt r.c r.pfl.key)).openPositions =
        (marketAt r.c r.mkt.key).activeLegs := by
    unfold numbersOf Audit.sideFactor
    by_cases long : l.side = SIDE_LONG
    · simp only [long, beq_self_eq_true, ↓reduceIte, and_self]
    · simp only [long, beq_iff_eq, ↓reduceIte, and_self]
  obtain ⟨nf, nh, nc, no⟩ := numbers
  have holder : 1 ≤ (if l.side = SIDE_LONG then (marketAt r.c r.mkt.key).holdersLong
      else (marketAt r.c r.mkt.key).holdersShort).toNat := by
    rcases sided with s | s
    · rw [holds, ite_eq_left s] at nL
      rw [ite_eq_left s]
      exact Nat.le_trans nL sL
    · rw [holds, ite_eq_left s] at nS
      rw [s, ite_eq_right (by decide)]
      exact Nat.le_trans nS sS
  -- the market counts at least the exact size, so at least the contracts
  have mine : contracts l (marketAt r.c r.mkt.key) ≤ (if l.side = SIDE_LONG then (marketAt r.c r.mkt.key).oiLong
      else (marketAt r.c r.mkt.key).oiShort).toNat := by
    have count : 0 ≤ withoutHolder r.c [r.pfl.key] r.mkt.key l.side := by
      rcases sided with s | s
      · rw [s]
        exact wL
      · rw [s]
        exact wS
    rw [ExactSums.withoutHolder_eq] at count
    have listed : l ∈ (positions r.c r.pfl.key).filter (·.market = r.mkt.key) :=
      List.mem_filter.mpr ⟨member, by simpa using market⟩
    have part : exactOn l.side (marketAt r.c r.mkt.key) l ≤
        ExactSums.held r.c [r.pfl.key] r.mkt.key (exactOn l.side (marketAt r.c r.mkt.key)) := by
      have one := ExactSums.rat_le_sum (exactOn l.side (marketAt r.c r.mkt.key))
        (ExactSums.exact_nonneg _ _) listed
      unfold ExactSums.held ExactSums.own
      rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
      exact one
    have whole := ExactSums.contracts_le_exact (m := marketAt r.c r.mkt.key) pos
    refine Rat.natCast_le_natCast.mp ?_
    grind
  have wound : (mineSeen (seenOf r.inputs (UInt64.ofNat j))).windsDown = true ∨
      held (mineSeen (seenOf r.inputs (UInt64.ofNat j))) (numbersSeen (seenOf r.inputs (UInt64.ofNat j))) = 0 := by
    rw [ex, en]
    exact allowed.imp (fun h => beq_iff_eq.mpr h) fun h => (held_eq _ _ _ _).trans h.2
  have settled' : (seenOf r.inputs (UInt64.ofNat j)).entryK =
      (if (seenOf r.inputs (UInt64.ofNat j)).side == SIDE_LONG
      then (seenOf r.inputs (UInt64.ofNat j)).kLong else (seenOf r.inputs (UInt64.ofNat j)).kShort) := by
    change (Rec.Leg.readBytesAt (r.inputs.acct Clear.pfl).data (Rec.Portfolio.placeOff (UInt64.ofNat j))).entryK =
      if (Rec.Leg.readBytesAt (r.inputs.acct Clear.pfl).data
        (Rec.Portfolio.placeOff (UInt64.ofNat j))).side == SIDE_LONG
      then (Rec.Market.readBytes (r.inputs.acct Clear.mkt).data).kLong
      else (Rec.Market.readBytes (r.inputs.acct Clear.mkt).data).kShort
    rw [a0, a1]
    have st : l.entryK = index (marketAt r.c r.mkt.key) l.side := settled
    rw [leg, mr] at st
    simp only [beq_iff_eq]
    exact st
  have money := numbers_money l (marketAt r.c r.mkt.key) (portfolioAt r.c r.pfl.key)
  have pays : (mineSeen (seenOf r.inputs (UInt64.ofNat j))).factor = l.factor ∧
      (mineSeen (seenOf r.inputs (UInt64.ofNat j))).locked = l.lockedMm ∧
      (mineSeen (seenOf r.inputs (UInt64.ofNat j))).mm = l.cachedMm ∧
      (mineSeen (seenOf r.inputs (UInt64.ofNat j))).im = l.cachedIm := by
    rw [ex]
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨new, compute⟩ := closeOne_works settled' ⟨by rw [pays.1]; exact pos, by
      rw [pays.1, en, nf]
      exact UInt64.le_iff_toNat_le.mp was.2⟩ wound
    (by rw [ex, en, held_eq, nc]; exact mine)
    (by rw [en, nh]; exact holder) (by rw [en, no]; exact Nat.le_trans nN sN)
    (by rw [en, money.1, pays.2.1]; exact room)
    (by rw [en, money.2.1, pays.2.1]; exact Nat.le_trans (inHeader Rec.Leg.lockedMm) (Nat.le_of_eq totals.1.symm))
    (by rw [en, money.2.2.1, pays.2.2.1]
        exact Nat.le_trans (inHeader Rec.Leg.cachedMm) (Nat.le_of_eq totals.2.1.symm))
    (by rw [en, money.2.2.2, pays.2.2.2]
        exact Nat.le_trans (inHeader Rec.Leg.cachedIm) (Nat.le_of_eq totals.2.2.1.symm))
  refine r.meets_routed clear routed (safe _) (bounded _) (fun _ _ _ => rfl) (fun p listed => ?_)
    (Nat.le_of_eq long.symm) ⟨two, r.distinct_of_apart two fun a b ne => ?_, fun p listed => ?_, _, new,
      (read_iff _ _ _).mpr ⟨_, read, rfl⟩, compute⟩
  · simp only [clear, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · decide
    · decide
  · match a, b with
    | 0, 0 => exact absurd rfl ne
    | 0, 1 => exact apart
    | 1, 0 => exact apart.symm
    | 1, 1 => exact absurd rfl ne
  · simp only [clear, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact (r.sat_record Clear.mkt _ rfl rfl rfl rfl (by decide)).mpr ⟨fun _ => w0, fun h => absurd h (by decide),
        sane.2.2.2 _ (.inr (.inl isMkt)), isMkt.1, isMkt.2.1, isMkt.2.2.1⟩
    · exact (r.sat_record Clear.pfl _ rfl rfl rfl rfl (by decide)).mpr ⟨fun _ => w1, fun h => absurd h (by decide),
        sane.2.2.2 _ (.inr (.inr isPfl)), isPfl.1, isPfl.2.1, isPfl.2.2.1⟩

end Percolator.Core.Proofs.ClearPosition
