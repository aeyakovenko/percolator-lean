import Percolator.Core.Impl.ClearPositionDsl
import Percolator.Core.Proofs.PortfolioClose
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.TransactionStepFacts

/-! # ClearDeadLeg: what every successful run of the declared handler did -/
namespace Percolator.Core.Proofs.ClearPosition
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslLoop LeanSVM.Verify.DslBranch LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Impl.ClearPosition
open LeanSVM.Verify.DslArith Percolator.Core.Impl.Portfolio

variable {ι α β : Type} {l : Nat} {x : Inputs ι}

theorem ok_bind {q : Query ι l α} {f : α → Query ι l β} {y : β} :
    (q >>= f).eval x = .ok y ↔ ∃ a, q.eval x = .ok a ∧ (f a).eval x = .ok y := by
  change (q.eval x >>= fun a => (f a).eval x) = _ ↔ _
  cases q.eval x with
  | error e => simp [Bind.bind, Except.bind]
  | ok a => simp [Bind.bind, Except.bind]

theorem ok_check {b : Bool} {e : UInt64} {u : Unit} :
    (Query.check (ι := ι) (l := l) b e).eval x = .ok u ↔ b = true := by
  change (if b then Except.ok () else Except.error e) = _ ↔ _
  cases b <;> simp

theorem ok_word {i : ι} {o v : UInt64} : (Query.word (l := l) i o).eval x = .ok v ↔
    byteArrayReadU64 (x.acct i).data o.toNat = v := by
  change Except.ok _ = _ ↔ _
  simp

theorem ok_byte {i : ι} {o : UInt64} {v : UInt8} : (Query.byte (l := l) i o).eval x = .ok v ↔
    byteArrayRead (x.acct i).data o.toNat = v := by
  change Except.ok _ = _ ↔ _
  simp

theorem ok_pure {a y : α} : (Pure.pure a : Query ι l α).eval x = .ok y ↔ a = y := by
  change Except.ok _ = _ ↔ _
  simp

/-- Position `i` is in use and has the market's number. -/
def hit (d : ByteArray) (mid i : UInt64) : Bool :=
  byteArrayRead d (Rec.Portfolio.size + i * Rec.Leg.size + Rec.Leg.activeOff).toNat != 0 &&
    byteArrayReadU64 d (Rec.Portfolio.size + i * Rec.Leg.size + Rec.Leg.marketIdOff).toNat == mid

theorem matchLeg {x : Inputs (Fin 2)} (mid i : UInt64) :
    (matchLegAt2 mid i).eval x = .ok (hit (x.acct 1).data mid i) := by
  change (if (byteArrayRead (x.acct 1).data _ != 0) = true then Except.ok _ else Except.ok false) = _
  unfold hit
  cases byteArrayRead (x.acct 1).data (Rec.Portfolio.size + i * Rec.Leg.size + Rec.Leg.activeOff).toNat != 0 <;> rfl

theorem found {x : Inputs (Fin 2)} {mid i : UInt64} :
    (findLegIdx2 mid).eval x = .ok i ↔ [0, 1, 2, 3, 4, 5, 6, 7].find? (hit (x.acct 1).data mid) = some i := by
  rw [findLegIdx2, findMapList_eval_pure _ _ _ (hit (x.acct 1).data mid) _ _ fun j _ => matchLeg mid j]
  cases [0, 1, 2, 3, 4, 5, 6, 7].find? (hit (x.acct 1).data mid) with
  | none =>
    change Except.error _ = _ ↔ _
    simp
  | some j =>
    change Except.ok _ = _ ↔ _
    simp

theorem below {d : ByteArray} {mid i : UInt64} (h : [0, 1, 2, 3, 4, 5, 6, 7].find? (hit d mid) = some i) :
    i.toNat < 8 := by
  have m := List.mem_of_find?_eq_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem legOff {i o : UInt64} (hi : i.toNat < 8) (ho : o.toNat ≤ 104) :
    (Rec.Portfolio.size + i * Rec.Leg.size + o).toNat = 144 + i.toNat * 104 + o.toNat := by
  have h : Rec.Portfolio.size.toNat = 144 := by decide
  have s : Rec.Leg.size.toNat = 104 := by decide
  have m : (i * Rec.Leg.size).toNat = i.toNat * 104 := by
    rw [UInt64.toNat_mul, s, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_add, UInt64.toNat_add, h, m, Nat.mod_eq_of_lt (by omega : 144 + i.toNat * 104 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem ok_ixLen {v : UInt64} : (Query.ixLen (ι := ι) (l := l)).eval x = .ok v ↔ UInt64.ofNat x.ix.size = v := by
  change Except.ok _ = _ ↔ _
  simp

theorem ok_size {i : ι} {v : UInt64} : (Query.size (l := l) i).eval x = .ok v ↔
    UInt64.ofNat (x.acct i).data.size = v := by
  change Except.ok _ = _ ↔ _
  simp

theorem ok_same {a b : Query.Key ι} {v : Bool} : (Query.same (l := l) a b).eval x = .ok v ↔
    decide (a.get x = b.get x) = v := by
  change Except.ok _ = _ ↔ _
  simp

/-- Where the short side's number stands, seen from the long side's. -/
def shift (word0 : UInt64) : UInt64 := if (word0 >>> 8) &&& 0xFF = SIDE_LONG.toUInt64 then 0 else 8

/-- What the handler read. `m` and `p` are the data of the market and of the portfolio. -/
structure Read (x : Inputs (Fin 2)) (i : UInt64) (v : Place × Mine × Numbers) : Prop where
  ix : UInt64.ofNat x.ix.size = 1
  size0 : UInt64.ofNat (x.acct 0).data.size = Rec.Market.size
  size1 : UInt64.ofNat (x.acct 1).data.size = Rec.Portfolio.accountSize
  status : byteArrayRead (x.acct 0).data Rec.Market.statusOff.toNat = STATUS_ACTIVE ∨
    byteArrayRead (x.acct 0).data Rec.Market.statusOff.toNat = STATUS_WINDDOWN
  first : [0, 1, 2, 3, 4, 5, 6, 7].find?
    (hit (x.acct 1).data (byteArrayReadU64 (x.acct 0).data Rec.Market.marketIdOff.toNat)) = some i
  market : byteArrayReadPubkey (x.acct 1).data (Rec.Portfolio.size + i * Rec.Leg.size + Rec.Leg.marketOff).toNat =
    x.key 0
  open_ : (v.2.1.word0 >>> 8) &&& 0xFF ≠ SIDE_FLAT.toUInt64
  settled : byteArrayReadU64 (x.acct 1).data (Rec.Portfolio.size + i * Rec.Leg.size + Rec.Leg.entryKOff).toNat =
    byteArrayReadU64 (x.acct 0).data (Rec.Market.kLongOff + shift v.2.1.word0).toNat
  value : v = (⟨Rec.Portfolio.size + i * Rec.Leg.size, shift v.2.1.word0,
      byteArrayReadU64 (x.acct 1).data (Rec.Portfolio.size + i * Rec.Leg.size + Rec.Leg.posPnlOff).toNat == 0⟩,
    ⟨byteArrayReadU64 (x.acct 1).data (Rec.Portfolio.size + i * Rec.Leg.size).toNat,
      byteArrayReadU64 (x.acct 1).data (Rec.Portfolio.size + i * Rec.Leg.size + Rec.Leg.rawBasisOff).toNat,
      byteArrayReadU64 (x.acct 1).data (Rec.Portfolio.size + i * Rec.Leg.size + Rec.Leg.lockedMmOff).toNat,
      byteArrayReadU64 (x.acct 1).data (Rec.Portfolio.size + i * Rec.Leg.size + Rec.Leg.cachedMmOff).toNat,
      byteArrayReadU64 (x.acct 1).data (Rec.Portfolio.size + i * Rec.Leg.size + Rec.Leg.cachedImOff).toNat,
      byteArrayRead (x.acct 0).data Rec.Market.statusOff.toNat == STATUS_WINDDOWN⟩,
    ⟨byteArrayReadU64 (x.acct 0).data (Rec.Market.oiLongOff + shift v.2.1.word0).toNat,
      byteArrayReadU64 (x.acct 0).data (Rec.Market.rawBasisLongOff + shift v.2.1.word0).toNat,
      byteArrayReadU64 (x.acct 0).data Rec.Market.activeLegsOff.toNat,
      byteArrayReadU64 (x.acct 1).data Rec.Portfolio.capitalOff.toNat,
      byteArrayReadU64 (x.acct 1).data Rec.Portfolio.totalLockedMmOff.toNat,
      byteArrayReadU64 (x.acct 1).data Rec.Portfolio.totalMmOff.toNat,
      byteArrayReadU64 (x.acct 1).data Rec.Portfolio.totalImOff.toNat⟩)

theorem read_iff {x : Inputs (Fin 2)} {v : Place × Mine × Numbers} :
    handler.read.eval x = .ok v ↔ ∃ i, Read x i v := by
  constructor
  · intro h
    simp only [handler, VerifiedHandlerNEv.mk2, ok_bind, ok_check, ok_word, ok_byte, ok_pure, ok_ixLen, ok_size,
      ok_same, found, exists_eq_left', exists_const, beq_iff_eq, bne_iff_ne, Bool.or_eq_true,
      Query.Key.get, ne_eq] at h
    obtain ⟨a1, a2, a3, a4, i, a5, a6, a7, a8, rfl⟩ := h
    exact ⟨i, a1, a2, a3, a4, a5, of_decide_eq_true a6, a7, a8, rfl⟩
  · rintro ⟨i, r⟩
    simp only [handler, VerifiedHandlerNEv.mk2, ok_bind, ok_check, ok_word, ok_byte, ok_pure, ok_ixLen, ok_size,
      ok_same, found, exists_eq_left', exists_const, beq_iff_eq, bne_iff_ne, Bool.or_eq_true,
      Query.Key.get, ne_eq]
    have w := congrArg (·.2.1.word0) r.value
    dsimp only at w
    refine ⟨r.ix, r.size0, r.size1, r.status, i, r.first, decide_eq_true r.market, w ▸ r.open_, ?_, ?_⟩
    · have := r.settled
      rw [w] at this
      exact this
    · have := r.value
      rw [w] at this
      exact this.symm
theorem shift_cases (w : UInt64) : shift w = 0 ∨ shift w = 8 := by
  unfold shift
  split
  · exact .inl rfl
  · exact .inr rfl

theorem b_bind {q : Query ι l α} {f : α → Query ι l β} :
    (q >>= f).bounded x ↔ q.bounded x ∧ ∀ a, q.eval x = .ok a → (f a).bounded x := Iff.rfl

theorem bounded : handler.toUpdateNEv.Bounded := by
  refine VerifiedHandlerNEv.bounded handler ?_ fun x _ sat _ => ?_
  · intro p hp
    simp only [handler, VerifiedHandlerNEv.mk2, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact by decide
  have s0 : marketSpec.Sat x (0 : Fin 2) := sat (0, marketSpec) List.mem_cons_self
  have s1 : portfolioSpec.Sat x (1 : Fin 2) :=
    sat (1, portfolioSpec) (List.mem_cons_of_mem _ List.mem_cons_self)
  have m (o : UInt64) (w : Nat) (hw : 0 < w) (h : o.toNat + w ≤ 464) : Query.Fits x 0 o w := s0.fits hw h
  have p (o : UInt64) (w : Nat) (hw : 0 < w) (h : o.toNat + w ≤ 976) : Query.Fits x 1 o w := s1.fits hw h
  have leg (i o : UInt64) (w : Nat) (hi : i.toNat < 8) (hw : 0 < w) (h : o.toNat + w ≤ 104) :
      Query.Fits x 1 (Rec.Portfolio.size + i * Rec.Leg.size + o) w :=
    p _ w hw (by
      rw [legOff hi (by omega)]
      omega)
  have look (mid : UInt64) : (findLegIdx2 mid).bounded x := by
    refine findMapList_bounded _ _ _ _ _ (fun i hi => ?_) trivial
    have hi : i.toNat < 8 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide
    refine ⟨leg i _ 1 hi (by decide) (by decide), fun act _ => ?_⟩
    change if (act != 0) = true then _ else _
    split
    · exact ⟨leg i _ 8 hi (by decide) (by decide), fun _ _ => trivial⟩
    · trivial
  have side (o : UInt64) (h : o = Rec.Market.kLongOff ∨ o = Rec.Market.oiLongOff ∨ o = Rec.Market.rawBasisLongOff)
      (w : UInt64) : Query.Fits x 0 (o + shift w) 8 := by
    rcases shift_cases w with e | e
    all_goals
      rw [e]
      rcases h with rfl | rfl | rfl
      all_goals exact m _ 8 (by decide) (by decide)
  refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
    ⟨trivial, fun _ _ => ⟨m _ 1 (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ =>
    ⟨m _ 8 (by decide) (by decide), fun mid _ => ⟨look mid, fun i hi => ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hi := below (found.mp hi)
  have leg0 : Query.Fits x 1 (Rec.Portfolio.size + i * Rec.Leg.size) 8 := by
    have := leg i 0 8 hi (by decide) (by decide)
    rwa [UInt64.add_zero] at this
  refine ⟨⟨leg i _ 32 hi (by decide) (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ => ⟨leg0, fun w _ =>
    ⟨trivial, fun _ _ => ⟨leg i _ 8 hi (by decide) (by decide), fun _ _ => ⟨?_, fun _ _ => ⟨trivial, fun _ _ =>
    ⟨leg i _ 8 hi (by decide) (by decide), fun _ _ => ⟨leg i _ 8 hi (by decide) (by decide), fun _ _ =>
    ⟨leg i _ 8 hi (by decide) (by decide), fun _ _ => ⟨leg i _ 8 hi (by decide) (by decide), fun _ _ =>
    ⟨leg i _ 8 hi (by decide) (by decide), fun _ _ => ⟨?_, fun _ _ => ⟨?_, fun _ _ =>
    ⟨m _ 8 (by decide) (by decide), fun _ _ => ⟨p _ 8 (by decide) (by decide), fun _ _ =>
    ⟨p _ 8 (by decide) (by decide), fun _ _ => ⟨p _ 8 (by decide) (by decide), fun _ _ =>
    ⟨p _ 8 (by decide) (by decide), fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals
    have := side
    simp only [shift] at this
    simp only [beq_iff_eq]
    exact this _ (by simp) w

/-- The words written into the market. -/
def marketWords (side : UInt64) (n : Numbers) (index : UInt64) : Contract.Words :=
  [(Rec.Market.activeLegsOff, n.openPositions), (Rec.Market.adlLongOff + side, index),
    (Rec.Market.rawBasisLongOff + side, n.units), (Rec.Market.oiLongOff + side, n.contracts)]

/-- The words written into the portfolio in both cases. -/
def sumWords (leg : UInt64) (n : Numbers) : Contract.Words :=
  [(leg + Rec.Leg.lockedMmOff, 0), (leg + Rec.Leg.cachedImOff, 0), (leg + Rec.Leg.cachedMmOff, 0),
    (leg + Rec.Leg.rawBasisOff, 0),
    (Rec.Portfolio.totalImOff, n.im), (Rec.Portfolio.totalMmOff, n.mm),
    (Rec.Portfolio.totalLockedMmOff, n.locked), (Rec.Portfolio.capitalOff, n.free)]

/-- The other words of a position from which nothing is left. -/
def freeWords (leg : UInt64) : Contract.Words :=
  [(leg + Rec.Leg.lastRefreshSlotOff, 0), (leg + Rec.Leg.entryKOff, 0), (leg + Rec.Leg.marketOff + 24, 0),
    (leg + Rec.Leg.marketOff + 16, 0), (leg + Rec.Leg.marketOff + 8, 0), (leg + Rec.Leg.marketOff, 0),
    (leg + Rec.Leg.marketIdOff, 0), (leg, 0)]

def portfolioWords (p : Place) (word0 : UInt64) (n : Numbers) : Contract.Words :=
  (if p.empty then freeWords p.leg else [(p.leg, word0 &&& ~~~((0xFF : UInt64) <<< 8))]) ++ sumWords p.leg n

theorem fields0 (v : Place × Mine × Numbers) (slot : UInt64) (b : Numbers × UInt64) :
    (handler.fields 0 v slot b).words = marketWords v.1.side b.1 b.2 := rfl

theorem fields1 (v : Place × Mine × Numbers) (slot : UInt64) (b : Numbers × UInt64) :
    (handler.fields 1 v slot b).words = portfolioWords v.1 v.2.1.word0 b.1 := by
  change (if v.1.empty = true then _ else _) = _
  unfold portfolioWords
  split
  all_goals rfl

theorem safe : handler.toUpdateNEv.Safe := by
  refine VerifiedHandlerNEv.safe handler (tSpecs := fun i => if i = 0 then marketSpec else portfolioSpec)
    ?_ ?_ ?_ ?_ ?_
  · decide
  · intro i
    match i with
    | 0 => exact List.mem_cons_self
    | 1 => exact List.mem_cons_of_mem _ List.mem_cons_self
  · decide
  · intro i
    match i with
    | 0 => rfl
    | 1 => rfl
  intro x v slot b _ _ _ hr _ i
  obtain ⟨j, r⟩ := read_iff.mp hr
  have hj := below r.first
  have off (o : UInt64) (ho : o.toNat ≤ 96) : (Rec.Portfolio.size + j * Rec.Leg.size + o).toNat + 8 ≤ 976 := by
    rw [legOff hj (by omega)]
    omega
  have off0 : (Rec.Portfolio.size + j * Rec.Leg.size).toNat + 8 ≤ 976 := by simpa using off 0 (by decide)
  have off2 (a : UInt64) (h : (Rec.Leg.marketOff + a).toNat ≤ 96) :
      (Rec.Portfolio.size + j * Rec.Leg.size + Rec.Leg.marketOff + a).toNat + 8 ≤ 976 := by
    rw [UInt64.add_assoc]
    exact off _ h
  have side : v.1.side = shift v.2.1.word0 := congrArg (·.1.side) r.value
  have leg : v.1.leg = Rec.Portfolio.size + j * Rec.Leg.size := congrArg (·.1.leg) r.value
  match i with
  | 0 =>
    rw [fields0, side]
    change Contract.Fits 464 _
    intro f hf
    simp only [marketWords, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases shift_cases v.2.1.word0 with e | e
    all_goals
      rw [e] at hf
      rcases hf with rfl | rfl | rfl | rfl
      all_goals exact Nat.le_of_ble_eq_true rfl
  | 1 =>
    rw [fields1]
    change Contract.Fits 976 _
    intro f hf
    unfold portfolioWords at hf
    rcases List.mem_append.mp hf with hf | hf
    · split at hf
      · simp only [freeWords, leg, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact off _ (by decide)
        · exact off _ (by decide)
        · exact off2 _ (by decide)
        · exact off2 _ (by decide)
        · exact off2 _ (by decide)
        · exact off _ (by decide)
        · exact off _ (by decide)
        · exact off0
      · simp only [leg, List.mem_cons, List.not_mem_nil, or_false] at hf
        subst hf
        exact off0
    · simp only [sumWords, leg, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact off _ (by decide)
      · exact off _ (by decide)
      · exact off _ (by decide)
      · exact off _ (by decide)
      all_goals exact Nat.le_of_ble_eq_true rfl

variable {c c' : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}

theorem same : handle = CheckedDispatch.exactly 2 (handler.entry LeanSVM.getClockSlot PErr.aliasedAccounts) := by
  funext input
  exact congrArg (fun e => CheckedDispatch.exactly 2 e Err.invalidArgument input)
    (funext fun _ => LeanSVM.Verify.DslEvent.verifiedBody_eq _ _)

/-- What every successful run of the handler did. -/
theorem did (bounds : AgaveTxBounds c ms sg ix) (ran : Ran handle c ms sg ix pid c') :
    ∃ mkt pfl x i v new, ms = [mkt, pfl] ∧ x.key 0 = mkt.key ∧ x.key 1 = pfl.key ∧ Saw x c ms sg ix pid ∧
      marketSpec.Sat x (0 : Fin 2) ∧ portfolioSpec.Sat x (1 : Fin 2) ∧
      Read x i v ∧ (closeOne v c.slot).eval = .ok new ∧ mkt.key ≠ pfl.key ∧
      Wrote c c' pid [(mkt.key, marketWords v.1.side new.1 new.2),
        (pfl.key, portfolioWords v.1 v.2.1.word0 new.1)] := by
  obtain ⟨st, post, mem, stack, now, run, rfl⟩ := ran
  rw [same] at run
  obtain ⟨two, run⟩ := CheckedDispatch.exactly_ok bounds mem run
  obtain ⟨x, v, new, saw, sat, read, compute, apart, wrote⟩ :=
    handler.did safe bounded bounds ⟨st, post, mem, stack, now, run, rfl⟩
  obtain ⟨i, r⟩ := read_iff.mp read
  match ms, two with
  | [mkt, pfl], _ =>
    have keys := saw.keys
    simp only [List.take, List.map, List.ofFn_succ, List.ofFn_zero, List.cons.injEq] at keys
    have k0 : mkt.key = x.key 0 := keys.1
    have k1 : pfl.key = x.key 1 := keys.2.1
    refine ⟨mkt, pfl, x, i, v, new, rfl, k0.symm, k1.symm, saw, sat (0, marketSpec) List.mem_cons_self,
      sat (1, portfolioSpec) (List.mem_cons_of_mem _ List.mem_cons_self), r, compute,
      k0 ▸ k1 ▸ apart 0 1 (by decide), ?_⟩
    rw [k0, k1, ← fields0 v c.slot new, ← fields1 v c.slot new]
    exact wrote

/-! ### The pure step -/

/-- Contracts of the position, rounded down. -/
def held (x : Mine) (n : Numbers) : Nat :=
  if n.units ≤ n.contracts then x.units.toNat else x.units.toNat * n.contracts.toNat / n.units.toNat

/-- What the numbers are after closing. -/
structure Closed (x : Mine) (n n' : Numbers) (index : UInt64) : Prop where
  allowed : x.windsDown = true ∨ held x n = 0
  contracts : n'.contracts.toNat + held x n = n.contracts.toNat
  units : n'.units.toNat + x.units.toNat = n.units.toNat
  openPositions : n'.openPositions.toNat + 1 = n.openPositions.toNat
  free : n'.free.toNat = n.free.toNat + x.locked.toNat
  locked : n'.locked.toNat + x.locked.toNat = n.locked.toNat
  mm : n'.mm.toNat + x.mm.toNat = n.mm.toNat
  im : n'.im.toNat + x.im.toNat = n.im.toNat
  index : index.toNat = if n'.units ≤ n'.contracts then ADL_ONE.toNat else
    ADL_ONE.toNat * n'.contracts.toNat / n'.units.toNat

theorem ite_ok {c : Prop} [Decidable c] {a : UInt64} {s : Scalar UInt64} {v : UInt64} :
    (Scalar.ite (decide c) (Scalar.pure a) s).eval = .ok v ↔ if c then a = v else s.eval = .ok v := by
  rw [Scalar.eval_ite]
  by_cases h : c
  · simp [h, Scalar.pure]
  · simp [h]

theorem closeOne_ok {p : Place} {x : Mine} {n n' : Numbers} {slot index : UInt64}
    (h : (closeOne (p, x, n) slot).eval = .ok (n', index)) : Closed x n n' index := by
  simp only [closeOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Scalar.eval_ok_require, Bool.or_eq_true, beq_iff_eq,
    exists_and_left, exists_const] at h
  obtain ⟨gone, h0, ok, a, h1, b, h2, d, h3, e, h4, f, h5, g, h6, k, h7, r, h8, eq⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  have hg : gone.toNat = held x n := by
    unfold held
    rw [ite_ok] at h0
    split at h0
    · next c => rw [ite_eq_left c, h0]
    · next c => rw [ite_eq_right c, (mulDivFloor_exact h0).2.2.1]
  obtain ⟨i1, e1⟩ := checkedSub_exact h1
  obtain ⟨i2, e2⟩ := checkedSub_exact h2
  obtain ⟨i3, e3⟩ := checkedSub_exact h3
  obtain ⟨-, -, e4⟩ := checkedAdd_exact h4
  obtain ⟨i5, e5⟩ := checkedSub_exact h5
  obtain ⟨i6, e6⟩ := checkedSub_exact h6
  obtain ⟨i7, e7⟩ := checkedSub_exact h7
  have one : (1 : UInt64).toNat = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ok.imp_right fun z => by rw [← hg, z]; rfl
  all_goals try (dsimp only; omega)
  rw [cutIndex, ite_ok] at h8
  split at h8
  · next c => rw [ite_eq_left c, h8]
  · next c => rw [ite_eq_right c, (mulDivFloor_exact h8).2.2.1]

/-- It works whenever the sums hold the position's parts and the free money fits in 64 bits. -/
theorem closeOne_works {p : Place} {x : Mine} {n : Numbers} (slot : UInt64)
    (allowed : x.windsDown = true ∨ held x n = 0) (units : x.units.toNat ≤ n.units.toNat)
    (openPositions : 1 ≤ n.openPositions.toNat) (free : n.free.toNat + x.locked.toNat < 2 ^ 64)
    (locked : x.locked.toNat ≤ n.locked.toNat) (mm : x.mm.toNat ≤ n.mm.toNat) (im : x.im.toNat ≤ n.im.toNat) :
    ∃ new, (closeOne (p, x, n) slot).eval = .ok new := by
  have hc := n.contracts.toNat_lt
  have ha : ADL_ONE.toNat = 1000000000 := rfl
  have word {a : Nat} (h : a < 2 ^ 64) : (UInt64.ofNat a).toNat = a := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
  have fits : held x n ≤ n.contracts.toNat := by
    unfold held
    split
    · next c => exact Nat.le_trans units (UInt64.le_iff_toNat_le.mp c)
    · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ units)
  obtain ⟨gone, h0, hg⟩ : ∃ gone : UInt64, (Scalar.ite (decide (n.units ≤ n.contracts)) (Scalar.pure x.units)
      (mulDivFloor x.units n.contracts n.units)).eval = .ok gone ∧ gone.toNat = held x n := by
    unfold held at fits ⊢
    simp only [ite_ok]
    split
    · exact ⟨_, rfl, rfl⟩
    · next c =>
      rw [ite_eq_right c] at fits
      have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp c)
      have e : (UInt64.ofNat (x.units.toNat * n.contracts.toNat / n.units.toNat)).toNat = _ :=
        word (by omega)
      exact ⟨_, (mulDivFloor_eval_ok_iff ..).mpr ⟨by omega, by omega, rfl, e⟩, e⟩
  have sub {a b e : UInt64} (h : b.toNat ≤ a.toNat) : (checkedSub a b e).eval = .ok (a - b) :=
    (checkedSub_eval_ok_iff ..).mpr ⟨h, rfl, MathAuto.toNat_sub_eq h⟩
  obtain ⟨index, h8⟩ : ∃ i, (cutIndex (n.contracts - gone) (n.units - x.units)).eval = .ok i := by
    simp only [cutIndex, ite_ok]
    split
    · exact ⟨_, rfl⟩
    · next c =>
      have lt := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp c)
      have le : ADL_ONE.toNat * (n.contracts - gone).toNat / (n.units - x.units).toNat ≤ ADL_ONE.toNat :=
        Nat.div_le_of_le_mul (by
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul_right _ (Nat.le_of_lt lt))
      exact ⟨_, (mulDivFloor_eval_ok_iff ..).mpr ⟨by omega, by omega, rfl, word (by omega)⟩⟩
  refine ⟨(⟨n.contracts - gone, n.units - x.units, n.openPositions - 1, n.free + x.locked, n.locked - x.locked,
    n.mm - x.mm, n.im - x.im⟩, index), ?_⟩
  simp only [closeOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Scalar.eval_ok_require, Bool.or_eq_true, beq_iff_eq,
    exists_and_left, exists_const]
  exact ⟨gone, h0, allowed.imp_right fun z => UInt64.toNat_inj.mp (hg.trans z), _, sub (by omega), _, sub units, _,
    sub openPositions, _, (checkedAdd_eval_ok_iff ..).mpr ⟨free, rfl, MathAuto.toNat_add_eq free⟩, _, sub locked, _,
    sub mm, _, sub im, index, h8, rfl⟩

end Percolator.Core.Proofs.ClearPosition
