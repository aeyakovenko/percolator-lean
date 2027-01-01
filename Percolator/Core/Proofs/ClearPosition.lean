import LeanSVM.Verify.TransactionStepFacts
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Audit.ClearPosition
import Percolator.Core.Proofs.Program
import Percolator.Core.Proofs.Resolve
import Percolator.Core.Proofs.Settle

/-!
# Proofs about the Op 13 handler: what it reads, that its reads stay in bounds, and what a run wrote

The promises are in `Percolator.Core.Audit.ClearPosition`; their proofs are in `ClearPositionPromises` and the files
after it.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.ClearPosition
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslBranch LeanSVM.Verify.DslLoop LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.TransactionStep
open Percolator.Core.Audit.Resolve
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Impl.ClearPosition

/-! ### Reads -/

/-- Is place `j` in use for market number `mid`? -/
def hit (d : ByteArray) (mid j : UInt64) : Bool :=
  (Rec.Leg.readBytesAt d (Rec.Portfolio.placeOff j)).active != 0 && (Rec.Leg.readBytesAt d (Rec.Portfolio.placeOff
      j)).marketId == mid

theorem isMine_eval (x : Inputs (Fin Clear.count)) (mid j : UInt64) :
    (isMine mid j).eval x = .ok (hit (x.acct Clear.pfl).data mid j) := by
  unfold isMine hit
  reads_ok [Rec.Leg.qAt.active, Rec.Leg.qAt.marketId]
  change _ = Except.ok ((byteArrayRead (x.acct Clear.pfl).data (Rec.Portfolio.placeOff j).toNat != 0) &&
    (byteArrayReadU64 (x.acct Clear.pfl).data (Rec.Portfolio.placeOff j + 8).toNat == mid))
  cases h : byteArrayRead (x.acct Clear.pfl).data (Rec.Portfolio.placeOff j).toNat != 0
  all_goals rfl

theorem find_eval (x : Inputs (Fin Clear.count)) (mid base : UInt64) : (findPlace mid).eval x = .ok base ↔
    ∃ j, [0, 1, 2, 3, 4, 5, 6, 7].find? (hit (x.acct Clear.pfl).data mid) = some j ∧ base = Rec.Portfolio.placeOff j
        := by
  rw [findPlace, findMapList_eval_pure _ _ _ (hit (x.acct Clear.pfl).data mid) _ _ fun j _ => isMine_eval x mid j]
  cases [0, 1, 2, 3, 4, 5, 6, 7].find? (hit (x.acct Clear.pfl).data mid) with
  | none => exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | some j =>
    change Except.ok (Rec.Portfolio.placeOff j) = .ok base ↔ _
    exact ⟨fun h => ⟨j, rfl, (Except.ok.inj h).symm⟩, fun ⟨k, h, e⟩ => by rw [Option.some.inj h, e]⟩

/-- What Op 13 sees when the position is at place `j`. -/
def seenOf (x : Inputs (Fin Clear.count)) (j : UInt64) : Seen :=
  let m := Rec.Market.readBytes (x.acct Clear.mkt).data
  let p := Rec.Portfolio.readBytes (x.acct Clear.pfl).data
  let l := Rec.Leg.readBytesAt (x.acct Clear.pfl).data (Rec.Portfolio.placeOff j)
  { base := Rec.Portfolio.placeOff j, word0 := byteArrayReadU64 (x.acct Clear.pfl).data (Rec.Portfolio.placeOff
      j).toNat, side := l.side,
    entryK := l.entryK, qty := l.qty, factor := l.factor, locked := l.lockedMm, mm := l.cachedMm, im := l.cachedIm,
    gain := l.posPnl, windsDown := m.status == STATUS_WINDDOWN, kLong := m.kLong, kShort := m.kShort,
    oiLong := m.oiLong, oiShort := m.oiShort, holdersLong := m.holdersLong, holdersShort := m.holdersShort,
    factorLong := m.factorLong, factorShort := m.factorShort, activeLegs := m.activeLegs, capital := p.capital,
    totalLocked := p.totalLockedMm, totalMm := p.totalMm, totalIm := p.totalIm }

/-- The checks of Op 13 on the place `j`. -/
structure Read (x : Inputs (Fin Clear.count)) (j : UInt64) : Prop where
  ix : UInt64.ofNat x.ix.size = 1
  status : (Rec.Market.readBytes (x.acct Clear.mkt).data).status = STATUS_ACTIVE ∨
    (Rec.Market.readBytes (x.acct Clear.mkt).data).status = STATUS_WINDDOWN
  first : [0, 1, 2, 3, 4, 5, 6, 7].find?
    (hit (x.acct Clear.pfl).data (Rec.Market.readBytes (x.acct Clear.mkt).data).marketId) = some j
  market : (Rec.Leg.readBytesAt (x.acct Clear.pfl).data (Rec.Portfolio.placeOff j)).market = x.key Clear.mkt
  open_ : (Rec.Leg.readBytesAt (x.acct Clear.pfl).data (Rec.Portfolio.placeOff j)).side ≠ SIDE_FLAT

theorem read_iff (now : UInt64) (x : Inputs (Fin Clear.count)) (v : Seen) :
    (clear now).read.eval x = .ok v ↔ ∃ j, Read x j ∧ v = seenOf x j := by
  simp only [clear]
  reads_ok [Rec.Market.q.status, Rec.Market.q.marketId, Rec.Leg.qAt.market, Rec.Leg.qAt.side,
    Rec.Leg.qAt.raw0, Rec.Leg.qAt.entryK, Rec.Leg.qAt.qty, Rec.Leg.qAt.factor, Rec.Market.q.factorLong,
    Rec.Market.q.factorShort, Rec.Leg.qAt.lockedMm, Rec.Leg.qAt.cachedMm,
    Rec.Leg.qAt.cachedIm, Rec.Leg.qAt.posPnl, Rec.Market.q.kLong, Rec.Market.q.kShort, Rec.Market.q.oiLong,
    Rec.Market.q.oiShort, Rec.Market.q.holdersLong, Rec.Market.q.holdersShort,
    Rec.Market.q.activeLegs, Rec.Portfolio.q.capital, Rec.Portfolio.q.totalLockedMm,
    Rec.Portfolio.q.totalMm, Rec.Portfolio.q.totalIm, find_eval]
  constructor
  · rintro ⟨len, status, _, _, a, ⟨j, first, rfl⟩, market, side, _, _, value⟩
    exact ⟨j, ⟨len, status, first, market, side⟩, value.symm⟩
  · rintro ⟨j, ⟨len, status, first, market, side⟩, rfl⟩
    exact ⟨len, status, (), (), Rec.Portfolio.placeOff j, ⟨j, first, rfl⟩, market, side, (), (), rfl⟩


/-! ### Where the places are -/

theorem among_eight {d : ByteArray} {mid j : UInt64} (h : [0, 1, 2, 3, 4, 5, 6, 7].find? (hit d mid) = some j) :
    j.toNat < 8 := by
  have := List.mem_of_find?_eq_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem place_toNat {j o : UInt64} (small : j.toNat < 8) (within : o.toNat ≤ 104) :
    (Rec.Portfolio.placeOff j + o).toNat = 136 + j.toNat * 104 + o.toNat := by
  have header : Rec.Portfolio.size.toNat = 136 := rfl
  have each : Rec.Leg.size.toNat = 104 := rfl
  unfold Rec.Portfolio.placeOff
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, header, each,
    Nat.mod_eq_of_lt (show 104 * j.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 136 + 104 * j.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 136 + 104 * j.toNat + o.toNat < 2 ^ 64 by omega)]
  omega

theorem place_nat {j : UInt64} (small : j.toNat < 8) : (Rec.Portfolio.placeOff j).toNat = 136 + j.toNat * 104 := by
  have := place_toNat (o := 0) small (by decide)
  rwa [UInt64.add_zero, show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at this

/-! ### Bounds and frame -/

theorem bounded (now : UInt64) : (clear now).toUpdateN.Bounded := by
  refine (clear now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [clear, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ Rec.Market.size.toNat by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ 968 by decide⟩
  have market : UInt64.ofNat (x.acct Clear.mkt).data.size = Rec.Market.size :=
    (sat _ (List.Mem.head _)).exactSize _ rfl
  have portfolio : UInt64.ofNat (x.acct Clear.pfl).data.size = 968 :=
    (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize 968 rfl
  have m (o : UInt64) (w : Nat) (h : o.toNat + w ≤ Rec.Market.size.toNat) : Query.Fits x Clear.mkt o w := by
    change _ ≤ (UInt64.ofNat (x.acct Clear.mkt).data.size).toNat
    rw [market]
    exact h
  have p (o : UInt64) (w : Nat) (h : o.toNat + w ≤ 968) : Query.Fits x Clear.pfl o w := by
    change _ ≤ (UInt64.ofNat (x.acct Clear.pfl).data.size).toNat
    rw [portfolio]
    exact h
  have leg (j o : UInt64) (w : Nat) (small : j.toNat < 8) (within : o.toNat ≤ 104) (h : o.toNat + w ≤ 104) :
      Query.Fits x Clear.pfl (Rec.Portfolio.placeOff j + o) w :=
    p _ w (by
      rw [place_toNat small within]
      omega)
  have start (j : UInt64) (w : Nat) (small : j.toNat < 8) (h : w ≤ 104) : Query.Fits x Clear.pfl
      (Rec.Portfolio.placeOff j) w :=
    p _ w (by
      rw [place_nat small]
      omega)
  have look (mid : UInt64) : (findPlace mid).bounded x := by
    refine findMapList_bounded _ _ _ _ _ (fun j hj => ?_) trivial
    have small : j.toNat < 8 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide
    refine ⟨start j 1 small (by decide), fun act _ => ?_⟩
    change if (act != 0) = true then _ else _
    split
    · exact ⟨leg j 8 8 small (by decide) (by decide), fun _ _ => trivial⟩
    · trivial
  simp only [clear]
  refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨m 4 1 (by decide), fun _ _ => ⟨trivial, fun _ _ =>
    ⟨m 8 8 (by decide), fun mid _ => ⟨look mid, fun base found => ?_⟩⟩⟩⟩⟩⟩
  obtain ⟨j, first, rfl⟩ := (find_eval x mid base).mp found
  have small := among_eight first
  repeat' first
    | exact trivial
    | apply And.intro
    | intro _ _
  all_goals first
    | exact start j _ small (by decide)
    | exact leg j _ _ small (by decide) (by decide)
    | exact m _ _ (by decide)
    | exact p _ _ (by decide)

theorem safe (now : UInt64) : (clear now).toUpdateN.Safe := by
  refine (clear now).toVerifiedHandlerN.safe
    (tSpecs := fun i => if i = 0 then Rec.Market.account { writable := true }
      else Rec.Portfolio.accountOf Rec.Portfolio.accountSize { writable := true })
    (fun i j ne => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun x v slot n _ _ _ read _ i => ?_)
  · match i, j, ne with
    | 0, 1, _ => exact .inl (List.Mem.head _)
    | 1, 0, _ => exact .inr (List.Mem.head _)
    | 0, 0, ne => exact absurd rfl ne
    | 1, 1, ne => exact absurd rfl ne
  · match i with
    | 0 => exact List.Mem.head _
    | 1 => exact List.Mem.tail _ (List.Mem.head _)
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl
  · obtain ⟨j, checks, rfl⟩ := (read_iff now x v).mp read
    have small := among_eight checks.first
    have at_ := place_nat small
    have low : (Rec.Portfolio.placeOff j).toNat + 104 ≤ 968 := by omega
    have word : (Rec.Portfolio.placeOff j).toNat + 104 < 2 ^ 64 := by omega
    match i with
    | 0 => exact Rec.Market.set_fits _ _ (by decide)
    | 1 =>
      intro w listed
      change w ∈ (Rec.Portfolio.set [.capital n.capital, .totalLockedMm n.totalLocked, .totalMm n.totalMm,
        .totalIm n.totalIm]).words ++ (placeAfter (seenOf x j) .nil).words at listed
      rcases List.mem_append.mp listed with listed | listed
      · exact Rec.Portfolio.set_fits _ 968 (by decide) w listed
      · unfold placeAfter at listed
        change w ∈ (if ((seenOf x j).gain == 0) = true then (Rec.Leg.initAt (Rec.Portfolio.placeOff j) default).words
          else (Rec.Leg.setAt (Rec.Portfolio.placeOff j) [.raw0 ((seenOf x j).word0 &&& ~~~((0xFF : UInt64) <<< 8)),
              .qty 0,
            .lockedMm 0, .cachedMm 0, .cachedIm 0]).words) at listed
        split at listed
        · exact Rec.Leg.setAt_fits (Rec.Portfolio.placeOff j) _ 968 low word w listed
        · exact Rec.Leg.setAt_fits (Rec.Portfolio.placeOff j) _ 968 low word w listed

/-! ### A call that succeeded -/

open LeanSVM.Verify.CheckedDispatch
open Percolator.Core.Audit.ClearPosition (Call)

theorem entry_eq : clearEntry =
    exactly Clear.count (Handler.entry clear LeanSVM.getClockSlot PErr.aliasedAccounts) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 2 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

/-- The market's words that Op 13 writes. -/
def marketPuts (n : Closed) : LeanSVM.Writes :=
  Rec.Market.set [.oiLong n.oiLong, .oiShort n.oiShort, .holdersLong n.holdersLong, .holdersShort n.holdersShort,
    .factorLong n.factorLong, .factorShort n.factorShort, .activeLegs n.activeLegs]

/-- The portfolio's words that Op 13 writes. -/
def portfolioPuts (s : Seen) (n : Closed) : LeanSVM.Writes :=
  Rec.Portfolio.set [.capital n.capital, .totalLockedMm n.totalLocked, .totalMm n.totalMm, .totalIm n.totalIm]
    (placeAfter s .nil)

/-- A call runs the declared handler, on exactly two accounts. -/
theorem routed : Attempt.Routes Percolator.Core.program IxOp.clearDeadLeg (CheckedDispatch.exactly Clear.count
    (Handler.entry clear getClockSlot PErr.aliasedAccounts) Err.invalidArgument) :=
  entry_eq ▸ Percolator.Core.routes (by simp [Percolator.Core.rows])

theorem exactCount : Call.ExactlyThisManyAccounts := fun d ok =>
  (RanCalling.exactly d.fits (d.ran_routed routed ok) (show 2 < 2 ^ 64 by decide)).1

/-- What every successful call did. -/
theorem did (d : Call) (ok : d.ok) : ∃ j new, Saw d.inputs d.c d.metas d.sg d.ix d.pid ∧
    (∀ q ∈ (clear d.c.slot).specs, q.2.Sat d.inputs q.1) ∧ Read d.inputs j ∧
    (closeOne (seenOf d.inputs j)).eval = .ok new ∧ d.mkt.key ≠ d.pfl.key ∧
    WroteBut d.c d.committed d.pid
      [(d.mkt.key, (marketPuts new).words), (d.pfl.key, (portfolioPuts (seenOf d.inputs j) new).words)] [] := by
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed routed ok) (show 2 < 2 ^ 64 by decide)
  obtain ⟨count, v, new, saw, sat, read, computed, apart, _, wrote⟩ :=
    Handler.ran_quiet clear (safe _) (bounded _) (fun _ _ _ _ => rfl) d.fits ran (show 2 < 2 ^ 64 by decide)
  obtain ⟨j, checks, rfl⟩ := (read_iff _ _ _).mp read
  have k0 := d.key_eq saw Clear.mkt
  have k1 := d.key_eq saw Clear.pfl
  refine ⟨j, new, saw, sat, checks, computed, fun e => apart 0 1 (by decide) (k0.symm.trans (e.trans k1)), ?_⟩
  rw [show d.mkt.key = _ from k0, show d.pfl.key = _ from k1]
  exact wrote

/-! ### The pure step -/

/-- The position's own numbers. -/
structure Mine where
  (word0 qty factor locked mm im : UInt64)
  windsDown : Bool

/-- The numbers of the closed side, of the other side and of the portfolio. -/
structure Numbers where
  (contracts factor holders otherContracts otherFactor otherHolders : UInt64)
  (openPositions free locked mm im : UInt64)

def mineSeen (s : Seen) : Mine := ⟨s.word0, s.qty, s.factor, s.locked, s.mm, s.im, s.windsDown⟩

def numbersSeen (s : Seen) : Numbers :=
  if s.side == SIDE_LONG then
    ⟨s.oiLong, s.factorLong, s.holdersLong, s.oiShort, s.factorShort, s.holdersShort, s.activeLegs, s.capital,
      s.totalLocked, s.totalMm, s.totalIm⟩
  else
    ⟨s.oiShort, s.factorShort, s.holdersShort, s.oiLong, s.factorLong, s.holdersLong, s.activeLegs, s.capital,
      s.totalLocked, s.totalMm, s.totalIm⟩

def numbersOut (s : Seen) (n : Impl.ClearPosition.Closed) : Numbers :=
  if s.side == SIDE_LONG then
    ⟨n.oiLong, n.factorLong, n.holdersLong, n.oiShort, n.factorShort, n.holdersShort, n.activeLegs, n.capital,
      n.totalLocked, n.totalMm, n.totalIm⟩
  else
    ⟨n.oiShort, n.factorShort, n.holdersShort, n.oiLong, n.factorLong, n.holdersLong, n.activeLegs, n.capital,
      n.totalLocked, n.totalMm, n.totalIm⟩

/-- Contracts of the position, rounded down. -/
def held (x : Mine) (n : Numbers) : Nat := x.qty.toNat * n.factor.toNat / (x.factor.toNat * PARTS.toNat)

/-- Nobody has a position in the market any more. -/
def Empty (n : Numbers) : Prop := n.holders = 0 ∧ n.otherHolders = 0
instance (n : Numbers) : Decidable (Empty n) := by unfold Empty; infer_instance

/-- What the numbers are after closing. -/
structure Closed (x : Mine) (n n' : Numbers) : Prop where
  allowed : x.windsDown = true ∨ held x n = 0
  fits : held x n ≤ n.contracts.toNat
  holders : n'.holders.toNat + 1 = n.holders.toNat
  otherHolders : n'.otherHolders = n.otherHolders
  factor : n'.factor.toNat = if n'.holders = 0 then FACTOR_ONE.toNat else n.factor.toNat
  otherFactor : n'.otherFactor.toNat = if n'.otherHolders = 0 then FACTOR_ONE.toNat else n.otherFactor.toNat
  contracts : n'.contracts.toNat = if Empty n' then 0 else n.contracts.toNat - held x n
  otherContracts : n'.otherContracts.toNat = if Empty n' then 0 else n.otherContracts.toNat
  openPositions : n'.openPositions.toNat + 1 = n.openPositions.toNat
  free : n'.free.toNat = n.free.toNat + x.locked.toNat
  locked : n'.locked.toNat + x.locked.toNat = n.locked.toNat
  mm : n'.mm.toNat + x.mm.toNat = n.mm.toNat
  im : n'.im.toNat + x.im.toNat = n.im.toNat

theorem or_zero (a b : UInt64) : (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := UInt64.or_eq_zero_iff

theorem pick_toNat (c : Prop) [Decidable c] (a b : UInt64) :
    (pick (decide c) a b).toNat = if c then a.toNat else b.toNat := by
  unfold pick
  by_cases h : c
  · simp [h]
  · simp [h]

theorem closeOne_ok {s : Seen} {n : Impl.ClearPosition.Closed} (written : Proofs.Settle.Written s.qty s.factor)
    (h : (closeOne s).eval = .ok n) :
    s.entryK = (if s.side == SIDE_LONG then s.kLong else s.kShort) ∧
    Closed (mineSeen s) (numbersSeen s) (numbersOut s n) := by
  unfold mineSeen numbersSeen numbersOut
  unfold closeOne at h
  unfold pick at h
  generalize (s.side == SIDE_LONG) = long at h ⊢
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure, Scalar.eval_ok_require, beq_iff_eq, Bool.or_eq_true,
    exists_and_left, exists_const] at h
  obtain ⟨settled, gone, h0, ok, a, h1, b, h2, d, h3, e, h4, f, h5, g, h6, k, h7, eq⟩ := h
  subst eq
  obtain ⟨i1, e1⟩ := checkedSub_exact h1
  obtain ⟨i2, e2⟩ := checkedSub_exact h2
  obtain ⟨i3, e3⟩ := checkedSub_exact h3
  obtain ⟨-, -, e4⟩ := checkedAdd_exact h4
  obtain ⟨i5, e5⟩ := checkedSub_exact h5
  obtain ⟨i6, e6⟩ := checkedSub_exact h6
  obtain ⟨i7, e7⟩ := checkedSub_exact h7
  have gone_ := Proofs.Settle.contractsDown_ok written h0
  have one : (1 : UInt64).toNat = 1 := rfl
  have zero : gone = 0 → gone.toNat = 0 := fun z => by
    rw [z]
    rfl
  cases long
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at settled h0 ok h1 h2 i1 i2 e1 e2 gone_ ⊢
    refine ⟨settled, ?_⟩
    constructor
    case allowed => exact ok.imp_right fun z => gone_.symm.trans (zero z)
    case fits => exact Nat.le_trans (Nat.le_of_eq gone_.symm) i1
    case otherHolders => rfl
    case factor =>
      dsimp only
      split
      · rfl
      · rfl
    case otherFactor =>
      dsimp only
      split
      · rfl
      · rfl
    case contracts =>
      dsimp only
      simp only [Empty, held, apply_ite UInt64.toNat, beq_iff_eq, or_zero, and_comm, ← gone_]
      split
      · rfl
      · first
          | exact e1.2
          | omega
    case otherContracts =>
      dsimp only
      simp only [Empty, apply_ite UInt64.toNat, beq_iff_eq, or_zero, and_comm]
      split
      · rfl
      · rfl
    all_goals dsimp only; omega

/-- It works whenever the market and the portfolio hold the position's parts and the free money fits in 64 bits. -/
theorem closeOne_works {s : Seen} (settled : s.entryK = (if s.side == SIDE_LONG then s.kLong else s.kShort))
    (written : 0 < (mineSeen s).factor.toNat ∧ (numbersSeen s).factor.toNat ≤ (mineSeen s).factor.toNat)
    (allowed : (mineSeen s).windsDown = true ∨ held (mineSeen s) (numbersSeen s) = 0)
    (fits : held (mineSeen s) (numbersSeen s) ≤ (numbersSeen s).contracts.toNat)
    (holders : 1 ≤ (numbersSeen s).holders.toNat)
    (openPositions : 1 ≤ (numbersSeen s).openPositions.toNat)
    (free : (numbersSeen s).free.toNat + (mineSeen s).locked.toNat < 2 ^ 64)
    (locked : (mineSeen s).locked.toNat ≤ (numbersSeen s).locked.toNat)
    (mm : (mineSeen s).mm.toNat ≤ (numbersSeen s).mm.toNat)
    (im : (mineSeen s).im.toNat ≤ (numbersSeen s).im.toNat) :
    ∃ new, (closeOne s).eval = .ok new := by
  have sub {a b e : UInt64} (h : b.toNat ≤ a.toNat) : (checkedSub a b e).eval = .ok (a - b) :=
    (checkedSub_eval_ok_iff ..).mpr ⟨h, rfl, MathAuto.toNat_sub_eq h⟩
  have parts : 0 < PARTS.toNat := by decide
  have one : (1 : UInt64).toNat = 1 := rfl
  have count (side : UInt64) (pos : 0 < s.factor.toNat) (le : side.toNat ≤ s.factor.toNat) :
      ∃ gone : UInt64, (Settle.contractsDown side s.qty s.factor).eval = .ok gone ∧
        gone.toNat = s.qty.toNat * side.toNat / (s.factor.toNat * PARTS.toNat) := by
    have big : (Settle.greatest s.factor 1).toNat = s.factor.toNat := by
      have := Proofs.Settle.greatest_toNat s.factor 1
      omega
    have small : s.qty.toNat * side.toNat / s.factor.toNat < 2 ^ 64 := by
      refine Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul ?_) s.qty.toNat_lt
      rw [Nat.mul_comm s.factor.toNat]
      exact Nat.mul_le_mul_left _ le
    have e : (UInt64.ofNat (s.qty.toNat * side.toNat / s.factor.toNat)).toNat =
        s.qty.toNat * side.toNat / s.factor.toNat := UInt64.toNat_ofNat_of_lt' small
    have run : (mulDivFloor s.qty side (Settle.greatest s.factor 1)).eval =
        .ok (UInt64.ofNat (s.qty.toNat * side.toNat / s.factor.toNat)) :=
      (mulDivFloor_eval_ok_iff ..).mpr ⟨by omega, by rw [big]; exact small, by rw [big], by rw [e, big]⟩
    refine ⟨_ / PARTS, ?_, by rw [UInt64.toNat_div, e, Nat.div_div_eq_div_mul]⟩
    simp only [Settle.contractsDown, Settle.partsAt, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    exact ⟨_, run, rfl⟩
  unfold closeOne pick
  unfold held mineSeen numbersSeen at *
  generalize (s.side == SIDE_LONG) = long at *
  cases long
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at settled written allowed fits holders openPositions free locked mm im ⊢
    simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure, Scalar.eval_ok_require, beq_iff_eq, Bool.or_eq_true,
      exists_and_left, exists_const]
    obtain ⟨gone, h0, hg⟩ := count _ written.1 written.2
    refine ⟨settled, _, gone, h0, allowed.imp_right fun z => UInt64.toNat_inj.mp (hg.trans z), _,
      sub (Nat.le_trans (Nat.le_of_eq hg) fits), _, sub holders, _, sub openPositions, _,
      (checkedAdd_eval_ok_iff ..).mpr ⟨free, rfl, MathAuto.toNat_add_eq free⟩, _,
      sub locked, _, sub mm, _, sub im, rfl⟩

end Percolator.Core.Proofs.ClearPosition
