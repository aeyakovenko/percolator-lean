import Percolator.Core.Proofs.TakeoverFilled

/-!
# What a takeover does to its market

It is a hand-over at the mark without a fee, between two positions that are settled. So the market keeps its contracts,
its money and its premium average; only the units of one side and the count of open positions change.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeDone (termsOf bookOf marketWith read purseOf one_record)
open Percolator.Core.Proofs.TradeReduces (asTrader)
open Percolator.Core.Proofs.TradeEffects (Sound heldOf)
open Percolator.Core.Proofs.TakeoverSteps (Input Output Between Steps)

/-- The two parties are portfolios of the dex, and they differ. -/
theorem Done.parties {h : Hit} (done : Done h) {p : Pubkey} (is : p = h.loser ∨ p = h.taker) :
    PortfolioOf h.before h.pid h.dex p ∧ UpToDate h.before p := by
  rcases is with rfl | rfl
  · exact ⟨done.records.1, done.upToDate.1⟩
  · exact ⟨done.records.2.1, done.upToDate.2⟩

theorem buyer_is (h : Hit) : h.buyer = h.loser ∨ h.buyer = h.taker := by
  unfold Hit.buyer
  split
  · exact .inl rfl
  · exact .inr rfl

theorem seller_is (h : Hit) : h.seller = h.loser ∨ h.seller = h.taker := by
  unfold Hit.seller
  split
  · exact .inr rfl
  · exact .inl rfl

theorem buyer_seller {h : Hit} (done : Done h) : h.buyer ≠ h.seller ∧
    (h.buyer = h.loser ∧ h.seller = h.taker ∨ h.buyer = h.taker ∧ h.seller = h.loser) := by
  unfold Hit.buyer Hit.seller
  split
  · exact ⟨done.two, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨done.two.symm, .inr ⟨rfl, rfl⟩⟩

/-- The fill's positions are the records' but for the lock. -/
theorem start_eq (h : Hit) (fee : UInt64) {p : Pubkey} (is : p = h.loser ∨ p = h.taker) (ne : h.loser ≠ h.taker) :
    ∃ lock, h.start fee p = { read h.before p h.market with lock := lock } := by
  by_cases c : p = h.loser
  · refine ⟨(read h.before h.loser h.market).lock - fee, ?_⟩
    rw [c]
    unfold Hit.start Hit.x
    rw [ite_eq_left rfl]
  · have t : p = h.taker := is.resolve_left c
    refine ⟨(read h.before h.taker h.market).lock, ?_⟩
    rw [t]
    unfold Hit.start Hit.y
    rw [ite_eq_right ne.symm]

theorem numbers_of {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {p : Pubkey}
    (is : p = h.loser ∨ p = h.taker) : Numbers (termsOf h.m) (bookOf h.m) (read h.before p h.market) :=
  numbers sane (done.parties is).1 done.records.2.2 (done.parties is).2

theorem sound {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) (fee : UInt64) :
    Sound (bookOf h.m) (h.start fee h.buyer) (h.start fee h.seller) := by
  have isM := done.records.2.2
  have limits := sane.2.2.1 h.market isM
  obtain ⟨-, -, -, longCut, shortCut, -⟩ := limits
  have b := buyer_is h
  have s := seller_is h
  have one (p : Pubkey) (is : p = h.loser ∨ p = h.taker) := (numbers_of done sane is).oneSide
  obtain ⟨lb, eb⟩ := start_eq h fee b done.two
  obtain ⟨ls, es⟩ := start_eq h fee s done.two
  rw [eb, es]
  have two := (buyer_seller done).1
  have pb := (done.parties b).1
  have ps := (done.parties s).1
  have ob := one h.buyer b
  have os := one h.seller s
  generalize h.buyer = u at two pb ps ob os ⊢
  generalize h.seller = v at two ps os ⊢
  have nodup : [u, v].Nodup :=
    List.nodup_cons.mpr ⟨fun has => two (List.mem_singleton.mp has),
      List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
  have sums := sane.1 [u, v] nodup (fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact pb
    · rw [List.mem_singleton.mp hq]
      exact ps) h.market isM
  have held (p : Pubkey) (is : PortfolioOf h.before h.pid h.dex p) :
      (TradeDone.read h.before p h.market).long.toNat =
        (((positions h.before p).filter (·.market = h.market)).map (Positions.units SIDE_LONG)).sum ∧
      (TradeDone.read h.before p h.market).short.toNat =
        (((positions h.before p).filter (·.market = h.market)).map (Positions.units SIDE_SHORT)).sum := by
    have e : (positions h.before p).filter (·.market = h.market) = legsIn h.before p h.market := rfl
    rw [e]
    unfold TradeDone.read
    rcases one_record (k := h.market) sane is with e | ⟨l, e, -, -⟩
    · simp only [e, List.map_nil, List.sum_nil]
      exact ⟨rfl, rfl⟩
    · simp only [e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Positions.units,
        TradeDone.positionOf]
      exact ⟨by split <;> rfl, by split <;> rfl⟩
  have x := held u pb
  have y := held v ps
  unfold heldIn at sums
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at sums
  have l := sums.1
  have r := sums.2.1
  rw [← x.1, ← y.1] at l
  rw [← x.2, ← y.2] at r
  unfold Hit.m
  generalize TradeDone.read h.before u h.market = ru at l r ob os ⊢
  generalize TradeDone.read h.before v h.market = rv at l r os ⊢
  generalize marketAt h.before h.market = m at l r longCut shortCut ⊢
  exact ⟨⟨longCut, shortCut⟩, ⟨ob, os⟩, l, r⟩

/-- Without a fee the premium average and the market's fees stay. -/
theorem free_fill {t : Impl.TradeStep.Terms} {o : Order} {m m' : Book} {a b a' b' : Position} {ta tb : Tally}
    (h : (fill t o m a b).eval = .ok (m', (a', ta), (b', tb))) (free : t.feeBps = 0) :
    m'.premium = m.premium ∧ m'.fees = m.fees := by
  simp only [fill, TradeFill.near_eq, TradeFill.dear_eq, Scalar.eval_ok_bind, Scalar.eval_ok_require] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, ⟨pool, x, y, debtA, debtB⟩, -, ⟨long, sold, bought⟩, -,
    ⟨short, covered, shorted⟩, -, value, -, _, -, z, h15, fewer, -, openLegs, -, ⟨a1, fa⟩, -, ⟨b1, fb⟩, -, h⟩ := h
  simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  refine ⟨?_, ?_⟩
  · change z.premium = m.premium
    simp only [Impl.TradeMoney.pay, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h15
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := h15
    dsimp only
    unfold Impl.TradeStep.movePremium
    simp only [free, decide_true, Bool.true_or, ↓reduceIte, ite_self]
  · have paid := Proofs.TradeMoney.pay_ok (Proofs.TradeMoney.split_ok _ _ _).2.2 h15
    refine UInt64.toNat_inj.mp ?_
    change z.fees.toNat = m.fees.toNat
    rw [paid.fees]
    have none_ (q : UInt64) : Proofs.TradeStep.feeOf t q = 0 := by
      unfold Proofs.TradeStep.feeOf
      rw [free, show (0 : UInt64).toNat = 0 from rfl, Nat.mul_zero]
      rfl
    rw [none_, none_]
    rfl

/-- **The market keeps its contracts, its money, its premium average and its fees.** -/
structure MarketKept (m m' : Book) : Prop where
  long : m'.long.contracts = m.long.contracts
  short : m'.short.contracts = m.short.contracts
  pool : m'.pool = m.pool
  premium : m'.premium = m.premium
  fees : m'.fees = m.fees

/-- A free fill between two settled positions that only hands contracts over leaves the market so. -/
theorem kept_of {t : Impl.TradeStep.Terms} {qty : UInt64} {m m' : Book} {a b a' b' : Position} {ta tb : Tally}
    (run : (fill t ⟨qty, 0⟩ m a b).eval = .ok (m', (a', ta), (b', tb))) (free : t.feeBps = 0) (so : Sound m a b)
    (qa : Proofs.Takeover.Quiet t.toTerms (TakeoverPiece.sideAt m a).k m.pool (asTrader a))
    (qb : Proofs.Takeover.Quiet t.toTerms (TakeoverPiece.sideAt m b).k m.pool (asTrader b))
    (over : (heldOf m.short a.short = 0 ∧ qty.toNat ≤ heldOf m.long b.long) ∨
      (heldOf m.long b.long = 0 ∧ qty.toNat ≤ heldOf m.short a.short)) : MarketKept m m' := by
  have zero := free_fill run free
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, booked, -⟩ := (Proofs.TradeFill.fill_ok run).parts
  have index (w : Position) : pick w.long m.long.k m.short.k = (TakeoverPiece.sideAt m w).k := by
    rw [TradeFill.pick_eq]
    unfold TakeoverPiece.sideAt
    by_cases c : w.long = 0 <;> simp [c]
  rw [index, index] at booked
  have pool := (Proofs.Takeover.bookBoth_quiet qa qb booked).1
  obtain ⟨closes, opens, -, isCloses, isOpens, longs, shorts, -⟩ := Proofs.TradeEffects.moves run so
  change closes = min qty.toNat (min (heldOf m.short a.short) (heldOf m.long b.long)) at isCloses
  change opens = qty.toNat - closes -
    min (qty.toNat - closes) (max (heldOf m.short a.short) (heldOf m.long b.long) - closes) at isOpens
  have none_ : closes = 0 ∧ opens = 0 := by omega
  obtain ⟨c0, o0⟩ := none_
  rw [c0, o0] at longs shorts
  exact ⟨UInt64.toNat_inj.mp longs, UInt64.toNat_inj.mp shorts, pool, zero.1, zero.2⟩

/-- A settled position stays quiet with another lock. -/
theorem quiet_lock {t : Impl.TradeStep.Terms} {m : Book} {x : Position} (n : Numbers t m x) (lock : UInt64) :
    Proofs.Takeover.Quiet t.toTerms (TakeoverPiece.sideAt m { x with lock := lock }).k m.pool
      (asTrader { x with lock := lock }) :=
  ⟨n.now.quiet.booked, n.now.quiet.owed, n.now.quiet.waits⟩

/-- A position with nothing on a side holds no contract of it. -/
theorem heldOf_none (s : Impl.Settle.Side) : heldOf s 0 = 0 := by
  unfold heldOf
  exact TakeoverPiece.worth_zero _ _

/-- The pure part of `over`: the taker's side of the fill holds nothing opposite, and no more is taken than held. -/
theorem over_of {m : Book} {x y : Position} {held qty lockX lockY : UInt64}
    (worth_ : held.toNat = TradeSides.worth (if x.long = 0 then m.short else m.long).units.toNat
      (if x.long = 0 then m.short else m.long).contracts.toNat (x.long + x.short).toNat)
    (some : 0 < held) (le : qty.toNat ≤ held.toNat) (one : x.long = 0 ∨ x.short = 0)
    (sides : (x.long = 0 ∨ y.short = 0) ∧ (x.short = 0 ∨ y.long = 0)) :
    let a : Position := if x.long = 0 then { x with lock := lockX } else { y with lock := lockY }
    let b : Position := if x.long = 0 then { y with lock := lockY } else { x with lock := lockX }
    (heldOf m.short a.short = 0 ∧ qty.toNat ≤ heldOf m.long b.long) ∨
      (heldOf m.long b.long = 0 ∧ qty.toNat ≤ heldOf m.short a.short) := by
  have z : (0 : UInt64).toNat = 0 := rfl
  rw [UInt64.lt_iff_toNat_lt, z, worth_] at some
  have has : x.long + x.short ≠ 0 := fun e => by
    rw [e, z, TakeoverPiece.worth_zero] at some
    exact Nat.lt_irrefl 0 some
  by_cases l : x.long = 0
  · have sh : x.short ≠ 0 := fun e => has (by rw [l, e]; rfl)
    have none_ : y.long = 0 := sides.2.resolve_left sh
    simp only [l, ↓reduceIte, UInt64.zero_add] at worth_ ⊢
    refine .inr ⟨by rw [none_]; exact heldOf_none _, ?_⟩
    unfold heldOf
    rw [← worth_]
    exact le
  · have sh : x.short = 0 := one.resolve_left l
    have none_ : y.short = 0 := sides.1.resolve_left l
    simp only [l, ↓reduceIte] at worth_ ⊢
    rw [sh, UInt64.add_zero] at worth_
    refine .inl ⟨by rw [none_]; exact heldOf_none _, ?_⟩
    unfold heldOf
    rw [← worth_]
    exact le

/-- The same from the two positions alone: `x` loses `qty` contracts, `y` takes them. -/
theorem kept_hand {t u : Impl.TradeStep.Terms} {qty held lockX lockY : UInt64} {m m' : Book}
    {x y a' b' : Position} {ta tb : Tally}
    (run : (fill t ⟨qty, 0⟩ m (if x.long = 0 then { x with lock := lockX } else { y with lock := lockY })
      (if x.long = 0 then { y with lock := lockY } else { x with lock := lockX })).eval =
        .ok (m', (a', ta), (b', tb)))
    (free : t.feeBps = 0 ∧ t.toTerms = u.toTerms)
    (so : Sound m (if x.long = 0 then { x with lock := lockX } else { y with lock := lockY })
      (if x.long = 0 then { y with lock := lockY } else { x with lock := lockX }))
    (nx : Numbers u m x) (ny : Numbers u m y)
    (worth_ : held.toNat = TradeSides.worth (if x.long = 0 then m.short else m.long).units.toNat
      (if x.long = 0 then m.short else m.long).contracts.toNat (x.long + x.short).toNat)
    (some : 0 < held) (le : qty.toNat ≤ held.toNat)
    (sides : (x.long = 0 ∨ y.short = 0) ∧ (x.short = 0 ∨ y.long = 0)) : MarketKept m m' := by
  have over := over_of (lockX := lockX) (lockY := lockY) worth_ some le nx.oneSide sides
  have quiet (c : Prop) [Decidable c] (v w : Position) (lv lw : UInt64) (nv : Numbers u m v) (nw : Numbers u m w) :
      Proofs.Takeover.Quiet t.toTerms
        (TakeoverPiece.sideAt m (if c then { v with lock := lv } else { w with lock := lw })).k m.pool
        (asTrader (if c then { v with lock := lv } else { w with lock := lw })) := by
    rw [free.2]
    split
    · exact quiet_lock nv _
    · exact quiet_lock nw _
  exact kept_of run free.1 so (quiet _ x y _ _ nx ny) (quiet _ y x _ _ ny nx) over

/-- **The takeover leaves its market's contracts, money, premium average and fees.** -/
theorem side_pure (m : Book) (x : Position) :
    (TakeoverPiece.sideAt m x).units = (if x.long = 0 then m.short else m.long).units ∧
      (TakeoverPiece.sideAt m x).contracts = (if x.long = 0 then m.short else m.long).contracts := by
  unfold TakeoverPiece.sideAt
  by_cases c : x.long = 0 <;> simp [c]

theorem input_side (i : Input) :
    i.side.units = (if i.x.long = 0 then i.m.short else i.m.long).units ∧
      i.side.contracts = (if i.x.long = 0 then i.m.short else i.m.long).contracts :=
  side_pure i.m i.x

theorem side_of (h : Hit) (gains other : UInt64) :
    (h.input gains other).side.units = (if h.x.long = 0 then (bookOf h.m).short else (bookOf h.m).long).units ∧
      (h.input gains other).side.contracts =
        (if h.x.long = 0 then (bookOf h.m).short else (bookOf h.m).long).contracts :=
  input_side (h.input gains other)

theorem market_kept {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {gains other : UInt64}
    {o : Output} {b : Between} (f : Filled h gains other o b) : MarketKept (bookOf h.m) o.m := by
  have so := sound done sane b.fee
  have nl := numbers_of done sane (.inl rfl)
  have nt := numbers_of done sane (.inr rfl)
  have le : b.qty.toNat ≤ b.held.toNat := by
    rw [(TakeoverPiece.taken_ok f.steps.qty).1]
    refine Nat.le_trans (Nat.min_le_right _ _) ?_
    rcases TakeoverPiece.needed_ok f.steps.need with e | ⟨_, -, -, -, c⟩
    · rw [e]
      exact Nat.le_refl _
    · omega
  have worth_ := TradeFill.worth_ok f.steps.held.1
  have side : (h.input gains other).side.units =
        (if h.x.long = 0 then (bookOf h.m).short else (bookOf h.m).long).units ∧
      (h.input gains other).side.contracts =
        (if h.x.long = 0 then (bookOf h.m).short else (bookOf h.m).long).contracts := by
    exact side_of h gains other
  rw [side.1, side.2] at worth_
  have some : 0 < b.held := f.steps.held.2
  have sides : (h.x.long = 0 ∨ h.y.short = 0) ∧ (h.x.short = 0 ∨ h.y.long = 0) := f.steps.sameSide
  have run := f.run
  generalize b.fee = fee at so run
  generalize b.qty = qty at le run
  generalize b.held = held at le worth_ some
  have eb : h.start fee h.buyer = if h.x.long = 0 then { h.x with lock := h.x.lock - fee }
      else { h.y with lock := h.y.lock } := by
    unfold Hit.buyer Hit.start
    split
    · rw [ite_eq_left rfl]
    · rw [ite_eq_right done.two.symm]
  have es : h.start fee h.seller = if h.x.long = 0 then { h.y with lock := h.y.lock }
      else { h.x with lock := h.x.lock - fee } := by
    unfold Hit.seller Hit.start
    split
    · rw [ite_eq_right done.two.symm]
    · rw [ite_eq_left rfl]
  rw [eb, es] at run so
  exact kept_hand (u := termsOf h.m) (x := h.x) (y := h.y) run ⟨rfl, rfl⟩ so nl nt worth_ some le sides

/-- So the market keeps everything but the units of its sides and the count of open positions. -/
theorem marketWith_kept {r : Rec.Market} {b : Book} (kept : MarketKept (bookOf r) b) :
    marketWith r b =
      { r with
        rawBasisLong := b.long.units
        rawBasisShort := b.short.units
        activeLegs := b.openLegs } := by
  unfold marketWith
  rw [kept.long, kept.short, kept.pool, kept.premium, kept.fees]
  rfl

end Percolator.Core.Proofs.TakeoverDone
