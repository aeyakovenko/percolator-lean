import Percolator.Core.Proofs.NoRug
import Percolator.Core.Proofs.PaysStep
import Percolator.Core.Proofs.TradeLock
import Percolator.Core.Proofs.OtherDexes
import Percolator.Core.Proofs.TakeoverSane
import Percolator.Core.Proofs.TakeoverTaker

/-!
# Every call settles what it touches

`NoRug.Settles`: a position that keeps its market and side is left as it was, or it is now settled at the index that its
market had. Here the general step, and the trades and the takeover.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.NoRug

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.TradeText (Deal legsIn)
open Percolator.Core.Audit.TakeoverText (Hit)

/-- One for each `IxOp`. -/
def SettlesOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg data calls,
  dep.entrypoint = Percolator.Core.program → Sane c dep.progId dex → byteArrayRead data 0 = op →
  EntryStep dep c (.ours metas sg data calls) c' → PortfolioOf c dep.progId dex p → Settles c c' p

theorem settles_of_handler {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → ∀ dex p, Sane d.c d.pid dex → PortfolioOf d.c d.pid dex p →
      Settles d.c d.committed p) :
    SettlesOpStep op := by
  intro dep dex p c c' metas sg data calls entry sane byte step is
  refine Pays.of_call routed (Q := fun b => Settles c b p) entry byte step (fun d ok pid same _ _ => ?_)
  have := each d ok dex p (by rw [pid, same]; exact sane) (by rw [pid, same]; exact is)
  rwa [same] at this

/-- Each position that `p` holds afterwards on a side was there before, or is at the index its market had, at a
factor no larger than it had. -/
theorem settles_of_now {a b : Chain} {pid dex p : Pubkey} (sane : Sane a pid dex) (is : PortfolioOf a pid dex p)
    (each : ∀ l' ∈ positions b p, l'.side ≠ SIDE_FLAT →
      l' ∈ positions a p ∨ l'.entryK = index (marketAt a l'.market) l'.side ∧
        ∀ l ∈ positions a p, l.market = l'.market → l.side = l'.side → l'.factor.toNat ≤ l.factor.toNat) :
    Settles a b p := by
  intro l first l' second market side
  obtain ⟨has, open_⟩ := List.mem_filter.mp second
  rcases each l' has (of_decide_eq_true open_) with held | now
  · exact .inl (Proofs.Lock.one_per_market sane is (List.mem_filter.mp first).1 held market)
  · exact .inr ⟨by rw [now.1, market, side], now.2 l (List.mem_filter.mp first).1 market.symm side.symm⟩

theorem settles_of_subset {a b : Chain} {pid dex p : Pubkey} (sane : Sane a pid dex) (is : PortfolioOf a pid dex p)
    (held : ∀ l' ∈ sided b p, l' ∈ sided a p) : Settles a b p :=
  settles_of_now sane is fun l' has open_ =>
    .inl (List.mem_filter.mp (held l' (List.mem_filter.mpr ⟨has, decide_eq_true open_⟩))).1

theorem settles_of_positions {a b : Chain} {pid dex p : Pubkey} (sane : Sane a pid dex) (is : PortfolioOf a pid dex p)
    (same : positions b p = positions a p) : Settles a b p :=
  settles_of_now sane is fun _ has _ => .inl (same ▸ has)

/-- A side of a position is written at the factor of the market that the position was settled to before. -/
theorem factor_le {a : Chain} {pid dex p : Pubkey} (sane : Sane a pid dex) (is : PortfolioOf a pid dex p)
    {l : Rec.Leg} (mem : l ∈ positions a p) (open_ : l.side ≠ SIDE_FLAT) {f : UInt64}
    (same : f = sideFactor l (marketAt a l.market)) : f.toNat ≤ l.factor.toNat := by
  have rules := (sane.2.1 p is).2.2.2 l mem
  rw [same]
  exact UInt64.le_iff_toNat_le.mp (rules.2.2.2.2.2.1 open_).2

open Proofs.TradeDone in
/-- After a trade, a position in a traded market is written at the factor that the side had before. -/
theorem trade_factor {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {p : Pubkey}
    (sane : Sane d.before d.pid d.dex) (one : p = d.a ∨ p = d.b) {f : Percolator.Core.Audit.TradeText.Fill} (mem : f ∈ d.fills) {l' : Rec.Leg}
    (has : l' ∈ positions d.after p) (at_ : l'.market = f.market) (open_ : l'.side ≠ SIDE_FLAT) :
    l'.factor = sideFactor l' (f.m d.before) := by
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have so := Proofs.TradeDone.sound done sane mem
  obtain ⟨ka, kb⟩ := fill_lock fd.run so
  have sides := Proofs.TradeEffects.one_side_after fd.run so
  have inLegs : l' ∈ legsIn d.after p f.market := List.mem_filter.mpr ⟨has, decide_eq_true at_⟩
  have finish : ∀ (y : Impl.TradeFill.Position) (lock : UInt64) (q g qS : UInt64) (n : Impl.TradeFill.Tally),
      Stored d.after p f.market (f.m d.before).marketId { y with lock } → (y.long = 0 ∨ y.short = 0) →
      SideKept (bookOf (f.m d.before)).long.factor q g y.long y.factor n →
      SideKept (bookOf (f.m d.before)).short.factor qS g y.short y.factor n →
      l'.factor = sideFactor l' (f.m d.before) := by
    intro y lock q g qS n stored oneSide long short
    unfold Stored at stored
    split at stored
    · rw [stored] at inLegs
      exact absurd inLegs List.not_mem_nil
    obtain ⟨r, r_is, holds⟩ := stored
    rw [r_is, List.mem_singleton] at inLegs
    subst inLegs
    have factor : l'.factor = y.factor := holds.numbers.2.1
    have side : l'.side = if y.long ≠ 0 then SIDE_LONG else if y.short ≠ 0 then SIDE_SHORT else SIDE_FLAT :=
      holds.side
    have d' : SIDE_SHORT ≠ SIDE_LONG := by decide
    by_cases has_ : y.long = 0
    · by_cases none : y.short = 0
      · rw [ite_eq_right (fun h => h has_), ite_eq_right (fun h => h none)] at side
        exact absurd side open_
      · rw [ite_eq_right (fun h => h has_), ite_eq_left none] at side
        rw [factor, (short none).1]
        unfold sideFactor
        rw [side, show (SIDE_SHORT == SIDE_LONG) = false from beq_eq_false_iff_ne.mpr d']
        rfl
    · rw [ite_eq_left has_] at side
      rw [factor, (long has_).1]
      unfold sideFactor
      rw [side]
      rfl
  have who : p = f.buyer ∨ p = f.seller := by
    rcases (done.markets f mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases one with h | h
    · exact .inl (h.trans h1.symm)
    · exact .inr (h.trans h2.symm)
    · exact .inr (h.trans h2.symm)
    · exact .inl (h.trans h1.symm)
  rcases who with buyer | seller
  · exact finish a' lockB _ _ _ ta (buyer ▸ fd.buyer) sides.1 ka.2.1 ka.2.2
  · exact finish b' lockS _ _ _ tb (seller ▸ fd.seller) sides.2 kb.2.1 kb.2.2

open Proofs.TradeDone in
theorem trade_settles {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {p : Pubkey}
    (sane : Sane d.before d.pid d.dex) (is : PortfolioOf d.before d.pid d.dex p) : Settles d.before d.after p := by
  by_cases one : p = d.a ∨ p = d.b
  rotate_left
  · have out : p ∉ d.fills.map (·.market) := fun traded => by
      obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
      have long := (done.markets f mem).1.2.1
      rw [is.2.1] at long
      exact absurd long (by decide)
    refine settles_of_positions sane is (positions_kept ?_)
    rw [kept done (.inl is.1) (fun e => one (.inl e)) (fun e => one (.inr e)) out]
  refine settles_of_now sane is fun l' has open_ => ?_
  by_cases traded : l'.market ∈ d.fills.map (·.market)
  rotate_left
  · have inLegs : l' ∈ legsIn d.after p l'.market := List.mem_filter.mpr ⟨has, decide_eq_true rfl⟩
    rw [(trader done one).2.2 l'.market traded] at inLegs
    exact .inl (List.mem_filter.mp inLegs).1
  have now := (settled_after done sane p (by rcases one with h | h <;> simp [h]) l' has open_).1
  obtain ⟨f, mem, at_⟩ := List.mem_map.mp traded
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have market : marketAt d.after l'.market = marketWith (f.m d.before) m' := by
    rw [← at_]
    exact fd.market
  have old : f.m d.before = marketAt d.before l'.market := by
    rw [← at_]
    rfl
  rw [market] at now
  refine .inr ⟨now.trans (by rw [← old]; rfl), fun l hl same side => ?_⟩
  have open' : l.side ≠ SIDE_FLAT := by rwa [side]
  refine factor_le sane is hl open' ?_
  rw [trade_factor done sane one mem has at_.symm open_, same, old]
  unfold sideFactor
  rw [side]

open Proofs.TakeoverDone in
/-- After a takeover, both positions in the market are written at the side's factor. -/
theorem takeover_factor {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {p : Pubkey}
    (one : p = h.loser ∨ p = h.taker) {l' : Rec.Leg} (has : l' ∈ positions h.after p) (at_ : l'.market = h.market)
    (open_ : l'.side ≠ SIDE_FLAT) : l'.factor = sideFactor l' h.m' := by
  obtain ⟨_, _, _, _, op⟩ := opened done sane
  obtain ⟨-, -, -, _, _, _, _, see, -⟩ := seen done sane op
  have inLegs : l' ∈ legsIn h.after p h.market := List.mem_filter.mpr ⟨has, decide_eq_true at_⟩
  have isFirst : ∀ {id : UInt64} {y : Impl.TradeFill.Position}, Proofs.TradeDone.Stored h.after p h.market id y →
      Percolator.Core.Audit.TakeoverText.positionAt h.after p h.market = l' := by
    intro id y stored
    unfold Proofs.TradeDone.Stored at stored
    split at stored
    · rw [stored] at inLegs
      exact absurd inLegs List.not_mem_nil
    obtain ⟨r, r_is, -⟩ := stored
    rw [r_is, List.mem_singleton] at inLegs
    unfold Percolator.Core.Audit.TakeoverText.positionAt
    change (legsIn h.after p h.market).headD _ = l'
    rw [r_is, inLegs]
    rfl
  rcases one with rfl | rfl
  · have x : h.x' = l' := isFirst op.loser.here
    rw [← x] at open_ ⊢
    exact (see.newX.resolve_left fun e => open_ (see.tidyX.empty.mpr e)).2.symm
  · have y : h.y' = l' := isFirst op.taker.here
    rw [← y]
    exact see.newY.2.symm

open Proofs.TakeoverDone in
theorem takeover_settles {h : Hit} (done : Done h) {dex p : Pubkey} (sane : Sane h.before h.pid dex)
    (is : PortfolioOf h.before h.pid dex p) : Settles h.before h.after p := by
  by_cases one : p = h.loser ∨ p = h.taker
  rotate_left
  · have notMarket : p ≠ h.market := fun e =>
      (by decide : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat)
        (is.2.1.symm.trans (e ▸ done.records.2.2.2.1))
    refine settles_of_positions sane is (positions_kept ?_)
    rw [stranger done (fun e => one (.inl e)) (fun e => one (.inr e)) notMarket]
  obtain ⟨-, -, others, -, -, was⟩ := party done one
  have here : dex = h.dex := Proofs.OtherDexes.one_dex (.inr is) (.inr was)
  rw [here] at sane is
  refine settles_of_now sane is fun l' has open_ => ?_
  by_cases traded : l'.market = h.market
  rotate_left
  · have inLegs : l' ∈ legsIn h.after p l'.market := List.mem_filter.mpr ⟨has, decide_eq_true rfl⟩
    rw [others l'.market traded] at inLegs
    exact .inl (List.mem_filter.mp inLegs).1
  have now := (settled_after done sane p (by rcases one with h | h <;> simp [h]) l' has open_).1
  obtain ⟨-, rawLong, rawShort, legs, market⟩ := market_after done sane
  rw [traded, market] at now
  refine .inr ⟨now.trans (by rw [traded]; rfl), fun l hl same side => ?_⟩
  have open' : l.side ≠ SIDE_FLAT := by rwa [side]
  refine factor_le sane is hl open' ?_
  have isM := done.records.2.2
  rw [takeover_factor done sane one has traded open_, show h.m' = marketAt h.after h.market from rfl,
    factors_stay done sane isM, same, traded]
  unfold sideFactor
  rw [side]

end Percolator.Core.Proofs.NoRug
