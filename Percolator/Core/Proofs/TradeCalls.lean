import Percolator.Core.Proofs.TradeJoin
import Percolator.Core.Proofs.TradeDone

/-!
# The calls of a trade: what must pass, so that the program accepts

`Done` says what an accepted call did. `Passes` is the other direction: all that the program checks before it writes.
The proof of the program gives an accepted call from `Passes`, and the sentences "it works" (16 to 18) are proved here
as far as `Passes`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeCalls

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill (Position Book Order Purse)
open Percolator.Core.Proofs.TradeBatch (Offer Result whole)
open Percolator.Core.Proofs.TradeDone (Header YoungFor otherCredit)

open Classical in
/-- What the program checks of a call, on the chain before it: `a` is the buyer (Op 11) or the taker (Op 23), `b` the
    other one, `maker` says that `b` signs nothing and so has to be up to date everywhere. -/
structure Passes (c : Chain) (pid dex a b : Pubkey) (fills : List Fill) (maker : Bool) : Prop where
  two : a ≠ b
  apart : (fills.map (·.market)).Nodup
  few : fills.length ≤ 8
  records : PortfolioOf c pid dex a ∧ PortfolioOf c pid dex b
  markets : ∀ f ∈ fills, MarketOf c pid dex f.market ∧ (f.buyer = a ∧ f.seller = b ∨ f.buyer = b ∧ f.seller = a)
  numbers : ∀ p ∈ [a, b], ∀ f ∈ fills, ∀ l ∈ positions c p, l.market ≠ f.market → l.marketId ≠ (f.m c).marketId
  distinct : (fills.map fun f => (f.m c).marketId).Nodup
  header : ∀ f ∈ fills, Header c f
  fresh : Fresh c a (fills.map (·.market)) ∧ Fresh c b (fills.map (·.market))
  makerFresh : maker = true → Fresh c b []
  calculation : ∃ (otherA otherB : UInt64) (r : List (Offer × Result) × (Purse × List Position) ×
      (Purse × List Position)),
    otherA.toNat = min (otherCredit c a (fills.map (·.market))) (2 ^ 64 - 1) ∧
    otherB.toNat = min (otherCredit c b (fills.map (·.market))) (2 ^ 64 - 1) ∧
    (whole (decide (YoungFor c a fills)) (decide (YoungFor c b fills)) otherA otherB (Proofs.TradeDone.purseOf c a)
      (Proofs.TradeDone.purseOf c b) (fills.map (Proofs.TradeDone.offerOf ⟨c, c, pid, dex, a, b, fills⟩))).eval = .ok r

/-- The markets of a call, as the program asks for them: they are markets of this DEX, their numbers ascend, and they are
    exactly the traded ones and those in which one of the two holds a position. -/
def Listed (c : Chain) (pid dex a b : Pubkey) (fills : List Fill) : Prop :=
  ∃ ms : List Pubkey, (∀ k ∈ ms, MarketOf c pid dex k) ∧
    (ms.map fun k => (marketAt c k).marketId.toNat).Pairwise (· < ·) ∧
    ∀ k, k ∈ ms ↔ k ∈ fills.map (·.market) ∨ ∃ p ∈ [a, b], ∃ l ∈ positions c p, l.market = k

/-- Different listed markets have different numbers. -/
theorem number_of {c : Chain} {ms : List Pubkey}
    (up : (ms.map fun k => (marketAt c k).marketId.toNat).Pairwise (· < ·)) {j k : Pubkey} (hj : j ∈ ms) (hk : k ∈ ms)
    (same : (marketAt c j).marketId = (marketAt c k).marketId) : j = k := by
  induction ms with
  | nil => cases hj
  | cons x l ih =>
    rw [List.map_cons, List.pairwise_cons] at up
    have no (y : Pubkey) (hy : y ∈ l) (e : (marketAt c x).marketId = (marketAt c y).marketId) : False := by
      have := up.1 _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
      rw [e] at this
      exact Nat.lt_irrefl _ this
    rcases List.mem_cons.mp hj with rfl | hj' <;> rcases List.mem_cons.mp hk with rfl | hk'
    · rfl
    · exact (no k hk' same).elim
    · exact (no j hj' same.symm).elim
    · exact ih up.2 hj' hk'

theorem ids_of {c : Chain} {pid dex a b : Pubkey} {fills : List Fill} (sane : Sane c pid dex)
    (first : PortfolioOf c pid dex a) (second : PortfolioOf c pid dex b)
    (once : (fills.map (·.market)).Nodup) (listed : Listed c pid dex a b fills) :
    (∀ p ∈ [a, b], ∀ f ∈ fills, ∀ l ∈ positions c p, l.market ≠ f.market → l.marketId ≠ (f.m c).marketId) ∧
    (fills.map fun f => (f.m c).marketId).Nodup := by
  obtain ⟨ms, -, up, each⟩ := listed
  have inFills (f : Fill) (hf : f ∈ fills) : f.market ∈ ms := (each _).mpr (.inl (List.mem_map_of_mem hf))
  refine ⟨fun p hp f hf l hl other same => other ?_, ?_⟩
  · have isP : PortfolioOf c pid dex p := by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact first
      rcases List.mem_cons.mp hp with rfl | hp
      · exact second
      cases hp
    have id := ((sane.2.1 p isP).2.2.2 l hl).2.1
    refine number_of up ((each _).mpr (.inr ⟨p, hp, l, hl, rfl⟩)) (inFills f hf) ?_
    exact id.symm.trans same
  · have e : (fills.map fun f => (f.m c).marketId) = (fills.map (·.market)).map fun k => (marketAt c k).marketId := by
      rw [List.map_map]
      rfl
    rw [e, List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun hj hk ne same => ne ?_) once
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hj
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hk
    exact number_of up (inFills f hf) (inFills g hg) same

theorem length_le_of_inside {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l m : List α}, l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, nodup, inside => by
    obtain ⟨notin, rest⟩ := List.nodup_cons.mp nodup
    have ha := inside a List.mem_cons_self
    have := length_le_of_inside (m := m.erase a) rest fun x hx =>
      (List.mem_erase_of_ne fun e : x = a => notin (e ▸ hx)).mpr (inside x (List.mem_cons_of_mem _ hx))
    have := List.length_erase_of_mem ha
    have := List.length_pos_of_mem ha
    rw [List.length_cons]
    omega

/-- **Two traders who can trade never need more than 16 markets passed**: each portfolio has 8 places. So a limit of
    16 markets for a call hides nothing; two traders with 15 markets between them are covered. -/
theorem listed_length {c : Chain} {a b : Pubkey} {fills : List Fill} {ms : List Pubkey}
    (can : CanTrade c a b fills) (up : (ms.map fun k => (marketAt c k).marketId.toNat).Pairwise (· < ·))
    (each : ∀ k, k ∈ ms → k ∈ fills.map (·.market) ∨ ∃ p ∈ [a, b], ∃ l ∈ positions c p, l.market = k) :
    ms.length ≤ 16 := by
  have nodup : ms.Nodup := by
    rw [List.pairwise_map] at up
    exact up.imp fun {x y} (h : (marketAt c x).marketId.toNat < (marketAt c y).marketId.toNat) (e : x = y) =>
      Nat.lt_irrefl _ (e ▸ h)
  let of (p : Pubkey) := ((positions c p).map (·.market) ++ fills.map (·.market)).eraseDups
  have eight (p : Pubkey) (hp : p ∈ [a, b]) : (of p).length ≤ 8 := (can.2.2.2.2 p hp).2.2
  have inside : ms ⊆ of a ++ of b := by
    intro k hk
    have in_ (p : Pubkey) (h : k ∈ fills.map (·.market) ∨ ∃ l ∈ positions c p, l.market = k) : k ∈ of p := by
      refine List.mem_eraseDups.mpr (List.mem_append.mpr ?_)
      rcases h with h | ⟨l, hl, e⟩
      · exact .inr h
      · exact .inl (List.mem_map.mpr ⟨l, hl, e⟩)
    refine List.mem_append.mpr ?_
    rcases each k hk with h | ⟨p, hp, h⟩
    · exact .inl (in_ a (.inl h))
    rcases List.mem_cons.mp hp with rfl | hp
    · exact .inl (in_ _ (.inr h))
    rcases List.mem_cons.mp hp with rfl | hp
    · exact .inr (in_ _ (.inr h))
    cases hp
  have := length_le_of_inside nodup fun _ h => inside h
  have := eight a List.mem_cons_self
  have := eight b (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [List.length_append] at *
  omega

/-- The calculation gets the same numbers from `Done`'s reading of the chain as from `CanTrade`'s. -/
theorem offerOf_eq {c : Chain} {pid dex a b : Pubkey} {fills : List Fill} (f : Fill) :
    Proofs.TradeDone.offerOf ⟨c, c, pid, dex, a, b, fills⟩ f = Proofs.TradeRead.offerOf c a b f := by
  have held (p : Pubkey) : Proofs.TradeDone.read c p f.market =
      Proofs.TradeRead.holding (Proofs.TradeRead.legAt c p f.market) := by
    unfold Proofs.TradeDone.read Proofs.TradeRead.legAt
    cases legsIn c p f.market with
    | nil => rfl
    | cons l _ => rfl
  unfold Proofs.TradeDone.offerOf Proofs.TradeRead.offerOf
  rw [held, held]
  rfl

theorem held_of_position {c : Chain} {p k : Pubkey} (some : position c p k ≠ 0) :
    ∃ l ∈ positions c p, l.market = k ∧ l.side ≠ SIDE_FLAT := by
  refine Classical.byContradiction fun none => some ?_
  have zeros : ∀ x ∈ (legsIn c p k).map (fun l => if l.side = SIDE_LONG then (contracts l (marketAt c k) : Int)
      else if l.side = SIDE_SHORT then -(contracts l (marketAt c k) : Int) else 0), x = 0 := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    have flat : l.side = SIDE_FLAT := Classical.byContradiction fun ne => by
      have := List.mem_filter.mp hl
      exact none ⟨l, this.1, by simpa using this.2, ne⟩
    rw [flat, ite_eq_right (by decide), ite_eq_right (by decide)]
  have sum (l : List Int) (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.sum_cons, h a List.mem_cons_self, ih fun x m => h x (List.mem_cons_of_mem _ m)]
      rfl
  exact sum _ zeros

/-- A priced trader who can do the trade has young prices also in all active traded markets: what does not only close
    needs a young price anyway, and who only closes holds a position there. -/
theorem youngFor {c : Chain} {a b p : Pubkey} {fills : List Fill} (can : CanTrade c a b fills)
    (who : ∀ f ∈ fills, p = f.buyer ∨ p = f.seller) (priced : Priced c p) : YoungFor c p fills := by
  refine ⟨priced, fun f hf active => ?_⟩
  obtain ⟨some, -, -, -, -, -, -, young, -⟩ := (can.1 f hf).2
  by_cases h : f.bothClose c < f.qty
  · exact young h active
  have le : f.qty ≤ (-position c f.buyer f.market).toNat ∧ f.qty ≤ (position c f.seller f.market).toNat := by
    unfold Fill.bothClose at h
    omega
  have nonzero : position c p f.market ≠ 0 := by
    rcases who f hf with rfl | rfl <;> omega
  obtain ⟨l, hl, rfl_, side⟩ : ∃ l ∈ positions c p, l.market = f.market ∧ l.side ≠ SIDE_FLAT :=
    held_of_position nonzero
  have := priced l hl side
  rw [rfl_] at this
  exact this active

open Classical in
/-- **Sentence 17 as far as the program's checks**: if both can do these trades, everything that the program checks
    holds. -/
theorem passes_of_canTrade {c : Chain} {pid dex a b vault : Pubkey} {fills : List Fill} {maker : Bool}
    (sane : Sane c pid dex) (backed : VaultCovers c pid dex vault)
    (first : PortfolioOf c pid dex a) (second : PortfolioOf c pid dex b) (two : a ≠ b)
    (markets : ∀ f ∈ fills, MarketOf c pid dex f.market ∧ (f.buyer = a ∧ f.seller = b ∨ f.buyer = b ∧ f.seller = a))
    (once : (fills.map (·.market)).Nodup) (listed : Listed c pid dex a b fills)
    (makerFresh : maker = true → Fresh c b []) (can : CanTrade c a b fills) :
    Passes c pid dex a b fills maker := by
  have g : Proofs.TradeRead.Ground c pid dex a b fills :=
    ⟨sane, first, second, two, markets, once⟩
  obtain ⟨numbers, distinct⟩ := ids_of sane first second once listed
  have header (f : Fill) (hf : f ∈ fills) : Header c f := by
    obtain ⟨-, price, priced, status, redA, redB, -, young, -⟩ := (can.1 f hf).2
    have small : f.qty < 2 ^ 64 := (g.real can hf).qty
    exact ⟨⟨small, price⟩, ⟨UInt64.pos_iff_ne_zero.mpr (by
      intro z
      rw [z] at priced
      exact absurd priced (by decide)), status⟩, ⟨redA, redB⟩, young⟩
  have ready (p : Pubkey) (hp : p ∈ [a, b]) := (can.2.2.2.2 p hp).1.1
  have traders (f : Fill) (hf : f ∈ fills) : (a = f.buyer ∨ a = f.seller) ∧ (b = f.buyer ∨ b = f.seller) := by
    rcases (markets f hf).2 with ⟨x, y⟩ | ⟨x, y⟩
    · exact ⟨.inl x.symm, .inr y.symm⟩
    · exact ⟨.inr y.symm, .inl x.symm⟩
  have youngA : Priced c a → decide (YoungFor c a fills) = true := fun h =>
    decide_eq_true (youngFor can (fun f hf => (traders f hf).1) h)
  have youngB : Priced c b → decide (YoungFor c b fills) = true := fun h =>
    decide_eq_true (youngFor can (fun f hf => (traders f hf).2) h)
  refine ⟨two, once, Proofs.TradeRead.few g can, ⟨first, second⟩, markets, numbers, distinct, header,
    ⟨ready a List.mem_cons_self, ready b (List.mem_cons_of_mem _ List.mem_cons_self)⟩, makerFresh, ?_⟩
  have fitsA : otherCredit c a (fills.map (·.market)) < 2 ^ 64 := Proofs.TradeRead.credit_fits sane backed first
  have fitsB : otherCredit c b (fills.map (·.market)) < 2 ^ 64 := Proofs.TradeRead.credit_fits sane backed second
  have word (n : Nat) (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = min n (2 ^ 64 - 1) := by
    rw [UInt64.toNat_ofNat_of_lt' h]
    omega
  obtain ⟨r, run⟩ := Proofs.TradeRead.canTrade_works g can (youngA := decide (YoungFor c a fills))
    (youngB := decide (YoungFor c b fills)) (otherA := UInt64.ofNat (otherCredit c a (fills.map (·.market))))
    (otherB := UInt64.ofNat (otherCredit c b (fills.map (·.market)))) youngA youngB
    (by rw [UInt64.toNat_ofNat_of_lt' fitsA]; exact Nat.le_of_eq rfl)
    (by rw [UInt64.toNat_ofNat_of_lt' fitsB]; exact Nat.le_of_eq rfl)
  refine ⟨_, _, r, word _ fitsA, word _ fitsB, ?_⟩
  rw [show fills.map (Proofs.TradeDone.offerOf ⟨c, c, pid, dex, a, b, fills⟩) =
      fills.map (Proofs.TradeRead.offerOf c a b) from List.map_congr_left fun f _ => offerOf_eq f]
  exact run

/-- **An order that may only reduce never opens anything**: in an accepted trade, a trader with that flag neither opens
    nor takes over a contract. -/
theorem onlyReduces {d : Deal} {matcher : List Pubkey} (done : Proofs.TradeDone.Done d matcher) {f : Fill}
    (hf : f ∈ d.fills) :
    (f.buyerOnlyReduces → f.adds d.before f.buyer = 0) ∧
    (f.sellerOnlyReduces → f.seller ≠ f.buyer → f.adds d.before f.seller = 0) := by
  have h := (done.header f hf).reduces
  constructor
  · intro only
    have held := h.1 only
    unfold Fill.adds Fill.bothOpen Fill.handedOver Fill.bothClose
    split <;> rename_i who <;> simp at who <;> omega
  · intro only other
    have held := h.2 only
    unfold Fill.adds Fill.bothOpen Fill.handedOver Fill.bothClose
    split <;> rename_i who <;> simp [other] at who <;> omega

end Percolator.Core.Proofs.TradeCalls
