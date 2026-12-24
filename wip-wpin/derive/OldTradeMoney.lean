import Percolator.Core.Audit.Headline
import Percolator.Core.Audit.TradeOp11
import Percolator.Core.Audit.TradeOp23
import Percolator.Core.Proofs.Booked
import LeanSVM.Verify.Hygiene

/-! `MoneyIsThere` (old 9) and `NothingElseChanges` (old 11) of the Trade page, with their old texts, for every
successful call of Op 11 and Op 23, from the promises of the two pages and `Headline.KeepsSane`. The lemmas of `Booked`
speak of any records. -/
set_option autoImplicit false

namespace Percolator.Core.Derive.OldTradeMoney
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText Percolator.Core.Proofs Percolator.Core.Proofs.Booked

def NotATokenProgram (pid : Pubkey) : Prop := pid ≠ splTokenProgId ∧ pid ≠ splToken2022ProgId

def MoneyIsThere (d : Deal) : Prop := ∀ dex vault, tokens d.before vault ≤ tokens d.after vault ∧
  (tokens d.after vault = tokens d.before vault →
    MoneyBooked d.pid dex vault (d.a :: d.b :: d.fills.map (·.market)) d.before d.after)

/-- A sum over the positions in the markets `ms`, market by market. -/
theorem by_market (g : Rec.Leg → Nat) (L : List Rec.Leg) : ∀ ms : List Pubkey, ms.Nodup →
    ((L.filter (·.market ∈ ms)).map g).sum = (ms.map fun k => ((L.filter (·.market = k)).map g).sum).sum
  | [], _ => by
    rw [List.filter_eq_nil_iff.mpr fun l _ => by simp]
    rfl
  | k :: ms, once => by
    rw [List.nodup_cons] at once
    rw [sum_split g (·.market = k), List.filter_filter, List.filter_filter, List.map_cons, List.sum_cons,
      ← by_market g L ms once.2]
    have first : L.filter (fun l => decide (l.market = k) && decide (l.market ∈ k :: ms)) =
        L.filter (·.market = k) := List.filter_congr fun l _ => by
      by_cases e : l.market = k <;> simp [e]
    have rest : L.filter (fun l => decide (¬ l.market = k) && decide (l.market ∈ k :: ms)) =
        L.filter (·.market ∈ ms) := List.filter_congr fun l _ => by
      by_cases e : l.market = k
      · simp [e, once.1]
      · simp [e]
    rw [first, rest]

theorem nodup_of_map {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun m => h.1 (List.mem_map_of_mem m), nodup_of_map f l h.2⟩

/-- Outside the traded markets the gains are the same. -/
theorem outside {c c' : Chain} {p : Pubkey} {ms : List Pubkey} (once : ((positions c p).map (·.marketId)).Nodup)
    (once' : ((positions c' p).map (·.marketId)).Nodup)
    (same : ∀ l, l.market ∉ ms → (l ∈ positions c p ↔ l ∈ positions c' p)) :
    (((positions c p).filter (¬ ·.market ∈ ms)).map (·.posPnl.toNat)).sum =
      (((positions c' p).filter (¬ ·.market ∈ ms)).map (·.posPnl.toNat)).sum := by
  refine (List.Perm.map _ ((List.perm_ext_iff_of_nodup ?_ ?_).mpr fun l => ?_)).sum_nat
  · exact (nodup_of_map _ _ once).filter _
  · exact (nodup_of_map _ _ once').filter _
  · simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => ⟨(same l h.2).mp h.1, h.2⟩, fun h => ⟨(same l h.2).mpr h.1, h.2⟩⟩

def owed (c : Chain) (p k : Pubkey) : Nat := ((legsIn c p k).map (·.posPnl.toNat)).sum
theorem unpaid_eq (c : Chain) (p k : Pubkey) : unpaid c p k = (owed c p k : Int) := by
  unfold unpaid owed
  induction legsIn c p k with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem equity_split (c : Chain) (p : Pubkey) {ms : List Pubkey} (once : ms.Nodup) : equity c p =
    cash c p + ((ms.map (owed c p)).sum : Nat) +
      (((positions c p).filter (¬ ·.market ∈ ms)).map (·.posPnl.toNat)).sum := by
  have split := sum_split (fun l : Rec.Leg => l.posPnl.toNat) (·.market ∈ ms) (positions c p)
  rw [by_market _ _ ms once] at split
  have here : ms.map (owed c p) =
      ms.map fun k => (((positions c p).filter (·.market = k)).map (·.posPnl.toNat)).sum := rfl
  unfold equity
  rw [split, here, Int.natCast_add, Int.add_assoc]

def pot (m : Rec.Market) : Nat := m.realizedPool.toNat + m.insurance.toNat + m.rewardAccrued.toNat + m.buffer.toNat

theorem sums {α : Type} (pot' pot ua ub ua' ub' : α → Nat) (ra rb ca cb : α → Int) (l : List α)
    (each : ∀ x ∈ l, (pot' x + ua x + ub x : Int) + ra x + rb x = pot x + ua' x + ub' x + ca x + cb x) :
    (((l.map pot').sum + (l.map ua).sum + (l.map ub).sum : Nat) : Int) + (l.map ra).sum + (l.map rb).sum =
      ((l.map pot).sum + (l.map ua').sum + (l.map ub').sum : Nat) + (l.map ca).sum + (l.map cb).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have one := each x List.mem_cons_self
    have rest := ih fun y m => each y (List.mem_cons_of_mem _ m)
    simp only [List.map_cons, List.sum_cons]
    omega

theorem net_of (x : Int) : (x.toNat : Int) - (-x).toNat = x := by omega

/-- The numbers of `one_fill`. -/
theorem numbers {p' i' r' b' p i r b fb fs lb ls gb gs ub us ub' us' : Nat} {diff rb rs cb cs : Int}
    (own : (p' + i' : Int) = p + i + lb + ls - (gb - ub') - (gs - us')) (fees : (r' : Int) = r + fb + fs)
    (same : b' = b) (nb : (gb : Int) - lb = ub + rb) (ns : (gs : Int) - ls = us + rs) (eb : cb = diff + fb)
    (es : cs = -diff + fs) :
    (((p' + i' + r' + b' : Nat) + ub + us : Int) + rb + rs) = (p + i + r + b : Nat) + ub' + us' + cb + cs := by
  omega

theorem fold {c' c u' u o' o : Int} {C R : Int} (paid : c' + u' + o' = c + u + o + R - C) (same : o = o') :
    c' + u' + C = c + u + R := by omega

/-- In one market: the pot changes by what the two traders lose, are paid, and pay in fees. -/
theorem one_fill {d : Deal} {written : List Pubkey} (cost : ExactCost d) (money : MarketMoney d)
    (nothing : NothingElseChanges d written) {f : Fill} (mem : f ∈ d.fills) (two : f.buyer ≠ f.seller) :
    (pot (marketAt d.after f.market) + owed d.before f.buyer f.market + owed d.before f.seller f.market : Int) +
        f.result d.before f.buyer + f.result d.before f.seller =
      pot (marketAt d.before f.market) + owed d.after f.buyer f.market + owed d.after f.seller f.market +
        f.cost d.before f.buyer + f.cost d.before f.seller := by
  have fees := cost.2 f mem
  have own := money f mem
  have buffer : (f.m d.after).buffer = (f.m d.before).buffer := by rw [(nothing.2.2 f mem).2.1]
  dsimp only at own
  rw [unpaid_eq, unpaid_eq] at own
  have b : f.cost d.before f.buyer = f.priceDiff d.before + f.fee d.before f.buyer := by
    unfold Fill.cost
    rw [ite_eq_left rfl]
  have s : f.cost d.before f.seller = -f.priceDiff d.before + f.fee d.before f.seller := by
    unfold Fill.cost
    rw [ite_eq_right (Ne.symm two)]
  have net (p : Pubkey) : (f.gain d.before p : Int) - f.loss d.before p =
      owed d.before p f.market + f.result d.before p := by
    rw [← unpaid_eq]
    unfold Fill.gain Fill.loss
    exact net_of _
  have nb := net f.buyer
  have ns := net f.seller
  have same := congrArg UInt64.toNat buffer
  have fees' : ((f.m d.after).rewardAccrued.toNat : Int) =
      (f.m d.before).rewardAccrued.toNat + f.fee d.before f.buyer + f.fee d.before f.seller := by
    rw [fees]
    rfl
  exact numbers own fees' same nb ns b s

theorem trader {d : Deal} {written : List Pubkey} (cost : ExactCost d) (nothing : NothingElseChanges d written)
    (sane : Sane d.before d.pid d.dex) (sane' : Sane d.after d.pid d.dex) (apart : (d.fills.map (·.market)).Nodup)
    {p : Pubkey} (mine : p ∈ [d.a, d.b]) (is : PortfolioOf d.before d.pid d.dex p)
    (is' : PortfolioOf d.after d.pid d.dex p) :
    cash d.after p + (d.fills.map fun f => owed d.after p f.market).sum + (d.fills.map (·.cost d.before p)).sum =
      cash d.before p + (d.fills.map fun f => owed d.before p f.market).sum +
        (d.fills.map (·.result d.before p)).sum := by
  have paid := cost.1 p mine
  have rest := outside (sane.2.1 p is).2.2.1 (sane'.2.1 p is').2.2.1 (nothing.2.1 p mine).2
  rw [equity_split d.after p apart, equity_split d.before p apart, List.map_map, List.map_map] at paid
  simp only [Function.comp_def] at paid
  exact fold paid (congrArg Nat.cast rest)

theorem moneyIsThere {d : Deal} {written : List Pubkey} (cost : ExactCost d) (money : MarketMoney d)
    (nothing : NothingElseChanges d written) (stay : AccountsStay d) (sane : Sane d.before d.pid d.dex)
    (sane' : Sane d.after d.pid d.dex) (notToken : NotATokenProgram d.pid)
    (isA : PortfolioOf d.before d.pid d.dex d.a) (isB : PortfolioOf d.before d.pid d.dex d.b) (two : d.a ≠ d.b)
    (apart : (d.fills.map (·.market)).Nodup)
    (markets : ∀ f ∈ d.fills, MarketOf d.before d.pid d.dex f.market ∧
      (f.buyer = d.a ∧ f.seller = d.b ∨ f.buyer = d.b ∧ f.seller = d.a))
    (guest : ∀ k ∈ written, tokens d.before k = 0 ∧ ∀ dex, owedBy d.before d.pid dex k = 0 ∧
      owedBy d.after d.pid dex k = 0) : MoneyIsThere d := by
  have isA' := stay.1 d.a (by simp)
  have isB' := stay.1 d.b (by simp)
  have mine : ∀ k ∈ d.a :: d.b :: d.fills.map (·.market), tokens d.before k = 0 := fun k m => by
    have own : (d.before.acctOrEmpty k).owner = d.pid := by
      rcases List.mem_cons.mp m with rfl | m
      · exact isA.1
      rcases List.mem_cons.mp m with rfl | m
      · exact isB.1
      obtain ⟨f, m, rfl⟩ := List.mem_map.mp m
      exact (markets f (by assumption)).1.1
    unfold tokens
    dsimp only
    rw [own]
    exact ite_eq_right fun h => h.elim notToken.1 notToken.2
  have other (k : Pubkey) (no : k ∉ d.a :: d.b :: d.fills.map (·.market)) :
      k ∈ written ∨ d.after.acctOrEmpty k = d.before.acctOrEmpty k := by
    refine Classical.byCases (.inl ·) fun out => .inr (nothing.1 k fun m => ?_)
    simp only [List.cons_append, List.mem_cons, List.mem_append, not_or] at m no
    rcases m with m | m | m | m
    · exact no.1 m
    · exact no.2.1 m
    · exact out m
    · exact no.2.2 m
  intro dex vault
  refine ⟨?_, fun still => ⟨?_, fun k no => ?_⟩⟩
  · by_cases m : vault ∈ d.a :: d.b :: d.fills.map (·.market)
    · rw [mine vault m]
      exact Nat.zero_le _
    · rcases other vault m with w | same
      · rw [(guest vault w).1]
        exact Nat.zero_le _
      · unfold tokens
        rw [same]
        exact Nat.le_refl _
  · rw [still]
    refine congrArg (· + _) ?_
    have ta := trader cost nothing sane sane' apart (by simp) isA isA'
    have tb := trader cost nothing sane sane' apart (by simp) isB isB'
    have all := sums (fun f : Fill => pot (marketAt d.after f.market)) (fun f => pot (marketAt d.before f.market))
      (fun f => owed d.before d.a f.market) (fun f => owed d.before d.b f.market)
      (fun f => owed d.after d.a f.market) (fun f => owed d.after d.b f.market)
      (·.result d.before d.a) (·.result d.before d.b) (·.cost d.before d.a) (·.cost d.before d.b) d.fills
      fun f mem => by
        rcases (markets f mem).2 with ⟨x, y⟩ | ⟨x, y⟩
        · have := one_fill cost money nothing mem (x ▸ y ▸ two)
          rw [x, y] at this
          exact this
        · have := one_fill cost money nothing mem (x ▸ y ▸ two.symm)
          rw [x, y] at this
          omega
    simp only [owedByAll, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    rw [owedBy_portfolio isA, owedBy_portfolio isA', owedBy_portfolio isB, owedBy_portfolio isB',
      List.map_congr_left (g := fun f : Fill => if d.dex = dex then pot (marketAt d.after f.market) else 0)
        fun f m => owedBy_market (stay.2.1 f m),
      List.map_congr_left (g := fun f : Fill => if d.dex = dex then pot (marketAt d.before f.market) else 0)
        fun f m => owedBy_market (markets f m).1]
    by_cases e : d.dex = dex
    · simp only [ite_eq_left e]
      unfold cash at ta tb
      omega
    · simp only [ite_eq_right e]
  · rcases other k no with w | same
    · rw [((guest k w).2 dex).1, ((guest k w).2 dex).2]
    · exact owedBy_same same

/-- The markets of a list in strictly ascending number are passed once each. -/
theorem once {c : Chain} {pid dex a b : Pubkey} {ms : List Pubkey} (is : Passed c pid dex a b ms) : ms.Nodup :=
  (List.pairwise_map.mp is.2.2.1).imp fun lt e => absurd (e ▸ lt) (Nat.lt_irrefl _)

theorem lines (ms : List Pubkey) (ix : ByteArray) : (orders ms ix).map (·.market) = ms := by
  unfold orders
  rw [List.map_map]
  exact List.zipIdx_map_fst 0 ms

theorem traded_once {ms : List Pubkey} (h : ms.Nodup) (ix : ByteArray) : ((traded ms ix).map (·.market)).Nodup ∧
    ∀ o ∈ traded ms ix, o.market ∈ ms := by
  have sub := (List.filter_sublist (p := (·.qty ≠ 0)) (l := orders ms ix)).map (·.market)
  rw [lines] at sub
  exact ⟨h.sublist sub, fun o m => sub.subset (List.mem_map_of_mem m)⟩

def OldText (d : Deal) (written : List Pubkey) : Prop := Sane d.after d.pid d.dex ∧ (NotATokenProgram d.pid → MoneyIsThere d) ∧
  NothingElseChanges d written

theorem op11 (onlyIf : TradeOp11.OnlyIf) (does : TradeOp11.WhatItDoes) (keeps : Headline.KeepsSane) :
    ∀ t : TradeOp11.Call, t.Happened → OldText t.deal [] := by
  intro t h
  obtain ⟨⟨-, -, cost, -, -, -, -, -, money, -, nothing, stay, -⟩, -⟩ := does t h
  have sane' := keeps _ { t with enough := Nat.zero_le _ } t.dex.key h.1 (fun same => absurd same (by decide)) h.2
  refine ⟨sane', fun notToken => ?_, nothing⟩
  obtain ⟨two, -, -, -, -, -, -, -, isA, isB, -, -, -, -, passed⟩ := (onlyIf t h).1
  obtain ⟨apart, among⟩ := traded_once (once passed) t.ix
  have names : t.fills.map (·.market) = (traded t.keys t.ix).map (·.market) := by
    unfold TradeOp11.Call.fills
    rw [List.map_map]
    rfl
  refine moneyIsThere cost money nothing stay h.2 sane' notToken isA isB two (names ▸ apart) (fun f m => ?_)
    fun k m => nomatch m
  obtain ⟨o, at_, rfl⟩ := List.mem_map.mp m
  exact ⟨(passed.2.1 _ (among o at_)).1, .inl ⟨rfl, rfl⟩⟩

theorem op23 (onlyIf : TradeOp23.OnlyIf) (does : TradeOp23.WhatItDoes) (good : TradeOp23.OnlyGoodAnswers)
    (keeps : Headline.KeepsSane) : ∀ t : TradeOp23.Call, t.Happened → OldText t.deal [t.ctx.key] := by
  intro t h
  obtain ⟨⟨-, -, cost, -, -, -, -, -, money, -, nothing, stay, -⟩, -⟩ := does t h
  have sane' := keeps _ { t with enough := Nat.zero_le _ } t.dex.key h.1 (fun same => absurd same (by decide)) h.2
  refine ⟨sane', fun notToken => ?_, nothing⟩
  obtain ⟨two, -, -, -, -, -, -, -, isA, isB, -, -, -, -, -, owner, -, -, notCore, not1, not2, -, passed⟩ :=
    (onlyIf t h).1
  obtain ⟨apart, among⟩ := traded_once (once passed) t.ix
  have names : t.fills.map (·.market) = t.orders.map (·.market) := by
    unfold TradeOp23.Call.fills TradeOp23.fillsAt
    rw [List.map_map]
    have fst := congrArg (List.map (·.market)) (List.zipIdx_map_fst 0 t.orders)
    rw [List.map_map] at fst
    exact fst
  refine moneyIsThere cost money nothing stay h.2 sane' notToken isA isB two (names ▸ apart) (fun f m => ?_)
    fun k m => ?_
  · obtain ⟨⟨o, j⟩, at_, rfl⟩ := List.mem_map.mp m
    refine ⟨(passed.2.1 _ (among o (List.fst_mem_of_mem_zipIdx at_))).1, ?_⟩
    by_cases buys : o.flag2 = true
    · exact .inl ⟨ite_eq_left buys, ite_eq_left buys⟩
    · exact .inr ⟨ite_eq_right buys, ite_eq_right buys⟩
  · obtain rfl := List.mem_singleton.mp m
    have magic := (good t h).1.2.1
    have own : (t.c.acctOrEmpty t.ctx.key).owner = t.matcher.key := owner
    refine ⟨?_, fun dex => ⟨owedBy_owner (own ▸ notCore), ?_⟩⟩
    · unfold tokens
      dsimp only
      change (if (t.c.acctOrEmpty t.ctx.key).owner = _ ∨ (t.c.acctOrEmpty t.ctx.key).owner = _ then _ else _) = _
      rw [own]
      exact ite_eq_right fun h => h.elim not1 not2
    · change byteArrayReadU32 (t.after.acctOrEmpty t.ctx.key).data 0 = _ at magic
      exact (ite_eq_right fun m => absurd (magic.symm.trans m.2.2.1) (by decide)).trans
        (ite_eq_right fun p => absurd (magic.symm.trans p.2.2.1) (by decide))

end Percolator.Core.Derive.OldTradeMoney

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Derive.OldTradeMoney."
