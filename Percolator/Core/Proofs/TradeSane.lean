import Percolator.Core.Proofs.TradeSentences

/-! **A trade keeps `Sane`.** For both trades at once, from `TradeDone.Done`. -/

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeBatch (Offer Result whole batch batch_iff)

/-- A market stays a market of the dex, with its number and status, and no account becomes one. -/
structure Markets (d : Deal) : Prop where
  iff : ∀ k, MarketOf d.after d.pid d.dex k ↔ MarketOf d.before d.pid d.dex k
  traded : ∀ f ∈ d.fills, ∃ book a' b' ta tb lockB lockS, Filled d f book a' b' ta tb lockB lockS
  other : ∀ k, MarketOf d.before d.pid d.dex k → k ∉ d.fills.map (·.market) →
    d.after.acctOrEmpty k = d.before.acctOrEmpty k
  kept : ∀ k, MarketOf d.before d.pid d.dex k → (marketAt d.after k).marketId = (marketAt d.before k).marketId ∧
    (marketAt d.after k).status = (marketAt d.before k).status

theorem inj_of_nodup_map {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l,
    f x = f y → x = y := by
  intro l
  induction l with
  | nil => exact fun _ x hx => absurd hx List.not_mem_nil
  | cons z l ih =>
    intro h x hx y hy e
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem hy') h.1
    · exact absurd (e ▸ List.mem_map_of_mem hx') h.1
    · exact ih h.2 x hx' y hy' e

theorem sizes_apart : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide

theorem markets_after {d : Deal} {matcher : List Pubkey} (done : Done d matcher) : Markets d := by
  obtain ⟨_, _, rs, a, b, -, -, calc_, written⟩ := done.calculation
  have len : rs.length = d.fills.length := by
    simp only [whole, Scalar.eval_ok_bind] at calc_
    obtain ⟨-, -, cA, -, cB, -, run⟩ := calc_
    have offers := (batch_iff.mp run).1
    simpa using congrArg List.length offers
  have market (f : Fill) (hf : f ∈ d.fills) : SameAccount d.before d.after f.market ∧
      ∃ book : Book, f.m d.after = marketWith (f.m d.before) book := by
    obtain ⟨n, hn, at_⟩ := List.mem_iff_getElem.mp hf
    have pair : (f, rs[n]'(by omega)) ∈ d.fills.zip rs := by
      refine List.mem_iff_getElem.mpr ⟨n, by rw [List.length_zip]; omega, ?_⟩
      rw [List.getElem_zip, at_]
    have m := written.markets _ pair
    exact ⟨m.1, _, m.2⟩
  have untouched (k : Pubkey) (nm : k ∉ d.fills.map (·.market)) (na : k ≠ d.a) (nb : k ≠ d.b) (nc : k ∉ matcher) :
      d.after.acctOrEmpty k = d.before.acctOrEmpty k := by
    refine written.only k fun h => ?_
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_cons.mp h with h | h
      · exact na h
      rcases List.mem_cons.mp h with h | h
      · exact nb h
      exact nc h
    · exact nm h
  have other : ∀ k, MarketOf d.before d.pid d.dex k → k ∉ d.fills.map (·.market) →
      d.after.acctOrEmpty k = d.before.acctOrEmpty k := by
    intro k is nm
    refine untouched k nm (fun e => ?_) (fun e => ?_) (fun h => (written.stranger k h).1 is.1)
    · exact sizes_apart (done.records.1.2.1.symm.trans (e ▸ is.2.1))
    · exact sizes_apart (done.records.2.2.1.symm.trans (e ▸ is.2.1))
  have traded : ∀ f ∈ d.fills, ∃ book a' b' ta tb lockB lockS, Filled d f book a' b' ta tb lockB lockS :=
    fun f hf => filled done hf
  have kept : ∀ k, MarketOf d.before d.pid d.dex k →
      (marketAt d.after k).marketId = (marketAt d.before k).marketId ∧
      (marketAt d.after k).status = (marketAt d.before k).status ∧
      (marketAt d.after k).dex = (marketAt d.before k).dex := by
    intro k is
    by_cases h : k ∈ d.fills.map (·.market)
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
      obtain ⟨-, book, e⟩ := market f hf
      change (f.m d.after).marketId = (f.m d.before).marketId ∧ (f.m d.after).status = (f.m d.before).status ∧
        (f.m d.after).dex = (f.m d.before).dex
      rw [e]
      exact ⟨rfl, rfl, rfl⟩
    · unfold marketAt
      rw [other k is h]
      exact ⟨rfl, rfl, rfl⟩
  refine ⟨fun k => ?_, traded, other, fun k is => ⟨(kept k is).1, (kept k is).2.1⟩⟩
  by_cases h : k ∈ d.fills.map (·.market)
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
    have is := (done.markets f hf).1
    have s := (market f hf).1
    have dx := (kept _ is).2.2
    unfold MarketOf
    rw [s.1, s.2.2.1, s.2.2.2, dx]
  by_cases is : MarketOf d.before d.pid d.dex k
  · have e := other k is h
    unfold MarketOf marketAt
    rw [e]
  refine ⟨fun m => ?_, fun m => absurd m is⟩
  have trader (p : Pubkey) (w : Purse) (ys : List Position) (t : Trader d p w ys)
      (pf : PortfolioOf d.before d.pid d.dex p) (e : k = p) : False :=
    sizes_apart (pf.2.1.symm.trans (t.account.2.2.1.symm.trans (e ▸ m.2.1)))
  by_cases na : k = d.a
  · exact (trader d.a _ _ written.first done.records.1 na).elim
  by_cases nb : k = d.b
  · exact (trader d.b _ _ written.second done.records.2 nb).elim
  by_cases nc : k ∈ matcher
  · exact absurd m.1 (written.stranger k nc).2
  have e := untouched k h na nb nc
  unfold MarketOf marketAt at m is
  rw [e] at m
  exact absurd m is

/-- A portfolio stays a portfolio of the dex, and no account becomes one. -/
theorem portfolios_after {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (p : Pubkey) :
    PortfolioOf d.after d.pid d.dex p ↔ PortfolioOf d.before d.pid d.dex p := by
  have markets := markets_after done
  obtain ⟨_, _, rs, a, b, -, -, calc_, written⟩ := done.calculation
  have trader (q : Pubkey) (w : Purse) (ys : List Position) (t : Trader d q w ys) :
      PortfolioOf d.after d.pid d.dex q ↔ PortfolioOf d.before d.pid d.dex q := by
    have dx : (portfolioAt d.after q).dex = (portfolioAt d.before q).dex := by rw [t.header]
    unfold PortfolioOf
    rw [t.account.1, t.account.2.2.1, t.account.2.2.2, dx]
  by_cases na : p = d.a
  · exact na ▸ trader d.a _ _ written.first
  by_cases nb : p = d.b
  · exact nb ▸ trader d.b _ _ written.second
  by_cases nc : p ∈ matcher
  · exact ⟨fun h => absurd h.1 (written.stranger p nc).2, fun h => absurd h.1 (written.stranger p nc).1⟩
  by_cases nm : p ∈ d.fills.map (·.market)
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp nm
    have is := (done.markets f hf).1
    have after := (markets.iff _).mpr is
    exact ⟨fun h => (sizes_apart (h.2.1.symm.trans after.2.1)).elim,
      fun h => (sizes_apart (h.2.1.symm.trans is.2.1)).elim⟩
  have e : d.after.acctOrEmpty p = d.before.acctOrEmpty p := by
    refine written.only p fun h => ?_
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_cons.mp h with h | h
      · exact na h
      rcases List.mem_cons.mp h with h | h
      · exact nb h
      exact nc h
    · exact nm h
  unfold PortfolioOf portfolioAt
  rw [e]

/-- Another portfolio than the two keeps its account. -/
theorem stays {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {p : Pubkey}
    (is : PortfolioOf d.before d.pid d.dex p) (other : p ≠ d.a ∧ p ≠ d.b) :
    d.after.acctOrEmpty p = d.before.acctOrEmpty p := by
  obtain ⟨_, _, rs, a, b, -, -, -, written⟩ := done.calculation
  exact stranger_kept done written is other

theorem lamports_after {d : Deal} {matcher : List Pubkey} (done : Done d matcher)
    (sane : Sane d.before d.pid d.dex) : ∀ k, MarketOf d.after d.pid d.dex k ∨ PortfolioOf d.after d.pid d.dex k →
    (d.after.acctOrEmpty k).lamports ≠ 0 := by
  intro k h
  have before : MarketOf d.before d.pid d.dex k ∨ PortfolioOf d.before d.pid d.dex k :=
    h.imp ((markets_after done).iff k).mp (portfolios_after done k).mp
  have old := sane.2.2.2 k before
  obtain ⟨_, _, rs, a, b, -, -, calc_, written⟩ := done.calculation
  have same : (d.after.acctOrEmpty k).lamports = (d.before.acctOrEmpty k).lamports := by
    by_cases na : k = d.a
    · exact na ▸ written.first.account.2.1
    by_cases nb : k = d.b
    · exact nb ▸ written.second.account.2.1
    by_cases nm : k ∈ d.fills.map (·.market)
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp nm
      have len : rs.length = d.fills.length := by
        simp only [whole, Scalar.eval_ok_bind] at calc_
        obtain ⟨-, -, cA, -, cB, -, run⟩ := calc_
        have offers := (batch_iff.mp run).1
        simpa using congrArg List.length offers
      obtain ⟨n, hn, at_⟩ := List.mem_iff_getElem.mp hf
      have pair : (f, rs[n]'(by omega)) ∈ d.fills.zip rs := by
        refine List.mem_iff_getElem.mpr ⟨n, by rw [List.length_zip]; omega, ?_⟩
        rw [List.getElem_zip, at_]
      exact (written.markets _ pair).1.2.1
    by_cases nc : k ∈ matcher
    · rcases before with m | p
      · exact absurd m.1 (written.stranger k nc).1
      · exact absurd p.1 (written.stranger k nc).1
    rw [written.only k fun h => ?_]
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_cons.mp h with h | h
      · exact na h
      rcases List.mem_cons.mp h with h | h
      · exact nb h
      exact nc h
    · exact nm h
  rw [same]
  exact old

/-! ### The portfolios -/

theorem portfolio_after {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    (p : Pubkey) (is : PortfolioOf d.after d.pid d.dex p) :
    SumsExact (d.after.acctOrEmpty p).data ∧
    (∀ j < 8, (positionIn (d.after.acctOrEmpty p).data j).active = 0 →
      positionIn (d.after.acctOrEmpty p).data j = noPosition) ∧
    ((positions d.after p).map (·.marketId)).Nodup ∧ ∀ l ∈ positions d.after p,
      MarketOf d.after d.pid d.dex l.market ∧ l.marketId = (marketAt d.after l.market).marketId ∧
      (l.side ≠ SIDE_FLAT ∨ 0 < l.posPnl) ∧
      (l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) ∧ (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.side ≠ SIDE_FLAT → (marketAt d.after l.market).status ≠ STATUS_RESOLVED) := by
  have markets := markets_after done
  have was := (portfolios_after done p).mp is
  have old := sane.2.1 p was
  -- a position that stayed says the same of its market
  have keeps (l : Rec.Leg) (mem : l ∈ positions d.before p) :
      MarketOf d.after d.pid d.dex l.market ∧ l.marketId = (marketAt d.after l.market).marketId ∧
      (l.side ≠ SIDE_FLAT ∨ 0 < l.posPnl) ∧
      (l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) ∧ (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.side ≠ SIDE_FLAT → (marketAt d.after l.market).status ≠ STATUS_RESOLVED) := by
    obtain ⟨m, id, held, flat, zero, open_⟩ := old.2.2.2 l mem
    have k := markets.kept _ m
    refine ⟨(markets.iff _).mpr m, id.trans k.1.symm, held, flat, zero, fun h => ?_⟩
    rw [k.2]
    exact open_ h
  by_cases two : p = d.a ∨ p = d.b
  rotate_left
  · have e := stays done was ⟨fun h => two (.inl h), fun h => two (.inr h)⟩
    have legs : positions d.after p = positions d.before p := by unfold positions; rw [e]
    rw [legs, e]
    exact ⟨old.1, old.2.1, old.2.2.1, keeps⟩
  obtain ⟨_, _, rs, a, b, -, -, -, written⟩ := done.calculation
  have trader : ∃ w ys, Trader d p w ys ∧ p ∈ [d.a, d.b] := by
    rcases two with e | e <;> subst e
    · exact ⟨_, _, written.first, List.mem_cons_self⟩
    · exact ⟨_, _, written.second, List.mem_cons_of_mem _ List.mem_cons_self⟩
  obtain ⟨w, ys, t, pmem⟩ := trader
  -- what `p` holds in a traded market
  have traded (f : Fill) (hf : f ∈ d.fills) : ∃ y : Position,
      (y.long = 0 ∨ y.short = 0) ∧ Stored d.after p f.market (f.m d.before).marketId y := by
    obtain ⟨book, a', b', ta, tb, lockB, lockS, fd⟩ := markets.traded f hf
    have so := sound done sane hf
    have after := Proofs.TradeEffects.one_side_after fd.run so
    have who : p = f.buyer ∨ p = f.seller := by
      rcases (done.markets f hf).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> rcases two with e | e
      · exact .inl e
      · exact .inr e
      · exact .inr e
      · exact .inl e
    rcases who with e | e <;> subst e
    · exact ⟨{ a' with lock := lockB }, after.1, fd.buyer⟩
    · exact ⟨{ b' with lock := lockS }, after.2, fd.seller⟩
  -- where a position of `p` comes from
  have from_ (l : Rec.Leg) (mem : l ∈ positions d.after p) :
      (l.market ∉ d.fills.map (·.market) ∧ l ∈ positions d.before p) ∨
      ∃ f ∈ d.fills, ∃ y : Position, (y.long = 0 ∨ y.short = 0) ∧ l.market = f.market ∧
        ¬(y.long = 0 ∧ y.short = 0 ∧ y.unpaid = 0) ∧ Holds l f.market (f.m d.before).marketId y := by
    have inLegs : l ∈ legsIn d.after p l.market := by
      unfold legsIn
      exact List.mem_filter.mpr ⟨mem, decide_eq_true rfl⟩
    by_cases h : l.market ∈ d.fills.map (·.market)
    rotate_left
    · rw [t.others _ h] at inLegs
      exact .inl ⟨h, (List.mem_filter.mp inLegs).1⟩
    obtain ⟨f, hf, e⟩ := List.mem_map.mp h
    obtain ⟨y, oneSide, stored⟩ := traded f hf
    rw [← e] at inLegs
    unfold Stored at stored
    split at stored
    · rw [stored] at inLegs
      exact absurd inLegs List.not_mem_nil
    rename_i some_
    obtain ⟨l', el, holds⟩ := stored
    rw [el, List.mem_singleton] at inLegs
    subst inLegs
    exact .inr ⟨f, hf, y, oneSide, e.symm, some_, holds⟩
  have each : ∀ l ∈ positions d.after p,
      MarketOf d.after d.pid d.dex l.market ∧ l.marketId = (marketAt d.after l.market).marketId ∧
      (l.side ≠ SIDE_FLAT ∨ 0 < l.posPnl) ∧
      (l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) ∧ (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.side ≠ SIDE_FLAT → (marketAt d.after l.market).status ≠ STATUS_RESOLVED) := by
    intro l mem
    rcases from_ l mem with ⟨-, before⟩ | ⟨f, hf, y, oneSide, at_, some_, holds⟩
    · exact keeps l before
    have is := (done.markets f hf).1
    have k := markets.kept _ is
    have d' : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
      decide
    rw [at_]
    refine ⟨(markets.iff _).mpr is, holds.place.2.2.trans k.1.symm, ?_, ?_, ?_, fun _ => ?_⟩
    · rw [holds.side, holds.numbers.2.2.1]
      by_cases long : y.long = 0
      rotate_left
      · exact .inl (by rw [ite_eq_left long]; exact d'.1.symm)
      by_cases short : y.short = 0
      rotate_left
      · exact .inl (by rw [ite_eq_right (fun h => h long), ite_eq_left short]; exact d'.2.1.symm)
      refine .inr (UInt64.pos_iff_ne_zero.mpr fun z => some_ ⟨long, short, z⟩)
    · rw [holds.side]
      split
      · exact .inr (.inl rfl)
      split
      · exact .inr (.inr rfl)
      exact .inl rfl
    · rw [holds.side, holds.numbers.1]
      by_cases long : y.long = 0
      · by_cases short : y.short = 0
        · rw [long, short]
          exact ⟨fun _ => rfl, fun _ => rfl⟩
        rw [ite_eq_right (fun h => h long), ite_eq_left short, long, UInt64.zero_add]
        exact ⟨fun h => absurd h.symm d'.2.1, fun h => absurd h short⟩
      have short := oneSide.resolve_left long
      rw [ite_eq_left long, short, UInt64.add_zero]
      exact ⟨fun h => absurd h.symm d'.1, fun h => absurd h long⟩
    · rw [k.2]
      have active : STATUS_ACTIVE ≠ STATUS_RESOLVED ∧ STATUS_WINDDOWN ≠ STATUS_RESOLVED := by decide
      rcases (done.header f hf).market.2 with h | h
      · change (f.m d.before).status ≠ _
        rw [h]
        exact active.1
      · change (f.m d.before).status ≠ _
        rw [h]
        exact active.2
  refine ⟨t.sound.2, t.sound.1, ?_, each⟩
  -- no two positions have the same market number
  have single (k : Pubkey) : (legsIn d.after p k).length ≤ 1 := by
    by_cases h : k ∈ d.fills.map (·.market)
    rotate_left
    · rw [t.others _ h]
      rcases one_record (k := k) sane was with e | ⟨l, e, -⟩ <;> rw [e] <;> simp
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
    obtain ⟨y, -, stored⟩ := traded f hf
    unfold Stored at stored
    split at stored
    · rw [stored]
      exact Nat.zero_le _
    · obtain ⟨l, el, -⟩ := stored
      rw [el]
      exact Nat.le_refl _
  have same : ∀ x ∈ positions d.after p, ∀ y ∈ positions d.after p, x.marketId = y.marketId → x.market = y.market := by
    intro x hx y hy e
    rcases from_ x hx with ⟨ox, bx⟩ | ⟨f, hf, _, -, atx, -, hx'⟩ <;>
      rcases from_ y hy with ⟨oy, by_⟩ | ⟨g, hg, _, -, aty, -, hy'⟩
    · have := inj_of_nodup_map _ _ old.2.2.1 x bx y by_ e
      rw [this]
    · have ne : x.market ≠ g.market := fun h => ox (h ▸ List.mem_map_of_mem hg)
      exact absurd (e.trans hy'.place.2.2) (done.numbers p pmem g hg x bx ne)
    · have ne : y.market ≠ f.market := fun h => oy (h ▸ List.mem_map_of_mem hf)
      exact absurd (e.symm.trans hx'.place.2.2) (done.numbers p pmem f hf y by_ ne)
    · have ids : (f.m d.before).marketId = (g.m d.before).marketId :=
        hx'.place.2.2.symm.trans (e.trans hy'.place.2.2)
      have := inj_of_nodup_map _ _ done.distinct f hf g hg ids
      rw [atx, aty, this]
  -- with at most one position in a market, different positions have different numbers
  revert single same
  unfold legsIn
  generalize positions d.after p = ls
  intro single same
  induction ls with
  | nil => exact List.nodup_nil
  | cons x ls ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, ih (fun k => Nat.le_trans ?_ (single k)) fun u hu v hv =>
      same u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)⟩
    · obtain ⟨y, hy, e⟩ := List.mem_map.mp h
      have at_ := same y (List.mem_cons_of_mem _ hy) x List.mem_cons_self e
      have := single x.market
      rw [List.filter_cons, ite_eq_left (decide_eq_true rfl), List.length_cons] at this
      have : y ∈ ls.filter (·.market = x.market) := List.mem_filter.mpr ⟨hy, decide_eq_true at_⟩
      have := List.length_pos_of_mem this
      omega
    · exact (List.sublist_cons_self _ _).filter _ |>.length_le

/-! ### The markets -/

/-- The units of both sides of a traded market. -/
theorem sides {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {f : Fill} (mem : f ∈ d.fills) {book : Book} {a' b' : Position} {ta tb : Tally} {lockB lockS : UInt64}
    (fd : Filled d f book a' b' ta tb lockB lockS) :
    book.long.contracts ≤ book.long.units ∧ book.short.contracts ≤ book.short.units ∧ book.long.units ≤ MAX_RAW ∧
    book.short.units ≤ MAX_RAW ∧ ((f.m d.before).status = STATUS_ACTIVE →
      ShareKept book.long.contracts.toNat book.long.units.toNat ∧
      ShareKept book.short.contracts.toNat book.short.units.toNat) := by
  have so := sound done sane mem
  have old := sane.2.2.1 f.market (done.markets f mem).1
  obtain ⟨⟨r1, a1, t1, u1, mL⟩, r2, a2, t2, u2, mS⟩ := Proofs.TradeEffects.sides_moved fd.run so
  refine ⟨mL.less, mS.less, mL.small, mS.small, fun active => ?_⟩
  obtain ⟨-, -, -, subL, subS, -, -, -, -, -, -, -, -, -, -, -, -, -, -, share_, -⟩ := old
  have both := share_ active
  have sh := Proofs.TradeEffects.fill_shared fd.run so
    ⟨UInt64.le_iff_toNat_le.mp subL, both.1⟩ ⟨UInt64.le_iff_toNat_le.mp subS, both.2⟩
  exact ⟨sh.1.2, sh.2.2⟩

/-- The program's split of the quantity, in the words: what both open. -/
theorem split_words {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {f : Fill} (mem : f ∈ d.fills) {book : Book} {a' b' : Position} {ta tb : Tally} {lockB lockS : UInt64}
    (fd : Filled d f book a' b' ta tb lockB lockS) (short long : UInt64)
    (hs : short.toNat = Proofs.TradeEffects.heldOf (bookOf (f.m d.before)).short (read d.before f.buyer f.market).short)
    (hl : long.toNat = Proofs.TradeEffects.heldOf (bookOf (f.m d.before)).long (read d.before f.seller f.market).long) :
    (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).opens.toNat = f.bothOpen d.before := by
  have so := sound done sane mem
  have header := done.header f mem
  have isB : PortfolioOf d.before d.pid d.dex f.buyer ∧ PortfolioOf d.before d.pid d.dex f.seller := by
    rcases (done.markets f mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact done.records
    · exact done.records.symm
  have market : marketAt d.before f.market = f.m d.before := rfl
  have qty : (UInt64.ofNat f.qty).toNat = f.qty := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt header.sizes.1
  have buyerShort : (-position d.before f.buyer f.market).toNat = short.toNat := by
    rw [position_before sane isB.1, market, hs]
    unfold Proofs.TradeEffects.position
    rcases so.oneSide.1 with z | z <;> rw [z, heldOf_nothing] <;> omega
  have sellerLong : (position d.before f.seller f.market).toNat = long.toNat := by
    rw [position_before sane isB.2, market, hl]
    unfold Proofs.TradeEffects.position
    rcases so.oneSide.2 with z | z <;> rw [z, heldOf_nothing] <;> omega
  have sp := Proofs.TradeMoney.split_ok (UInt64.ofNat f.qty) short long
  have closes : (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).closes.toNat = f.bothClose d.before := by
    unfold Fill.bothClose
    rw [sp.1, qty, buyerShort, sellerLong]
  have over : (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).over.toNat = f.handedOver d.before := by
    unfold Fill.handedOver
    rw [sp.2.1, closes, qty, buyerShort, sellerLong]
  unfold Fill.bothOpen
  have := sp.2.2
  rw [← closes, ← over]
  omega

theorem of_ceilDiv_le {a d n : Nat} (pos : 0 < d) (h : Proofs.Settle.ceilDiv a d ≤ n) : a ≤ n * d := by
  unfold Proofs.Settle.ceilDiv at h
  have := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le h)
  rw [Nat.succ_mul] at this
  omega

/-- The sizes of a traded market stay within the program's limits. -/
theorem sizes {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {f : Fill} (mem : f ∈ d.fills) {book : Book} {a' b' : Position} {ta tb : Tally} {lockB lockS : UInt64}
    (fd : Filled d f book a' b' ta tb lockB lockS) :
    book.long.contracts ≤ MAX_OI ∧ book.short.contracts ≤ MAX_OI ∧
    max book.long.contracts.toNat book.short.contracts.toNat * (f.m d.before).markPrice.toNat ≤
      MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat := by
  have old := sane.2.2.1 f.market (done.markets f mem).1
  obtain ⟨-, maxL, maxS, -, -, -, -, value, -⟩ := old
  change (f.m d.before).oiLong ≤ MAX_OI at maxL
  change (f.m d.before).oiShort ≤ MAX_OI at maxS
  change max (f.m d.before).oiLong.toNat (f.m d.before).oiShort.toNat * (f.m d.before).markPrice.toNat ≤ _ at value
  obtain ⟨short, long, hs, hl, limits⟩ := Proofs.TradeEffects.fill_fits fd.run
  dsimp only at limits
  obtain ⟨-, -, -, -, limits⟩ := limits
  by_cases opens : (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).opens = 0
  rotate_left
  · obtain ⟨-, -, l3, l4, l5⟩ := limits.resolve_left opens
    refine ⟨l3, l4, ?_⟩
    exact of_ceilDiv_le (by decide) l5
  -- nothing opens: neither side grows
  have contracts := contracts_moved done sane mem
  obtain ⟨-, interest, -⟩ := contracts
  dsimp only at interest
  have now : f.m d.after = marketWith (f.m d.before) book := fd.market
  have oiL : (f.m d.after).oiLong = book.long.contracts := by rw [now]; rfl
  have oiS : (f.m d.after).oiShort = book.short.contracts := by rw [now]; rfl
  have none_ : f.bothOpen d.before = 0 := by
    have words := split_words done sane mem fd short long hs hl
    rw [← words, opens]
    rfl
  have l := interest.1
  have r := interest.2
  rw [oiL] at l
  rw [oiS] at r
  rw [none_] at l r
  change book.long.contracts.toNat + _ = (f.m d.before).oiLong.toNat + _ at l
  change book.short.contracts.toNat + _ = (f.m d.before).oiShort.toNat + _ at r
  have a := UInt64.le_iff_toNat_le.mp maxL
  have b := UInt64.le_iff_toNat_le.mp maxS
  refine ⟨UInt64.le_iff_toNat_le.mpr (by omega), UInt64.le_iff_toNat_le.mpr (by omega), ?_⟩
  refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) value
  omega


theorem limits_after {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {f : Fill} (mem : f ∈ d.fills) : Limits (f.m d.after) := by
  obtain ⟨book, a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have so := sound done sane mem
  have isM := (done.markets f mem).1
  have header := done.header f mem
  have old := sane.2.2.1 f.market isM
  have now : f.m d.after = marketWith (f.m d.before) book := fd.market
  obtain ⟨equal, maxL, maxS, subL, subS, rawL, rawS, value, b1, b2, b3, b4, b5, b6, b7, premLow, premHigh, -, -, share_,
    keys, lending⟩ := old
  change (f.m d.before).status = STATUS_ACTIVE → _ at equal
  have market : marketAt d.before f.market = f.m d.before := rfl
  rw [market] at maxL maxS subL subS rawL rawS value b1 b2 b3 b4 b5 b6 b7 premLow premHigh share_ keys lending
  have premium := premiumMoves done sane f mem
  have contracts := contracts_moved done sane mem
  obtain ⟨-, interest, -⟩ := contracts
  dsimp only at premium interest
  obtain ⟨-, -, -, -, -, cap, one⟩ := market_changes done sane f mem
  have marketNow := sides done sane mem fd
  obtain ⟨lessL, lessS, smallL, smallS, shareKept⟩ := marketNow
  have oiL : (f.m d.after).oiLong = book.long.contracts := by rw [now]; rfl
  have oiS : (f.m d.after).oiShort = book.short.contracts := by rw [now]; rfl
  have unitsL : (f.m d.after).rawBasisLong = book.long.units := by rw [now]; rfl
  have unitsS : (f.m d.after).rawBasisShort = book.short.units := by rw [now]; rfl
  have status : (f.m d.after).status = (f.m d.before).status := by rw [now]; rfl
  have price : (f.m d.after).markPrice = (f.m d.before).markPrice := by rw [now]; rfl
  have move : (f.m d.after).maxMoveBps = (f.m d.before).maxMoveBps := by rw [now]; rfl
  have mm : (f.m d.after).mmBps = (f.m d.before).mmBps := by rw [now]; rfl
  have im : (f.m d.after).imBps = (f.m d.before).imBps := by rw [now]; rfl
  have fee : (f.m d.after).tradeFeeBps = (f.m d.before).tradeFeeBps := by rw [now]; rfl
  have front : (f.m d.after).maxFrontBps = (f.m d.before).maxFrontBps := by rw [now]; rfl
  have least_ : (f.m d.after).minMm = (f.m d.before).minMm := by rw [now]; rfl
  have auth : (f.m d.after).insuranceAuth = (f.m d.before).insuranceAuth := by rw [now]; rfl
  have reward : (f.m d.after).rewardRecipient = (f.m d.before).rewardRecipient := by rw [now]; rfl
  have num : (f.m d.after).resolvedNum = (f.m d.before).resolvedNum := by rw [now]; rfl
  have den : (f.m d.after).resolvedDen = (f.m d.before).resolvedDen := by rw [now]; rfl
  have notResolved : (f.m d.after).status ≠ STATUS_RESOLVED := by
    rw [status]
    have apart : STATUS_ACTIVE ≠ STATUS_RESOLVED ∧ STATUS_WINDDOWN ≠ STATUS_RESOLVED := by decide
    rcases header.market.2 with h | h <;> rw [h]
    · exact apart.1
    · exact apart.2
  have hasPrice : (f.m d.after).markPrice ≠ 0 := by
    rw [price]
    exact fun h => by
      have := header.market.1
      rw [h] at this
      exact absurd this (by decide)
  have size := sizes done sane mem fd
  refine ⟨fun a => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun h => absurd h hasPrice, fun h => absurd h notResolved, fun a => ?_, ?_, ?_⟩
  · rw [status] at a
    have before := congrArg UInt64.toNat (equal a)
    have l := interest.1
    have r := interest.2
    have both : (f.m d.before).oiLong.toNat = (f.m d.before).oiShort.toNat := congrArg UInt64.toNat (equal a)
    change (f.m d.after).oiLong.toNat + _ = (f.m d.before).oiLong.toNat + _ at l
    change (f.m d.after).oiShort.toNat + _ = (f.m d.before).oiShort.toNat + _ at r
    exact UInt64.toNat_inj.mp (by omega)
  · rw [oiL]; exact size.1
  · rw [oiS]; exact size.2.1
  · rw [oiL, unitsL]; exact lessL
  · rw [oiS, unitsS]; exact lessS
  · rw [unitsL]; exact smallL
  · rw [unitsS]; exact smallS
  · rw [oiL, oiS, price]; exact size.2.2
  · rw [mm, im]; exact b1
  · rw [im]; exact b2
  · rw [fee]; exact b3
  · rw [front]; exact b4
  · rw [least_]; exact b5
  · rw [move]; exact b6
  · rw [price]; exact b7
  · have far := premium.2.1
    have far' := premium.2.2.1
    have m15 := UInt64.le_iff_toNat_le.mp b6
    have e : (1500 : UInt64).toNat = 1500 := rfl
    have z : PREM_ZERO.toNat = 4611686018427387904 := by decide
    have pos : (0 : Int) ≤ (f.far d.before : Int) * 1000000 / (f.mark d.before : Int) :=
      Int.ediv_nonneg (by omega) (by omega)
    by_cases h : f.price = 0
    · rw [ite_eq_left h] at far far'
      omega
    rw [ite_eq_right h] at far far'
    by_cases h2 : f.mark d.before ≤ f.price
    · rw [ite_eq_left h2] at far far'
      omega
    rw [ite_eq_right h2] at far far'
    omega
  · have far := premium.2.1
    have far' := premium.2.2.1
    have m15 := UInt64.le_iff_toNat_le.mp b6
    have e : (1500 : UInt64).toNat = 1500 := rfl
    have z : PREM_ZERO.toNat = 4611686018427387904 := by decide
    have pos : (0 : Int) ≤ (f.far d.before : Int) * 1000000 / (f.mark d.before : Int) :=
      Int.ediv_nonneg (by omega) (by omega)
    by_cases h : f.price = 0
    · rw [ite_eq_left h] at far far'
      omega
    rw [ite_eq_right h] at far far'
    by_cases h2 : f.mark d.before ≤ f.price
    · rw [ite_eq_left h2] at far far'
      omega
    rw [ite_eq_right h2] at far far'
    omega
  · rw [status] at a
    have k := shareKept a
    rw [oiL, oiS, unitsL, unitsS]
    exact k
  · rw [auth, reward]; exact keys
  · obtain ⟨either, limit, ratio⟩ := lending
    refine ⟨one either, fun none_ => ?_, by rw [num, den]; exact ratio⟩
    rw [front] at none_
    have was := limit none_
    have z : (f.m d.after).insFronted.toNat = 0 := by
      have w : (f.m d.before).insFronted.toNat = 0 := by rw [was]; rfl
      have n : (f.m d.before).maxFrontBps.toNat = 0 := by rw [none_]; rfl
      rw [w, n, Nat.mul_zero, Nat.zero_div] at cap
      omega
    exact UInt64.toNat_inj.mp z

/-! ### The sums over all portfolios -/

theorem sum_two (v : Pubkey → Nat) (a b : Pubkey) (ab : a ≠ b) : ∀ ps : List Pubkey, ps.Nodup →
    (ps.map v).sum = (if a ∈ ps then v a else 0) + (if b ∈ ps then v b else 0) +
      ((ps.filter fun p => decide (p ≠ a ∧ p ≠ b)).map v).sum := by
  intro ps
  induction ps with
  | nil => exact fun _ => rfl
  | cons p ps ih =>
    intro nodup
    rw [List.nodup_cons] at nodup
    have rest := ih nodup.2
    rw [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases pa : p = a
    · subst pa
      have nb : ¬ b = p := Ne.symm ab
      simp only [List.mem_cons, true_or, ite_true, nb, false_or, ne_eq, not_true_eq_false, false_and, decide_false,
        Bool.false_eq_true, ite_false]
      rw [rest, ite_eq_right nodup.1]
      simp only [ne_eq]
      omega
    by_cases pb : p = b
    · subst pb
      have na : ¬ a = p := ab
      simp only [List.mem_cons, true_or, ite_true, na, false_or, ne_eq, not_true_eq_false, and_false, decide_false,
        Bool.false_eq_true, ite_false]
      rw [rest, ite_eq_right nodup.1]
      simp only [ne_eq]
      omega
    have na : ¬ a = p := fun h => pa h.symm
    have nb : ¬ b = p := fun h => pb h.symm
    simp only [List.mem_cons, na, nb, false_or, ne_eq, pa, pb, not_false_eq_true, and_self, decide_true, ite_true,
      List.map_cons, List.sum_cons]
    rw [rest]
    simp only [ne_eq]
    omega

/-- What one portfolio adds to a sum of `g` in market `k`. -/
def held (c : Chain) (k : Pubkey) (g : Rec.Leg → Nat) (p : Pubkey) : Nat := ((legsIn c p k).map g).sum

theorem heldIn_eq (c : Chain) (ps : List Pubkey) (k : Pubkey) (g : Rec.Leg → Nat) :
    heldIn c ps k g = (ps.map (held c k g)).sum := rfl

/-- A sum in a traded market still covers its parts, if the market's number moved as the two traders' did. -/
theorem covers {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {f : Fill} (mem : f ∈ d.fills) (g : Rec.Leg → Nat) (field : Rec.Market → Nat)
    (old : ∀ qs : List Pubkey, qs.Nodup → (∀ p ∈ qs, PortfolioOf d.before d.pid d.dex p) →
      heldIn d.before qs f.market g ≤ field (f.m d.before))
    (moved : field (f.m d.after) + held d.before f.market g d.a + held d.before f.market g d.b =
      field (f.m d.before) + held d.after f.market g d.a + held d.after f.market g d.b)
    (ps : List Pubkey) (nodup : ps.Nodup) (all : ∀ p ∈ ps, PortfolioOf d.before d.pid d.dex p) :
    heldIn d.after ps f.market g ≤ field (f.m d.after) := by
  let rest := ps.filter fun p => decide (p ≠ d.a ∧ p ≠ d.b)
  have inRest (p : Pubkey) (h : p ∈ rest) : p ∈ ps ∧ p ≠ d.a ∧ p ≠ d.b := by
    have := List.mem_filter.mp h
    exact ⟨this.1, of_decide_eq_true this.2⟩
  have same : rest.map (held d.after f.market g) = rest.map (held d.before f.market g) := by
    refine List.map_congr_left fun p hp => ?_
    have h := inRest p hp
    have e := stays done (all p h.1) h.2
    unfold held legsIn positions
    rw [e]
  have before := old (d.a :: d.b :: rest) (by
    rw [List.nodup_cons, List.nodup_cons, List.mem_cons]
    refine ⟨fun h => ?_, fun h => (inRest _ h).2.2 rfl, nodup.filter _⟩
    rcases h with h | h
    · exact done.two h
    · exact (inRest _ h).2.1 rfl) (by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact done.records.1
    rcases List.mem_cons.mp hp with rfl | hp
    · exact done.records.2
    exact all p (inRest p hp).1)
  rw [heldIn_eq, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons] at before
  rw [heldIn_eq, sum_two _ _ _ done.two ps nodup]
  change _ + _ + (rest.map (held d.after f.market g)).sum ≤ _
  rw [same]
  split <;> split <;> omega

/-- Unpaid gains: what the market owes moved as the two traders' did. -/
theorem owed_changes {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {f : Fill} (mem : f ∈ d.fills) :
    (f.m d.after).totalPosPnl.toNat + held d.before f.market (·.posPnl.toNat) d.a +
      held d.before f.market (·.posPnl.toNat) d.b =
    (f.m d.before).totalPosPnl.toNat + held d.after f.market (·.posPnl.toNat) d.a +
      held d.after f.market (·.posPnl.toNat) d.b := by
  obtain ⟨book, a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have owed := Proofs.TradeEffects.fill_owed fd.run
  have isB : PortfolioOf d.before d.pid d.dex f.buyer ∧ PortfolioOf d.before d.pid d.dex f.seller := by
    rcases (done.markets f mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact done.records
    · exact done.records.symm
  have before (p : Pubkey) (is : PortfolioOf d.before d.pid d.dex p) :
      held d.before f.market (·.posPnl.toNat) p = (read d.before p f.market).unpaid.toNat := by
    exact sum_read sane is (·.posPnl) (·.unpaid) (fun _ => rfl) rfl f.market
  have after (p : Pubkey) (y : Position) (id : UInt64) (stored : Stored d.after p f.market id y) :
      held d.after f.market (·.posPnl.toNat) p = y.unpaid.toNat := by
    unfold held
    unfold Stored at stored
    split at stored
    · rename_i gone
      rw [stored, gone.2.2]
      rfl
    obtain ⟨l, e, holds⟩ := stored
    rw [e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, holds.numbers.2.2.1]
  have b := after _ _ _ fd.buyer
  have s := after _ _ _ fd.seller
  dsimp only at b s
  have x := before _ isB.1
  have y := before _ isB.2
  have now : f.m d.after = marketWith (f.m d.before) book := fd.market
  have field : (f.m d.after).totalPosPnl = book.pool.owed := by rw [now]; rfl
  have o : (bookOf (f.m d.before)).pool.owed = (f.m d.before).totalPosPnl := rfl
  rw [o] at owed
  rw [field]
  rcases (done.markets f mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at b x
    rw [h2] at s y
    rw [h1, h2] at owed
    omega
  · rw [h1] at b x
    rw [h2] at s y
    rw [h1, h2] at owed
    omega

/-- A position counts once in the market's number of open positions unless it is flat. -/
theorem open_count (c : Chain) (p k : Pubkey) :
    held c k (fun l => if l.side = SIDE_FLAT then 0 else 1) p = openIn c p k := by
  unfold held openIn
  induction legsIn c p k with
  | nil => rfl
  | cons l ls ih =>
    rw [List.map_cons, List.sum_cons, List.filter_cons, ih]
    by_cases h : l.side = SIDE_FLAT
    · rw [ite_eq_left h, ite_eq_right (by simp [h]), Nat.zero_add]
    · rw [ite_eq_right h, ite_eq_left (by simp [h]), List.length_cons, Nat.add_comm]

theorem sums_after {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    (ps : List Pubkey) (nodup : ps.Nodup) (all : ∀ p ∈ ps, PortfolioOf d.after d.pid d.dex p) (k : Pubkey)
    (isM : MarketOf d.after d.pid d.dex k) : let m := marketAt d.after k
      heldIn d.after ps k (units SIDE_LONG) ≤ m.rawBasisLong.toNat ∧
      heldIn d.after ps k (units SIDE_SHORT) ≤ m.rawBasisShort.toNat ∧
      heldIn d.after ps k (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
      heldIn d.after ps k (fun l => if l.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat := by
  intro m
  have markets := markets_after done
  have was := (markets.iff k).mp isM
  have before : ∀ p ∈ ps, PortfolioOf d.before d.pid d.dex p := fun p hp => (portfolios_after done p).mp (all p hp)
  by_cases h : k ∈ d.fills.map (·.market)
  rotate_left
  · have market : marketAt d.after k = marketAt d.before k := by
      unfold marketAt
      rw [markets.other k was h]
    have legs : ∀ p ∈ ps, legsIn d.after p k = legsIn d.before p k := by
      intro p hp
      by_cases two : p = d.a ∨ p = d.b
      · obtain ⟨_, _, rs, a, b, -, -, -, written⟩ := done.calculation
        rcases two with e | e <;> subst e
        · exact written.first.others k h
        · exact written.second.others k h
      · have e := stays done (before p hp) ⟨fun x => two (.inl x), fun x => two (.inr x)⟩
        unfold legsIn positions
        rw [e]
    have sum (g : Rec.Leg → Nat) : heldIn d.after ps k g = heldIn d.before ps k g := by
      rw [heldIn_eq, heldIn_eq]
      refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      unfold held
      rw [legs p hp]
    have old := sane.1 ps nodup before k was
    dsimp only [m]
    rw [market, sum, sum, sum, sum]
    exact old
  obtain ⟨f, hf, e⟩ := List.mem_map.mp h
  subst e
  have changes := market_changes done sane f hf
  dsimp only at changes
  obtain ⟨legs, long, short, -⟩ := changes
  have old (qs : List Pubkey) (nd : qs.Nodup) (ok : ∀ p ∈ qs, PortfolioOf d.before d.pid d.dex p) :=
    sane.1 qs nd ok f.market was
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact covers done sane hf (units SIDE_LONG) (fun m => m.rawBasisLong.toNat)
      (fun qs nd ok => (old qs nd ok).1) long ps nodup before
  · exact covers done sane hf (units SIDE_SHORT) (fun m => m.rawBasisShort.toNat)
      (fun qs nd ok => (old qs nd ok).2.1) short ps nodup before
  · exact covers done sane hf (·.posPnl.toNat) (fun m => m.totalPosPnl.toNat)
      (fun qs nd ok => (old qs nd ok).2.2.1) (owed_changes done sane hf) ps nodup before
  · refine covers done sane hf _ (fun m => m.activeLegs.toNat) (fun qs nd ok => (old qs nd ok).2.2.2) ?_ ps nodup
      before
    rw [open_count, open_count, open_count, open_count]
    exact legs

/-- **A trade keeps `Sane`.** -/
theorem keeps_sane {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex) :
    Sane d.after d.pid d.dex := by
  have markets := markets_after done
  refine ⟨sums_after done sane, portfolio_after done sane, fun k isM => ?_, lamports_after done sane⟩
  have was := (markets.iff k).mp isM
  by_cases h : k ∈ d.fills.map (·.market)
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
    exact limits_after done sane hf
  · have market : marketAt d.after k = marketAt d.before k := by
      unfold marketAt
      rw [markets.other k was h]
    rw [market]
    exact sane.2.2.1 k was

/-- 11. **Nothing else changes** (but for what the two sentences about the call's accounts say). -/
theorem nothingElse {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex) :
    Sane d.after d.pid d.dex ∧
    (∀ p ∈ [d.a, d.b], OnlySums (portfolioAt d.before p) (portfolioAt d.after p) ∧
      ∀ l, l.market ∉ d.fills.map (·.market) → (l ∈ positions d.before p ↔ l ∈ positions d.after p)) ∧
    ∀ f ∈ d.fills, let m := f.m d.before; let m' := f.m d.after; let k := f.market
      m'.activeLegs.toNat + openIn d.before d.a k + openIn d.before d.b k =
        m.activeLegs.toNat + openIn d.after d.a k + openIn d.after d.b k ∧
      m'.rawBasisLong.toNat + onSide d.before SIDE_LONG k d.a + onSide d.before SIDE_LONG k d.b =
        m.rawBasisLong.toNat + onSide d.after SIDE_LONG k d.a + onSide d.after SIDE_LONG k d.b ∧
      m'.rawBasisShort.toNat + onSide d.before SIDE_SHORT k d.a + onSide d.before SIDE_SHORT k d.b =
        m.rawBasisShort.toNat + onSide d.after SIDE_SHORT k d.a + onSide d.after SIDE_SHORT k d.b ∧
      m' = { m with oiLong := m'.oiLong, oiShort := m'.oiShort, rawBasisLong := m'.rawBasisLong,
                    rawBasisShort := m'.rawBasisShort,
                    activeLegs := m'.activeLegs, rewardAccrued := m'.rewardAccrued, premiumEwma := m'.premiumEwma,
                    realizedPool := m'.realizedPool, totalPosPnl := m'.totalPosPnl, insurance := m'.insurance,
                    insFronted := m'.insFronted } ∧
      m'.insurance.toNat + m'.insFronted.toNat = m.insurance.toNat + m.insFronted.toNat ∧
      m'.insFronted.toNat ≤ max m.insFronted.toNat
        ((m.insurance.toNat + m.insFronted.toNat) * m.maxFrontBps.toNat / BPS_DEN.toNat) := by
  obtain ⟨_, _, rs, a, b, -, -, -, written⟩ := done.calculation
  refine ⟨keeps_sane done sane, fun p hp => ?_, fun f hf => ?_⟩
  · have trader : ∃ w ys, Trader d p w ys := by
      rcases List.mem_cons.mp hp with e | hp
      · exact e ▸ ⟨_, _, written.first⟩
      · exact (List.mem_singleton.mp hp) ▸ ⟨_, _, written.second⟩
    obtain ⟨w, ys, t⟩ := trader
    exact ⟨onlySums t, untraded_positions t⟩
  · have changes := market_changes done sane f hf
    dsimp only at changes ⊢
    obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := changes
    exact ⟨c1, c2, c3, c4, c5, c6⟩

end Percolator.Core.Proofs.TradeDone
