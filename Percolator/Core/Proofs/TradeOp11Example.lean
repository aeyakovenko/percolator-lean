import Percolator.Core.Proofs.TradeOp11Chain

/-!
# Op 11: the sentences are about something

The one call of `TradeOp11Chain` succeeds, on a chain where what is always true holds, and shows each sentence of
`PromisesNV`.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.TradeOp11.Example
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

open LeanSVM.Verify.Query LeanSVM.Verify.OfferCall LeanSVM.Verify.VerifiedHandler
open Percolator.Core.Impl.Trade (call)
open Percolator.Core.Audit.TradeText
open LeanSVM.Verify.OfferCall.OfferCall Percolator.Core.Proofs.KernelPut

/-! ### What is always true holds -/

theorem ours {k : Pubkey} (h : (chain.acctOrEmpty k).owner = key 1) :
    k ∈ [key 10, key 20, key 21, key 11, key 12, key 13] := by
  cases e : chain.accts k with
  | none =>
    simp only [Chain.acctOrEmpty, e] at h
    exact absurd h (by decide)
  | some a =>
    have found : accounts.find? (fun a => a.key == k) = some a := e
    have same : a.key = k := eq_of_beq (List.find?_some (p := fun a : ChainAcct => a.key == k) found)
    exact same ▸ List.mem_map_of_mem (f := ChainAcct.key) (List.mem_of_find?_eq_some found)

theorem isMarket {k : Pubkey} (h : MarketOf chain (key 1) (key 10) k) : k ∈ [key 11, key 12, key 13] := by
  have all := ours h.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at all
  rcases all with rfl | rfl | rfl | rfl | rfl | rfl
  iterate 3 exact absurd h (by decide +kernel)
  all_goals decide

theorem isPortfolio {k : Pubkey} (h : PortfolioOf chain (key 1) (key 10) k) : k = key 20 ∨ k = key 21 := by
  have all := ours h.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at all
  rcases all with rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inl => exact .inl rfl
  case inr.inr.inl => exact .inr rfl
  all_goals exact absurd h (by decide +kernel)

theorem both {c : Chain} {k : Pubkey} (f : Rec.Leg → Nat)
    {bound : Nat} (all : heldIn c [key 20, key 21] k f ≤ bound) (ps : List Pubkey) (once : ps.Nodup)
    (are : ∀ p ∈ ps, p = key 20 ∨ p = key 21) : heldIn c ps k f ≤ bound := by
  refine Nat.le_trans ?_ all
  match ps, once, are with
  | [], _, _ => exact Nat.zero_le _
  | [p], _, are =>
    rcases are p List.mem_cons_self with rfl | rfl
    all_goals simp only [heldIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  | [p, q], once, are =>
    have differ : p ≠ q := fun e => (List.nodup_cons.mp once).1 (e ▸ List.mem_cons_self)
    rcases are p List.mem_cons_self with rfl | rfl <;>
      rcases are q (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
    all_goals first
      | exact absurd rfl differ
      | (simp only [heldIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  | p :: q :: r :: _, once, are =>
    have one := (List.nodup_cons.mp once)
    have two := (List.nodup_cons.mp one.2)
    have pq : p ≠ q := fun e => one.1 (e ▸ List.mem_cons_self)
    have pr : p ≠ r := fun e => one.1 (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have qr : q ≠ r := fun e => two.1 (e ▸ List.mem_cons_self)
    have hp := are p List.mem_cons_self
    have hq := are q (List.mem_cons_of_mem _ List.mem_cons_self)
    have hr := are r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    grind

theorem sums : ∀ k ∈ [key 11, key 12, key 13], let m := marketAt chain k
    heldIn chain [key 20, key 21] k (Positions.units SIDE_LONG) ≤ m.rawBasisLong.toNat ∧
    heldIn chain [key 20, key 21] k (Positions.units SIDE_SHORT) ≤ m.rawBasisShort.toNat ∧
    heldIn chain [key 20, key 21] k (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
    heldIn chain [key 20, key 21] k (fun l => if l.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat := by
  decide +kernel

theorem totals : ∀ p ∈ [key 20, key 21], SumsExact (chain.acctOrEmpty p).data := by
  unfold SumsExact
  decide +kernel

theorem free : ∀ p ∈ [key 20, key 21], ∀ j < 8, (positionIn (chain.acctOrEmpty p).data j).active = 0 →
    positionIn (chain.acctOrEmpty p).data j = noPosition := by decide +kernel

theorem once : ∀ p ∈ [key 20, key 21], ((positions chain p).map (·.marketId)).Nodup := by decide +kernel

theorem real : ∀ p ∈ [key 20, key 21], ∀ l ∈ positions chain p,
    MarketOf chain (key 1) (key 10) l.market ∧ l.marketId = (marketAt chain l.market).marketId ∧
    (l.side ≠ SIDE_FLAT ∨ 0 < l.posPnl) ∧ (l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) ∧
    (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
    (l.side ≠ SIDE_FLAT → (marketAt chain l.market).status ≠ STATUS_RESOLVED) ∧
    l.cachedMm.toNat ≤ 2 ^ 57 ∧ l.cachedIm.toNat ≤ 2 ^ 57 := by decide +kernel

theorem limits : ∀ k ∈ [key 11, key 12, key 13], Limits (marketAt chain k) := by
  unfold Limits
  decide +kernel

/-- What is always true holds on any chain that has these two portfolios and three markets. -/
theorem sane_of {c : Chain}
    (isMarket : ∀ k, MarketOf c (key 1) (key 10) k → k ∈ [key 11, key 12, key 13])
    (isPortfolio : ∀ k, PortfolioOf c (key 1) (key 10) k → k = key 20 ∨ k = key 21)
    (sums : ∀ k ∈ [key 11, key 12, key 13], let m := marketAt c k
      heldIn c [key 20, key 21] k (Positions.units SIDE_LONG) ≤ m.rawBasisLong.toNat ∧
      heldIn c [key 20, key 21] k (Positions.units SIDE_SHORT) ≤ m.rawBasisShort.toNat ∧
      heldIn c [key 20, key 21] k (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
      heldIn c [key 20, key 21] k (fun l => if l.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat)
    (totals : ∀ p ∈ [key 20, key 21], SumsExact (c.acctOrEmpty p).data)
    (free : ∀ p ∈ [key 20, key 21], ∀ j < 8, (positionIn (c.acctOrEmpty p).data j).active = 0 →
      positionIn (c.acctOrEmpty p).data j = noPosition)
    (once : ∀ p ∈ [key 20, key 21], ((positions c p).map (·.marketId)).Nodup)
    (real : ∀ p ∈ [key 20, key 21], ∀ l ∈ positions c p,
      MarketOf c (key 1) (key 10) l.market ∧ l.marketId = (marketAt c l.market).marketId ∧
      (l.side ≠ SIDE_FLAT ∨ 0 < l.posPnl) ∧ (l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) ∧
      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.side ≠ SIDE_FLAT → (marketAt c l.market).status ≠ STATUS_RESOLVED) ∧
      l.cachedMm.toNat ≤ 2 ^ 57 ∧ l.cachedIm.toNat ≤ 2 ^ 57)
    (limits : ∀ k ∈ [key 11, key 12, key 13], Limits (marketAt c k))
    (held : ∀ k ∈ [key 11, key 12, key 13, key 20, key 21], (c.acctOrEmpty k).lamports ≠ 0) :
    Sane c (key 1) (key 10) := by
  refine ⟨fun ps once' all k hk => ?_, fun p hp => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have are := fun p h => isPortfolio p (all p h)
    obtain ⟨a, b, d, e⟩ := sums k (isMarket k hk)
    exact ⟨both _ a ps once' are, both _ b ps once' are, both _ d ps once' are, both _ e ps once' are⟩
  · have mem : p ∈ [key 20, key 21] := by
      rcases isPortfolio p hp with rfl | rfl <;> decide
    exact ⟨totals p mem, free p mem, once p mem, real p mem⟩
  · exact limits k (isMarket k hk)
  · refine held k ?_
    rcases hk with hk | hk
    · exact List.mem_append_left [key 20, key 21] (isMarket k hk)
    · rcases isPortfolio k hk with rfl | rfl <;> decide

theorem held : ∀ k ∈ [key 11, key 12, key 13, key 20, key 21], (chain.acctOrEmpty k).lamports ≠ 0 := by
  decide +kernel

theorem sane : Sane chain (key 1) (key 10) :=
  sane_of (fun _ => isMarket) (fun _ => isPortfolio) sums totals free once real limits held

theorem happened : trade.Happened := ⟨ok, sane, by unfold NotATokenProgram; decide +kernel⟩

/-! ### The chain after -/

theorem mem_of_lookup {k : Pubkey} {d : ByteArray} : ∀ {l : List (Pubkey × ByteArray)}, l.lookup k = some d →
    (k, d) ∈ l
  | [], h => nomatch h
  | (x, y) :: rest, h => by
    rw [List.lookup_cons] at h
    split at h
    · next is =>
      rw [eq_of_beq is, Option.some.inj h]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem after_data (t : Call) (hc : t.c = chain) (hm : t.metas = metas) (hs : t.sg = signers) (hi : t.ix = data)
    (hp : t.pid = key 1) (ok : t.ok) {o : List (Pubkey × ByteArray)} {b}
    (before : OfferCall.before call inputs chain.slot = .ok b) (after : OfferCall.after call inputs inputs b () = .ok o)
    (keys : o.map Prod.fst = [key 11, key 12, key 20, key 21]) (k : Pubkey) :
    (t.after.acctOrEmpty k).data = (o.lookup k).getD (chain.acctOrEmpty k).data := by
  obtain ⟨st, post, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, run, committed, calls⟩ := t.ran ok
  obtain ⟨_, b', out, before', _, after', replied⟩ := Percolator.Core.Impl.Trade.ran chain t.committed metas
    signers data (key 1) t.calls st.cpiHandler (by rw [← hc, ← hm, ← hs, ← hi]; exact t.fits) (by decide)
    (by rw [← hc, ← hm, ← hs, ← hi, ← hp]
        exact ⟨st, post, rfl, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, run, committed, calls⟩)
  have : b = b' := Except.ok.inj (before.symm.trans before')
  subst this
  have : o = out := Except.ok.inj (after.symm.trans after')
  subst this
  have held : ∀ k ∈ [key 11, key 12, key 20, key 21], ∃ a, chain.accts k = some a ∧ a.lamports = 1 := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    all_goals exact ⟨_, rfl, rfl⟩
  have new : ∀ d, o.lookup k = some d → ∃ a, chain.accts k = some a ∧ a.lamports = 1 ∧
      t.committed.accts k = some { a with data := d } := by
    intro d found
    have mem := mem_of_lookup found
    have : k ∈ o.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) mem
    rw [keys] at this
    obtain ⟨a, was, one⟩ := held k this
    exact ⟨a, was, one, replied.written (k, d) mem a was⟩
  rw [t.after_eq ok, hc]
  change ((removeEmptied chain t.committed).acctOrEmpty k).data = _
  cases found : o.lookup k with
  | some d =>
    obtain ⟨a, -, one, is⟩ := new d found
    have : ¬ (a.lamports = 0 ∧ ¬ SameAcct (t.committed.acctOrEmpty k) (chain.acctOrEmpty k)) := by
      rw [one]
      exact fun h => absurd h.1 (by decide)
    simp only [Chain.acctOrEmpty, removeEmptied, is, Option.getD_some] at this ⊢
    rw [ite_eq_right this]
  | none =>
    have other : k ∉ o.map Prod.fst := by
      intro mem
      obtain ⟨⟨k', d⟩, inside, rfl⟩ := List.mem_map.mp mem
      have no := List.lookup_eq_none_iff.mp found _ inside
      simp at no
    have same := replied.others k other (Nat.le_add_right _ _)
    have kept : (removeEmptied chain t.committed).acctOrEmpty k = t.committed.acctOrEmpty k := by
      have refl : SameAcct (t.committed.acctOrEmpty k) (chain.acctOrEmpty k) := by
        rw [same]
        simp [SameAcct]
      cases is : t.committed.accts k with
      | none => simp only [Chain.acctOrEmpty, removeEmptied, is]
      | some a =>
        have : ¬ (a.lamports = 0 ∧ ¬ SameAcct (t.committed.acctOrEmpty k) (chain.acctOrEmpty k)) :=
          fun h => h.2 refl
        simp only [Chain.acctOrEmpty, removeEmptied, is] at this ⊢
        rw [ite_eq_right this]
    rw [kept, same]
    rfl

/-! ### The sentences are about something -/

theorem afterOf_data (o : List (Pubkey × ByteArray)) (keys : o.map Prod.fst = [key 11, key 12, key 20, key 21])
    (k : Pubkey) : ((afterOf o).acctOrEmpty k).data = (o.lookup k).getD (chain.acctOrEmpty k).data := by
  have written : ∀ j, j ∉ [key 11, key 12, key 20, key 21] → o.lookup j = none := by
    intro j no
    refine List.lookup_eq_none_iff.mpr fun p mem => ?_
    have : p.1 ∈ o.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) mem
    rw [keys] at this
    exact bne_iff_ne.mpr fun e => no (e ▸ this)
  have find : ∀ l : List ChainAcct,
      (l.map fun a => { a with data := (o.lookup a.key).getD a.data }).find? (fun a => a.key == k) =
        (l.find? (fun a => a.key == k)).map fun a => { a with data := (o.lookup a.key).getD a.data } := by
    intro l
    rw [List.find?_map]
    rfl
  have new : (afterOf o).accts k = (accounts.map fun a : ChainAcct =>
      { a with data := (o.lookup a.key).getD a.data }).find? (fun a => a.key == k) := rfl
  have old : chain.accts k = accounts.find? (fun a => a.key == k) := rfl
  simp only [Chain.acctOrEmpty, new, old, find]
  cases e : accounts.find? (fun a => a.key == k) with
  | some a =>
    have same : a.key = k := eq_of_beq (List.find?_some (p := fun a : ChainAcct => a.key == k) e)
    simp only [Option.map_some, same]
  | none =>
    have : k ∉ [key 11, key 12, key 20, key 21] := by
      intro mem
      have all : ∀ j ∈ [key 11, key 12, key 20, key 21], (accounts.find? fun a => a.key == j).isSome := by
        decide +kernel
      have := all k mem
      rw [e] at this
      cases this
    rw [written k this]
    rfl

theorem short : cash trade.after (key 20) < TradeText.initialMargins trade.after (key 20) := by
  obtain ⟨o, b, before, after, keys, less⟩ := checked
  have same : ∀ k, (trade.after.acctOrEmpty k).data = ((afterOf o).acctOrEmpty k).data := fun k => by
    rw [after_data trade rfl rfl rfl rfl rfl ok before after keys, afterOf_data o keys]
  have money : cash trade.after (key 20) = cash (afterOf o) (key 20) := by
    simp only [cash, portfolioAt, same]
  have margins : TradeText.initialMargins trade.after (key 20) = TradeText.initialMargins (afterOf o) (key 20) := by
    simp only [TradeText.initialMargins, Positions.positions, marketAt, same]
  rw [money, margins]
  exact less

theorem parts : ∀ part ∈ [Fill.bothOpen, Fill.bothClose, Fill.handedOver], ∃ f ∈ trade.fills,
    0 < part f trade.c ∧ f.price ≠ 0 ∧ f.price ≠ f.mark trade.c ∧ 0 < (f.m trade.c).tradeFeeBps := by
  intro part hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  all_goals decide +kernel

theorem onlyReduces : ∃ f ∈ trade.fills, f.buyerOnlyReduces := by decide +kernel

theorem twoMarkets : 2 ≤ trade.fills.length := by decide +kernel

theorem opens : ∃ f ∈ trade.fills, 0 < f.adds trade.c trade.buyer.key := by decide +kernel

theorem _root_.Percolator.Core.Audit.TradeOp11.promisesNV : PromisesNV :=
  ⟨fun part hp => ⟨trade, happened, parts part hp⟩, ⟨trade, happened, onlyReduces⟩,
    ⟨trade, happened, twoMarkets⟩, trade, happened, opens, short⟩

end Percolator.Core.Audit.TradeOp11.Example
