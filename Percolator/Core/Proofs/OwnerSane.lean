import Percolator.Core.Proofs.DexSol
import Percolator.Core.Proofs.OwnerOps
import Percolator.Core.Proofs.SaneStep
import Percolator.Core.Proofs.Words
import Percolator.Core.Audit.Positions

/-! # Ops 22, 19 and 26 keep `Sane` -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.OwnerSane
open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.OwnerOps
open Percolator.Core.Proofs.SaneStep (unheld_same)

theorem positions_of_data {c c' : Chain} {p : Pubkey} (h : (c'.acctOrEmpty p).data = (c.acctOrEmpty p).data) :
    positions c' p = positions c p := by
  unfold positions
  rw [h]

theorem records_of {c c' : Chain} {pid dex k : Pubkey} (data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data)
    (owner : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner) :
    marketAt c' k = marketAt c k ∧ (MarketOf c' pid dex k ↔ MarketOf c pid dex k) ∧
      (PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) := by
  simp only [marketAt, MarketOf, PortfolioOf, portfolioAt, data, owner, and_self]

/-- An account without data is no record. -/
theorem no_record {c : Chain} {pid dex k : Pubkey} (empty : (c.acctOrEmpty k).data.size = 0) :
    ¬ MarketOf c pid dex k ∧ ¬ PortfolioOf c pid dex k :=
  ⟨fun h => absurd (empty.symm.trans h.2.1) (by decide), fun h => absurd (empty.symm.trans h.2.1) (by decide)⟩

/-- Closing one record keeps `Sane`, if no position names it and the other accounts keep their data and their SOL. -/
theorem sane_without {c c' : Chain} {pid dex t : Pubkey} (sane : Sane c pid dex)
    (empty : (c'.acctOrEmpty t).data.size = 0)
    (same : ∀ k, k ≠ t → (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)
    (rich : ∀ k, k ≠ t → (c.acctOrEmpty k).lamports ≠ 0 → (c'.acctOrEmpty k).lamports ≠ 0)
    (unnamed : ∀ p, PortfolioOf c pid dex p → ∀ x ∈ positions c p, x.market ≠ t)
    (later : c.slot.toNat ≤ c'.slot.toNat := by exact Nat.le_refl _) :
    Sane c' pid dex := by
  obtain ⟨sums, shapes, limits, sol⟩ := sane
  have gone := no_record (pid := pid) (dex := dex) empty
  have neM : ∀ k, MarketOf c' pid dex k → k ≠ t := fun k h e => gone.1 (e ▸ h)
  have neP : ∀ p, PortfolioOf c' pid dex p → p ≠ t := fun p h e => gone.2 (e ▸ h)
  have recs := fun k (ne : k ≠ t) => records_of (pid := pid) (dex := dex) (same k ne).1 (same k ne).2
  have market : ∀ k, MarketOf c' pid dex k → MarketOf c pid dex k ∧ marketAt c' k = marketAt c k := fun k h =>
    ⟨(recs k (neM k h)).2.1.mp h, (recs k (neM k h)).1⟩
  have portfolio : ∀ p, PortfolioOf c' pid dex p → PortfolioOf c pid dex p ∧ positions c' p = positions c p :=
    fun p h => ⟨(recs p (neP p h)).2.2.mp h, positions_of_data (same p (neP p h)).1⟩
  refine ⟨fun ps once all k hk => ?_, fun p hp => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have held : ∀ f, heldIn c' ps k f = heldIn c ps k f := fun f => by
      unfold heldIn
      exact congrArg List.sum (List.map_congr_left fun p hp => by rw [(portfolio p (all p hp)).2])
    have unheld : ∀ side, withoutHolder c' ps k side = withoutHolder c ps k side := fun side =>
      unheld_same side (fun p hp => (portfolio p (all p hp)).2) (by rw [(market k hk).2]; exact ⟨rfl, rfl, rfl, rfl⟩)
    simp only [held, unheld, (market k hk).2]
    exact sums ps once (fun p hp => (portfolio p (all p hp)).1) k (market k hk).1
  · have hp' := portfolio p hp
    obtain ⟨exact_, free, once, each⟩ := shapes p hp'.1
    rw [(same p (neP p hp)).1, hp'.2]
    refine ⟨exact_, free, once, fun x hx => ?_⟩
    obtain ⟨a, b, rest⟩ := each x hx
    have r := recs x.market (unnamed p hp'.1 x hx)
    rw [r.1]
    exact ⟨r.2.1.mpr a, b, rest⟩
  · rw [(market k hk).2]
    have old := limits k (market k hk).1
    exact ⟨old.1, Nat.le_trans old.2 later⟩
  · rcases hk with ⟨eDex, isDex⟩ | hk
    · have ne : k ≠ t := fun e => absurd (empty.symm.trans (e ▸ isDex.2.1)) (by decide)
      refine rich k ne (sol k (.inl ⟨eDex, ?_⟩))
      unfold DexOf at isDex ⊢
      rwa [(same k ne).1, (same k ne).2] at isDex
    have ne : k ≠ t := hk.elim (neM k) (neP k)
    exact rich k ne (sol k (.inr (hk.imp (fun h => (market k h).1) (fun h => (portfolio k h).1))))

/-! ## Op 22 -/

theorem matcher_sane (d : Matcher) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex) :
    Sane d.after d.pid dex := by
  have record : PortfolioAt d.pfl.old d.pid := (matcher_onlyIf d ok).2.2.2.2.2.1
  obtain ⟨after, places, data, record', only⟩ := matcher_effect d ok
  obtain ⟨sums, shapes, limits, sol⟩ := sane
  have same : ∀ k, k ≠ d.pfl.key → d.after.acctOrEmpty k = d.c.acctOrEmpty k := fun k ne =>
    d.after_of_onlyChanges ok only (by simpa using ne)
  have size : (d.c.acctOrEmpty d.pfl.key).data.size = Rec.Portfolio.accountSize.toNat := record.2.2.1
  have size' : (d.after.acctOrEmpty d.pfl.key).data.size = Rec.Portfolio.accountSize.toNat := record'.2.2.1
  have owner : (d.after.acctOrEmpty d.pfl.key).owner = (d.c.acctOrEmpty d.pfl.key).owner :=
    record'.2.1.trans record.2.1.symm
  have head : portfolioAt d.after d.pfl.key = { portfolioAt d.c d.pfl.key with matcherCtx := d.ctx.key } := by
    have m : byteArrayReadU32 (d.after.acctOrEmpty d.pfl.key).data 0 =
        byteArrayReadU32 (d.c.acctOrEmpty d.pfl.key).data 0 := record'.2.2.2.trans record.2.2.2.symm
    have r : Rec.Portfolio.readBytes (d.after.acctOrEmpty d.pfl.key).data =
        { d.pfl.before with matcherCtx := d.ctx.key } := after
    exact r
  have legs : ∀ j < 8, positionIn (d.after.acctOrEmpty d.pfl.key).data j =
      positionIn (d.c.acctOrEmpty d.pfl.key).data j := fun j small => places j small
  have notMarket : ∀ {c : Chain}, (c.acctOrEmpty d.pfl.key).data.size = Rec.Portfolio.accountSize.toNat →
      ¬ MarketOf c d.pid dex d.pfl.key := fun s h => absurd (s.symm.trans h.2.1) (by decide)
  have markets : ∀ k, MarketOf d.after d.pid dex k ↔ MarketOf d.c d.pid dex k := fun k => by
    by_cases e : k = d.pfl.key
    · subst e
      exact ⟨fun h => absurd h (notMarket size'), fun h => absurd h (notMarket size)⟩
    · simp only [MarketOf, marketAt, same k e]
  have marketSame : ∀ k, MarketOf d.c d.pid dex k → marketAt d.after k = marketAt d.c k := fun k h => by
    have e : k ≠ d.pfl.key := fun e => notMarket size (e ▸ h)
    simp only [marketAt, same k e]
  have portfolios : ∀ p, PortfolioOf d.after d.pid dex p ↔ PortfolioOf d.c d.pid dex p := fun p => by
    by_cases e : p = d.pfl.key
    · subst e
      unfold PortfolioOf
      have marker : byteArrayReadU32 (d.after.acctOrEmpty d.pfl.key).data 0 =
          byteArrayReadU32 (d.c.acctOrEmpty d.pfl.key).data 0 := record'.2.2.2.trans record.2.2.2.symm
      rw [head, owner, size', size, marker]
    · simp only [PortfolioOf, portfolioAt, same p e]
  have places_ : ∀ p, positions d.after p = positions d.c p := fun p => by
    by_cases e : p = d.pfl.key
    · subst e
      unfold positions
      exact congrArg (List.filter _) (List.map_congr_left fun j hj => legs j (List.mem_range.mp hj))
    · exact positions_of_data (by rw [same p e])
  -- the header totals and the places of a portfolio
  have shape : ∀ p, SumsExact (d.c.acctOrEmpty p).data →
      SumsExact (d.after.acctOrEmpty p).data ∧ ∀ j < 8,
        positionIn (d.after.acctOrEmpty p).data j = positionIn (d.c.acctOrEmpty p).data j := fun p old => by
    by_cases ne : p ≠ d.pfl.key
    · rw [same p ne]
      exact ⟨old, fun _ _ => rfl⟩
    have e : p = d.pfl.key := Decidable.not_not.mp ne
    subst e
    refine ⟨?_, legs⟩
    obtain ⟨t1, t2, t3, t4⟩ := old
    have sumSame : ∀ g : Percolator.Rec.Leg → UInt64, sumOf g (d.after.acctOrEmpty d.pfl.key).data =
        sumOf g (d.c.acctOrEmpty d.pfl.key).data := fun g => by
      rw [SaneStep.header_sum, SaneStep.header_sum]
      refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
      unfold SaneStep.active
      rw [legs j (List.mem_range.mp hj)]
    have h1 : (Rec.Portfolio.readBytes (d.after.acctOrEmpty d.pfl.key).data).totalLockedMm =
        (Rec.Portfolio.readBytes (d.c.acctOrEmpty d.pfl.key).data).totalLockedMm := by
      have h := congrArg Rec.Portfolio.totalLockedMm head
      exact h
    have h2 : (Rec.Portfolio.readBytes (d.after.acctOrEmpty d.pfl.key).data).totalMm =
        (Rec.Portfolio.readBytes (d.c.acctOrEmpty d.pfl.key).data).totalMm := by
      have h := congrArg Rec.Portfolio.totalMm head
      exact h
    have h3 : (Rec.Portfolio.readBytes (d.after.acctOrEmpty d.pfl.key).data).totalIm =
        (Rec.Portfolio.readBytes (d.c.acctOrEmpty d.pfl.key).data).totalIm := by
      have h := congrArg Rec.Portfolio.totalIm head
      exact h
    refine ⟨?_, ?_, ?_, fun j hj => ?_⟩
    · rw [h1, sumSame]
      exact t1
    · rw [h2, sumSame]
      exact t2
    · rw [h3, sumSame]
      exact t3
    · rw [legs j hj]
      exact t4 j hj
  refine ⟨fun ps once all k hk => ?_, fun p hp => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have hk' := (markets k).mp hk
    have held : ∀ f, heldIn d.after ps k f = heldIn d.c ps k f := fun f => by
      unfold heldIn
      exact congrArg List.sum (List.map_congr_left fun p _ => by rw [places_ p])
    have unheld : ∀ side, withoutHolder d.after ps k side = withoutHolder d.c ps k side := fun side =>
      unheld_same side (fun p _ => places_ p) (by rw [marketSame k hk']; exact ⟨rfl, rfl, rfl, rfl⟩)
    simp only [held, unheld, marketSame k hk']
    exact sums ps once (fun p hp => (portfolios p).mp (all p hp)) k hk'
  · have hp' := (portfolios p).mp hp
    obtain ⟨exact_, free, once, each⟩ := shapes p hp'
    have now := shape p exact_
    rw [places_ p]
    refine ⟨now.1, fun j hj z => ?_, once, fun x hx => ?_⟩
    · rw [now.2 j hj] at z ⊢
      exact free j hj z
    · obtain ⟨a, b, rest⟩ := each x hx
      rw [marketSame _ a]
      exact ⟨(markets _).mpr a, b, rest⟩
  · have hk' := (markets k).mp hk
    rw [marketSame k hk']
    exact ⟨(limits k hk').1, Nat.le_trans (limits k hk').2 (Percolator.DexSol.later d ok)⟩
  · rcases hk with ⟨eDex, isDex⟩ | hk
    · exact dex_rich (sol k) eDex isDex (same k (ne_dex_size isDex size' (by decide)))
    have before := sol k (.inr (hk.imp (markets k).mp (portfolios k).mp))
    by_cases e : k = d.pfl.key
    · subst e
      change d.pfl.new.lamports ≠ 0
      rw [data.2.1]
      exact data.1
    · rw [same k e]
      exact before

/-! ## Ops 19 and 26 -/

/-- What a close leaves of the accounts other than the closed one. -/
theorem beside_close {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    {t e : Pubkey} (only : d.OnlyChanges [t, e])
    (paid : d.after.acctOrEmpty e = { d.c.acctOrEmpty e with lamports := (d.after.acctOrEmpty e).lamports })
    (more : (d.after.acctOrEmpty e).lamports.toNat =
      (d.c.acctOrEmpty e).lamports.toNat + (d.c.acctOrEmpty t).lamports.toNat) (k : Pubkey) (ne : k ≠ t) :
    (d.after.acctOrEmpty k).data = (d.c.acctOrEmpty k).data ∧
    (d.after.acctOrEmpty k).owner = (d.c.acctOrEmpty k).owner ∧
    ((d.c.acctOrEmpty k).lamports ≠ 0 → (d.after.acctOrEmpty k).lamports ≠ 0) := by
  by_cases dest : k = e
  · rw [dest]
    refine ⟨by rw [paid], by rw [paid], fun had now => had ?_⟩
    have zero : (d.after.acctOrEmpty e).lamports.toNat = 0 := by rw [now]; rfl
    exact UInt64.toNat_inj.mp (show (d.c.acctOrEmpty e).lamports.toNat = 0 by omega)
  · rw [d.after_of_onlyChanges ok only (by simp [ne, dest])]
    exact ⟨rfl, rfl, id⟩

theorem portfolio_sane (d : ClosePfl) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex) :
    Sane d.after d.pid dex := by
  have record : PortfolioAt d.pfl.old d.pid := (portfolio_onlyIf d ok).2.2.2.2.2.2.1
  obtain ⟨closed, paid, more, only⟩ := portfolio_closed d ok
  have rest := beside_close d ok only paid more
  refine sane_without (later := Percolator.DexSol.later d ok) sane (gone d ok d.pfl.key closed.2.1 closed.2.2).1
      (fun k ne => ⟨(rest k ne).1, (rest k ne).2.1⟩)
    (fun k ne => (rest k ne).2.2) fun p hp x hx e => ?_
  have market := ((sane.2.1 p hp).2.2.2 x hx).1
  rw [e] at market
  have size : (d.c.acctOrEmpty d.pfl.key).data.size = Rec.Portfolio.accountSize.toNat := record.2.2.1
  exact absurd (size.symm.trans market.2.1) (by decide)

theorem market_sane (d : CloseMkt) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex) :
    Sane d.after d.pid dex := by
  obtain ⟨_, _, _, _, _, _, _, _, noLegs, noGains, _⟩ := market_onlyIf d ok
  obtain ⟨closed, paid, more, only⟩ := market_closed d ok
  have rest := beside_close d ok only paid more
  refine sane_without (later := Percolator.DexSol.later d ok) sane (gone d ok d.mkt.key closed.2.1 closed.2.2).1
      (fun k ne => ⟨(rest k ne).1, (rest k ne).2.1⟩)
    (fun k ne => (rest k ne).2.2) fun p hp x hx e => ?_
  -- a position of a market with no open position and no gain would be empty
  obtain ⟨market, _, holds, _⟩ := (sane.2.1 p hp).2.2.2 x hx
  rw [e] at market
  have held := sane.1 [p] (by simp) (fun q hq => (List.mem_singleton.mp hq) ▸ hp) d.mkt.key market
  have listed : ∀ f : Percolator.Rec.Leg → Nat, f x ≤ heldIn d.c [p] d.mkt.key f := fun f => by
    have mem : f x ∈ ((positions d.c p).filter (·.market = d.mkt.key)).map f :=
      List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simpa using e⟩, rfl⟩
    have le : ∀ (n : Nat) (l : List Nat), n ∈ l → n ≤ l.sum := fun n l => by
      induction l with
      | nil => exact fun h => absurd h List.not_mem_nil
      | cons a l ih =>
        intro h
        rw [List.sum_cons]
        rcases List.mem_cons.mp h with rfl | h
        · exact Nat.le_add_right _ _
        · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)
    simpa [heldIn] using le _ _ mem
  have legs : (marketAt d.c d.mkt.key).activeLegs = 0 := by
    exact noLegs
  have gains : (marketAt d.c d.mkt.key).totalPosPnl = 0 := by
    exact noGains
  rcases holds with notFlat | gain
  · have one := Nat.le_trans (listed fun l => if l.side = SIDE_FLAT then 0 else 1) held.2.2.2.2.2
    rw [legs, ite_eq_right notFlat] at one
    exact absurd one (by decide)
  · have some_ := Nat.le_trans (listed (·.posPnl.toNat)) held.2.2.2.2.1
    rw [gains] at some_
    have pos : 0 < x.posPnl.toNat := UInt64.lt_iff_toNat_lt.mp gain
    exact absurd (Nat.lt_of_lt_of_le pos some_) (by decide)

end Percolator.Core.Proofs.OwnerSane
