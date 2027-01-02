import Percolator.Core.Proofs.NeverBiggerStep
import Percolator.Core.Proofs.UnsignedTrades

/-!
# `Headline.NeverBigger` for the calls that trade and take over

A portfolio whose owner did not sign is not a trader, so its positions stay as they were; a takeover writes it with at
most the size it had. Neither call raises the factor of a side that it holds.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.NeverBigger

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

private theorem one_le : ∀ {xs : List Nat}, 1 ∈ xs → 1 ≤ xs.sum
  | x :: rest, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with e | e
    · omega
    · have := one_le e
      omega

private theorem step_of {op : UInt8} (routed : Attempt.Routes Percolator.Core.program op Percolator.Core.program)
    (each : ∀ (d : Attempt Percolator.Core.program op 0), d.ok → ∀ dex p, (∀ other, Sane d.c d.pid other) →
      PortfolioOf d.c d.pid dex p → (portfolioAt d.c p).owner ∉ d.sg →
      (op = IxOp.tradeWithMatcher → (portfolioAt d.c p).matcherCtx = Pubkey.zero) → Smaller d.c d.committed p) :
    NeverBiggerOpStep op := by
  intro dep dex p c c' metas sg data calls entry sane unsigned alone byte step is
  refine Pays.of_call routed (Q := fun b => Smaller c b p) entry byte step (fun d ok pid same _ signers => ?_)
  have := each d ok dex p (by rw [pid, same]; exact sane) (by rw [pid, same]; exact is)
    (by rw [same, signers]; exact unsigned) (fun matched => by rw [same]; exact alone (byte.trans matched))
  rwa [same] at this

/-- The market of a position that `p` holds. -/
private theorem market_of {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    {l : Rec.Leg} (here : l ∈ sided c p) : MarketOf c pid dex l.market :=
  ((sane.2.1 p is).2.2.2 l (List.mem_filter.mp here).1).1

private theorem written_factor {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex)
    (is : PortfolioOf c pid dex p) {l : Rec.Leg} (here : l ∈ sided c p) : 0 < l.factor.toNat := by
  obtain ⟨mem, live⟩ := List.mem_filter.mp here
  exact UInt64.lt_iff_toNat_lt.mp
    (((sane.2.1 p is).2.2.2 l mem).2.2.2.2.2.1 (of_decide_eq_true live)).1

/-- A market of another DEX than the one that the call is about. -/
private theorem market_apart {run : Ptr → SolanaM Unit} {op : UInt8} {d : Attempt run op 0} (ok : d.ok)
    {home dex k : Pubkey} (others : OtherDexes.OthersStay d.c d.after d.pid home) (ne : dex ≠ home)
    (isM : MarketOf d.c d.pid dex k) : marketAt d.committed k = marketAt d.c k := by
  have eq := others dex k ne (.inl (.inl isM))
  have same : d.committed.acctOrEmpty k = d.c.acctOrEmpty k := by
    refine (Pays.committed_after ok ?_).trans eq
    rw [eq, isM.2.1]
    decide
  unfold marketAt
  rw [same]

/-- The factor of the side of a position that `p` still holds did not rise in a trade. -/
private theorem trade_falls {op : UInt8} {d : Attempt Percolator.Core.program op 0} (ok : d.ok)
    (shows : TradeAttempts.Trades d) (silent : op ≠ IxOp.tradeWithMatcher → d.calls = [])
    (dex p : Pubkey) (sane : Sane d.c d.pid dex) (after : Sane d.after d.pid dex)
    (is : PortfolioOf d.c d.pid dex p) (unsigned : (portfolioAt d.c p).owner ∉ d.sg)
    (alone : op = IxOp.tradeWithMatcher → (portfolioAt d.c p).matcherCtx = Pubkey.zero) :
    Smaller d.c d.committed p := by
  intro l' there
  obtain ⟨l, here, market, side, how⟩ := Unsigned.trades_written d ok shows silent dex p sane is unsigned alone l' there
  refine ⟨l, here, market, side, Unsigned.exact_le (written_factor sane is here) ?_ how⟩
  have isM := market_of sane is here
  have sides : sideFactor l' (marketAt d.c l.market) = sideFactor l (marketAt d.c l.market) := by
    unfold sideFactor
    rw [side]
  obtain ⟨home, others, trade⟩ := shows
  by_cases apart : dex = home
  rotate_left
  · rw [← market, market_apart ok others apart isM, sides]
    exact Nat.le_refl _
  subst apart
  obtain ⟨t, matcher, same, isTrade⟩ := trade sane
  subst same
  obtain ⟨⟨still, -⟩, done, signed⟩ := isTrade.over ok
  have notTrader : p ≠ t.a ∧ p ≠ t.b := by
    have not_ : ∀ q, Audit.Never.Consented d.c q (TradeAttempts.entryOf d) → p ≠ q := by
      rintro q ⟨metas, sg, data, calls, entry, who⟩ rfl
      cases entry
      rcases who with signer | ⟨has, call, made, -⟩
      · exact unsigned signer
      · by_cases matched : op = IxOp.tradeWithMatcher
        · exact has (alone matched)
        · rw [silent matched] at made
          cases made
    exact ⟨not_ _ signed.consent.1, not_ _ signed.consent.2⟩
  have kept : positions d.committed p = positions d.c p :=
    (TradeDone.untouched done is notTrader.1 notTrader.2).1
  rw [← market]
  by_cases traded : l.market ∈ t.fills.map (·.market)
  rotate_left
  · have same : d.committed.acctOrEmpty l.market = d.c.acctOrEmpty l.market :=
      TradeDone.kept done (.inl isM.1) (fun e => by
          have : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
          exact this (isM.2.1.symm.trans (e ▸ done.records.1.2.1)))
        (fun e => by
          have : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
          exact this (isM.2.1.symm.trans (e ▸ done.records.2.2.1))) traded
    unfold marketAt at sides ⊢
    rw [same, sides]
    exact Nat.le_refl _
  obtain ⟨f, mem, fill⟩ := List.mem_map.mp traded
  -- `p` is still counted among the holders of its side, so the side was not emptied
  have isM' : MarketOf d.committed d.pid t.dex l.market := (TradeDone.kinds_after done l.market).1.mpr isM
  have isP' : PortfolioOf d.committed d.pid t.dex p := (TradeDone.kinds_after done p).2.1.mpr is
  have has : l' ∈ (positions d.committed p).filter (·.market = l.market) :=
    List.mem_filter.mpr ⟨(List.mem_filter.mp there).1, decide_eq_true market.symm⟩
  have counted : ∀ s : UInt8, l'.side = s → 1 ≤ heldIn d.committed [p] l.market (holds s) := fun s e => by
    have one : holds s l' ∈ ((positions d.committed p).filter (·.market = l.market)).map (holds s) :=
      List.mem_map_of_mem has
    rw [show holds s l' = 1 by unfold holds; rw [ite_eq_left e]] at one
    have := one_le one
    simpa [heldIn] using this
  have now : d.after = d.committed := still
  rw [now] at after
  have limits := after.1 [p] (by simp) (fun q mem => by rw [List.mem_singleton.mp mem]; exact isP') l.market isM'
  have live : l'.side ≠ SIDE_FLAT := of_decide_eq_true (List.mem_filter.mp there).2
  have factors := TradeDone.factors_after done sane mem
  have fm : ∀ c, f.m c = marketAt c l.market := fun c => by rw [← fill]; rfl
  simp only [fm] at factors
  change (marketAt d.committed l.market).factorLong.toNat =
      (if (marketAt d.committed l.market).holdersLong = 0 then _ else (marketAt d.c l.market).factorLong.toNat) ∧
    (marketAt d.committed l.market).factorShort.toNat =
      (if (marketAt d.committed l.market).holdersShort = 0 then _ else (marketAt d.c l.market).factorShort.toNat)
    at factors
  rw [← sides]
  unfold sideFactor
  split
  · rename_i long
    have := Nat.le_trans (counted _ (eq_of_beq long)) limits.1
    rw [factors.1, ite_eq_right (fun e => by rw [e] at this; exact absurd this (by decide))]
    exact Nat.le_refl _
  · rename_i notLong
    have short : l'.side = SIDE_SHORT := by
      have notLong : l'.side ≠ SIDE_LONG := fun e => notLong (beq_iff_eq.mpr e)
      have := ((after.2.1 p isP').2.2.2 l' (List.mem_filter.mp has).1).2.2.2.1
      rcases this with e | e | e
      · exact absurd e live
      · exact absurd e notLong
      · exact e
    have := Nat.le_trans (counted _ short) limits.2.1
    rw [factors.2, ite_eq_right (fun e => by rw [e] at this; exact absurd this (by decide))]
    exact Nat.le_refl _

theorem trade_step : NeverBiggerOpStep IxOp.trade :=
  step_of Percolator.Core.itself fun d ok dex p sane is unsigned alone =>
    trade_falls ok (TradeSignedAttempts.trades d ok) (fun _ => TradeSignedAttempts.silent d ok) dex p (sane dex)
      (EveryDex.trades TradeSignedAttempts.trades d ok dex (sane dex)) is unsigned alone

theorem matched_step : NeverBiggerOpStep IxOp.tradeWithMatcher :=
  step_of Percolator.Core.itself fun d ok dex p sane is unsigned alone =>
    trade_falls ok (TradeWithMatcherAttempts.trades d ok) (fun ne => absurd rfl ne) dex p (sane dex)
      (EveryDex.trades TradeWithMatcherAttempts.trades d ok dex (sane dex)) is unsigned alone

theorem takeover_step : NeverBiggerOpStep IxOp.takeover :=
  step_of Percolator.Core.itself fun d ok dex p sane is unsigned _ => by
    intro l' there
    have shows := TakeoverAttempts.takes d ok
    obtain ⟨l, here, market, side, how⟩ := Unsigned.takes_written d ok shows dex p (sane dex) is unsigned l' there
    refine ⟨l, here, market, side, Unsigned.exact_le (written_factor (sane dex) is here) ?_ how⟩
    have isM := market_of (sane dex) is here
    have sides : sideFactor l' (marketAt d.c l.market) = sideFactor l (marketAt d.c l.market) := by
      unfold sideFactor
      rw [side]
    obtain ⟨home, others, takeover⟩ := shows
    rw [← market]
    by_cases apart : dex = home
    rotate_left
    · rw [market_apart ok others apart isM, sides]
      exact Nat.le_refl _
    subst apart
    obtain ⟨h, same, isTakeover⟩ := takeover (sane dex)
    subst same
    obtain ⟨-, done, -⟩ := isTakeover.over ok
    have stays : sideFactor l' (marketAt d.committed l.market) = sideFactor l' (marketAt d.c l.market) :=
      TakeoverDone.factors_stay done (sane _) isM l'
    rw [stays, sides]
    exact Nat.le_refl _

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.NeverBigger."

end Percolator.Core.Proofs.NeverBigger
