import Percolator.Core.Proofs.MillionthTakeover
import Percolator.Core.Proofs.TakeoverAttempts
import Percolator.Core.Proofs.TakeoverTable
import Percolator.Core.Proofs.SidedRows
import Percolator.Core.Proofs.UntouchedRows
import Percolator.Core.Proofs.RowTables
import Percolator.Core.Proofs.TradeSignedAttempts
import Percolator.Core.Proofs.TradeWithMatcherAttempts

/-!
# What a trade or a takeover writes of a position that its owner did not sign for

Every position that a portfolio holds on a side afterwards was there before, in the same market and on the same side.
Either its size and factor are written as before, or it is written at the factor that the side had, with at most the
size it had then. Only the DEX of the portfolio is taken to be sane.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Unsigned

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

def Written (c c' : Chain) (p : Pubkey) : Prop := ∀ l' ∈ sided c' p, ∃ l ∈ sided c p,
  l.market = l'.market ∧ l.side = l'.side ∧
    ((l'.qty = l.qty ∧ l'.factor = l.factor) ∨
      (l'.factor = sideFactor l (marketAt c l.market) ∧
        l'.qty.toNat ≤ l.qty.toNat * (sideFactor l (marketAt c l.market)).toNat / l.factor.toNat))

private theorem cross {a x b y : Nat} (hx : 0 < x) (hy : 0 < y) (le : a * y ≤ b * x) :
    (a : Rat) / (x : Rat) ≤ (b : Rat) / (y : Rat) := by
  have X : (0 : Rat) < x := Rat.natCast_pos.mpr hx
  have Y : (0 : Rat) < y := Rat.natCast_pos.mpr hy
  refine Rat.le_of_mul_le_mul_right ?_ (Rat.mul_pos X Y)
  have left : (a : Rat) / x * ((x : Rat) * y) = ((a * y : Nat) : Rat) := by
    rw [← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt X), Rat.natCast_mul]
  have right : (b : Rat) / y * ((x : Rat) * y) = ((b * x : Nat) : Rat) := by
    rw [Rat.mul_comm (x : Rat), ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt Y), Rat.natCast_mul]
  rw [left, right]
  exact Rat.natCast_le_natCast.mpr le

/-- The exact size does not grow, if the factor of the side did not rise. -/
theorem exact_le {m m' : Rec.Market} {l l' : Rec.Leg} (written : 0 < l.factor.toNat)
    (falls : (sideFactor l' m').toNat ≤ (sideFactor l m).toNat)
    (how : (l'.qty = l.qty ∧ l'.factor = l.factor) ∨
      (l'.factor = sideFactor l m ∧ l'.qty.toNat ≤ l.qty.toNat * (sideFactor l m).toNat / l.factor.toNat)) :
    exactOn l'.side m' l' ≤ exactOn l.side m l := by
  unfold exactOn
  rw [ite_eq_left (rfl : l.side = l.side), ite_eq_left (rfl : l'.side = l'.side), ← Rat.natCast_mul, ← Rat.natCast_mul]
  have parts : 0 < Audit.PARTS := by decide
  change _ / (_ : Rat) ≤ _ / (_ : Rat)
  generalize (sideFactor l' m').toNat = s' at falls ⊢
  generalize hs : (sideFactor l m).toNat = s at falls how ⊢
  by_cases zero : l'.factor.toNat = 0
  · rw [zero, Nat.zero_mul, show ((0 : Nat) : Rat) = 0 from rfl, Rat.div_def, Rat.inv_zero, Rat.mul_zero, Rat.div_def]
    exact Rat.mul_nonneg Rat.natCast_nonneg ((Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.mul_pos written parts)))))
  refine cross (Nat.mul_pos (Nat.pos_of_ne_zero zero) parts) (Nat.mul_pos written parts) ?_
  have le : l'.qty.toNat * s' * l.factor.toNat ≤ l.qty.toNat * s * l'.factor.toNat := by
    rcases how with ⟨qty, factor⟩ | ⟨factor, qty⟩
    · rw [qty, factor]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ falls)
    rw [factor, hs]
    calc l'.qty.toNat * s' * l.factor.toNat = l'.qty.toNat * l.factor.toNat * s' := Nat.mul_right_comm _ _ _
      _ ≤ l.qty.toNat * s * s := Nat.mul_le_mul ((Nat.le_div_iff_mul_le written).mp qty) falls
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ le

/-- The records that a call does not write. -/
theorem written_of_subset {c c' : Chain} {p : Pubkey} (held : ∀ l' ∈ sided c' p, l' ∈ sided c p) : Written c c' p :=
  fun l' mem => ⟨l', held l' mem, rfl, rfl, .inl ⟨rfl, rfl⟩⟩

private theorem written_of_positions {a b : Chain} {p : Pubkey} (same : positions b p = positions a p) :
    Written a b p :=
  written_of_subset (by
    unfold Audit.Headline.sided
    rw [same]
    exact fun _ m => m)

private theorem elsewhere {run : Ptr → SolanaM Unit} {op : UInt8} {d : Attempt run op 0} (ok : d.ok)
    {home dex p : Pubkey} (others : OtherDexes.OthersStay d.c d.after d.pid home) (ne : dex ≠ home)
    (is : PortfolioOf d.c d.pid dex p) : Written d.c d.committed p := by
  have eq := others dex p ne (.inl (.inr (.inl is)))
  have same : d.committed.acctOrEmpty p = d.c.acctOrEmpty p := by
    refine (Pays.committed_after ok ?_).trans eq
    rw [eq, is.2.1]
    decide
  refine written_of_positions ?_
  unfold positions
  rw [same]

private theorem not_trader {run : Ptr → SolanaM Unit} {op : UInt8} {d : Attempt run op 0} {p q : Pubkey}
    (unsigned : (portfolioAt d.c p).owner ∉ d.sg)
    (alone : op = IxOp.tradeWithMatcher → (portfolioAt d.c p).matcherCtx = Pubkey.zero)
    (silent : op ≠ IxOp.tradeWithMatcher → d.calls = [])
    (consent : Audit.Never.Consented d.c q (TradeAttempts.entryOf d)) : p ≠ q := by
  rintro rfl
  obtain ⟨metas, sg, data, calls, same, who⟩ := consent
  cases same
  rcases who with signed | ⟨has, call, made, -⟩
  · exact unsigned signed
  · by_cases matched : op = IxOp.tradeWithMatcher
    · exact has (alone matched)
    · rw [silent matched] at made
      cases made

theorem trades_written {run : Ptr → SolanaM Unit} {op : UInt8} (d : Attempt run op 0) (ok : d.ok)
    (shows : TradeAttempts.Trades d) (silent : op ≠ IxOp.tradeWithMatcher → d.calls = []) (dex p : Pubkey)
    (sane : Sane d.c d.pid dex) (is : PortfolioOf d.c d.pid dex p) (unsigned : (portfolioAt d.c p).owner ∉ d.sg)
    (alone : op = IxOp.tradeWithMatcher → (portfolioAt d.c p).matcherCtx = Pubkey.zero) :
    Written d.c d.committed p := by
  obtain ⟨home, others, there⟩ := shows
  by_cases here : dex = home
  rotate_left
  · exact elsewhere ok others here is
  subst here
  obtain ⟨t, matcher, same, isTrade⟩ := there sane
  subst same
  obtain ⟨-, done, signed⟩ := isTrade.over ok
  have a : p ≠ t.a := not_trader unsigned alone silent signed.consent.1
  have b : p ≠ t.b := not_trader unsigned alone silent signed.consent.2
  exact written_of_positions (TradeDone.untouched done is a b).1

theorem takes_written {run : Ptr → SolanaM Unit} {op : UInt8} (d : Attempt run op 0) (ok : d.ok)
    (shows : TradeAttempts.Takes d) (dex p : Pubkey) (sane : Sane d.c d.pid dex) (is : PortfolioOf d.c d.pid dex p)
    (unsigned : (portfolioAt d.c p).owner ∉ d.sg) : Written d.c d.committed p := by
  obtain ⟨home, others, there⟩ := shows
  by_cases here : dex = home
  rotate_left
  · exact elsewhere ok others here is
  subst here
  obtain ⟨h, same, isTakeover⟩ := there sane
  subst same
  obtain ⟨-, done, signed⟩ := isTakeover.over ok
  have taker : p ≠ (TradeAttempts.hitOf d h).taker := by
    intro e
    obtain ⟨metas, sg, data, calls, entry, owner, -⟩ := signed.named
    cases entry
    exact unsigned (e ▸ owner)
  by_cases loser : p = (TradeAttempts.hitOf d h).loser
  rotate_left
  · have apart : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
    have view : d.committed.acctOrEmpty p = d.c.acctOrEmpty p := TakeoverDone.stranger done loser taker fun (e : p = (TradeAttempts.hitOf d h).market) =>
      apart (is.2.1.symm.trans (e ▸ done.records.2.2.2.1))
    refine written_of_positions ?_
    unfold positions
    rw [view]
  intro l' there'
  obtain ⟨has, live⟩ := List.mem_filter.mp there'
  have grown := TakeoverDone.loser_no_growth done sane
  rw [← loser] at grown
  obtain ⟨l, mem, market, -, side, -⟩ := Classical.byContradiction fun none =>
    grown ⟨l', has, of_decide_eq_true live, none⟩
  have here' : l ∈ sided d.c p := List.mem_filter.mpr ⟨mem, side ▸ live⟩
  refine ⟨l, here', market, side, ?_⟩
  rcases Millionth.takeover_rewritten done sane sane is here' there' market.symm side.symm with
    kept | ⟨factor, n, sign, qty⟩
  · exact .inl kept
  refine .inr ⟨factor, ?_⟩
  have n0 : n ≤ 0 := sign.resolve_right taker
  have : n * (Audit.PARTS : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg n0 (Int.natCast_nonneg _)
  change (l'.qty.toNat : Int) = (l.qty.toNat * (sideFactor l (marketAt d.c l.market)).toNat / l.factor.toNat : Nat)
    + n * (Audit.PARTS : Int) at qty
  omega

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Unsigned."

end Percolator.Core.Proofs.Unsigned
