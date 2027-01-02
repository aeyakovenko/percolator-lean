import Percolator.Core.Proofs.WithdrawExample
import Percolator.Core.Proofs.HistoryOps

/-!
The last sentence of the page of Op 7, which needs what holds in every history, and with it all of its promises.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Withdraw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Withdraw

private theorem margins_le (im : Rec.Leg → Nat) (place : Nat → Rec.Leg) : ∀ js : List Nat,
    (∀ l ∈ js.map place, l.active ≠ 0 → l.side ≠ SIDE_FLAT → im l = l.cachedIm.toNat) →
    ((((js.map place).filter (·.active ≠ 0)).filter (·.side ≠ SIDE_FLAT)).map im).sum ≤
      (js.map fun j => if (place j).active = 0 then 0 else (place j).cachedIm.toNat).sum
  | [], _ => Nat.le_refl 0
  | j :: js, eq => by
    have rest := margins_le im place js fun l mem => eq l (List.mem_cons_of_mem _ mem)
    rw [List.map_cons, List.map_cons, List.sum_cons]
    by_cases active : (place j).active = 0
    · rw [List.filter_cons_of_neg (by simpa using active), ite_eq_left active]
      omega
    rw [List.filter_cons_of_pos (by simpa using active), ite_eq_right active]
    by_cases flat : (place j).side = SIDE_FLAT
    · rw [List.filter_cons_of_neg (by simpa using flat)]
      omega
    rw [List.filter_cons_of_pos (by simpa using flat), List.map_cons, List.sum_cons,
      eq (place j) List.mem_cons_self active flat]
    omega

/-- The margins that the open positions need are at most the sum of the margins stored in them. -/
private theorem margins_stored (im : Rec.Leg → Nat) (data : ByteArray)
    (eq : ∀ l ∈ ((List.range 8).map (positionIn data)).filter (·.active ≠ 0), l.side ≠ SIDE_FLAT →
      im l = l.cachedIm.toNat) :
    (((((List.range 8).map (positionIn data)).filter (·.active ≠ 0)).filter (·.side ≠ SIDE_FLAT)).map im).sum ≤
      sumOf Rec.Leg.cachedIm data :=
  margins_le im (positionIn data) (List.range 8) fun l mem active =>
    eq l (List.mem_filter.mpr ⟨mem, decide_eq_true active⟩)

private theorem untouched {old new : Chain} {k : Pubkey} (same : new.acctOrEmpty k = old.acctOrEmpty k) :
    (removeEmptied old new).acctOrEmpty k = old.acctOrEmpty k := by
  refine Eq.trans ?_ same
  cases get : new.accts k with
  | none => simp only [Chain.acctOrEmpty, removeEmptied, get]
  | some a =>
    have here : new.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
    have kept : ¬ (a.lamports = 0 ∧ ¬ SameAcct (new.acctOrEmpty k) (old.acctOrEmpty k)) := by
      rintro ⟨-, changed⟩
      rw [same] at changed
      exact changed ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp only [Chain.acctOrEmpty, removeEmptied, get] at kept ⊢
    rw [ite_eq_right kept]

/-- **Sentence 7:** what stays covers the initial margin of the open positions. -/
theorem leavesTheInitialMargin : LeavesTheInitialMargin := by
  intro dep d reached pid ok
  have basic := basic_of_ok d ok
  obtain ⟨-, -, -, -, -, dexRecord, pflRecord, dexIs, -⟩ := basic
  have dex : DexOf d.c d.pid d.dex.key := ⟨dexRecord.2.1, dexRecord.2.2.1, dexRecord.2.2.2⟩
  have mine : PortfolioOf d.c d.pid d.dex.key d.pfl.key := ⟨pflRecord.2.1, pflRecord.2.2.1, pflRecord.2.2.2, dexIs⟩
  have sane : Sane d.c d.pid d.dex.key := by
    have := (Percolator.Core.Proofs.Never.staysSane dep d.c d.dex.key reached (pid ▸ dex)).1
    rwa [← pid] at this
  obtain ⟨-, covers, settled, -, -⟩ := allowed_of_ok d (dexIs ▸ sane) ok
  have places := (sane.2.1 d.pfl.key mine).2.2.2
  have sums : SumsExact d.pfl.old.data := (sane.2.1 d.pfl.key mine).1
  obtain ⟨paid, -, legs, -⟩ := yourFreeMoneyPays d ok
  have only := (nothingElseChanges d ok).1
  -- neither the portfolio nor any market of its positions moved
  have same : positions d.after d.pfl.key = positions d.c d.pfl.key := by
    unfold positions
    refine congrArg _ (List.map_congr_left fun j mem => ?_)
    exact legs j (List.mem_range.mp mem)
  have markets : ∀ l ∈ positions d.c d.pfl.key, marketAt d.after l.market = marketAt d.c l.market := by
    intro l mem
    have isMarket := (places l mem).1
    have p := did ok
    have away : l.market ∉ [d.pfl.key, d.dest.key, d.vault.key] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨fun is => ?_, fun is => ?_, fun is => ?_⟩
      · have size := isMarket.2.1
        rw [is, mine.2.1] at size
        exact absurd size (by decide)
      · exact (Did.noRecord p ok (.inl is)).1.1 isMarket
      · exact (Did.noRecord p ok (.inr is)).1.1 isMarket
    unfold marketAt
    rw [d.after_eq ok, untouched (only l.market away)]
  have margins : TradeText.initialMargins d.after d.pfl.key = TradeText.initialMargins d.c d.pfl.key := by
    unfold TradeText.initialMargins
    rw [same]
    refine congrArg List.sum (List.map_congr_left fun l mem => ?_)
    rw [markets l (List.mem_filter.mp mem).1]
  have total : TradeText.initialMargins d.c d.pfl.key ≤ d.pfl.before.totalIm.toNat := by
    have exact_ : d.pfl.before.totalIm.toNat = sumOf Rec.Leg.cachedIm d.pfl.old.data := sums.2.2.1
    rw [exact_]
    exact margins_stored (fun l => im l (marketAt d.c l.market)) (d.c.acctOrEmpty d.pfl.key).data
      fun l mem flat => ((settled l mem flat).2.2).symm
  rw [margins, paid]
  refine Nat.le_trans total (Nat.le_trans covers ?_)
  have enough : d.amount ≤ d.pfl.before.capital := by
    have basic := basic_of_ok d ok
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, enough, -⟩ := basic
    exact enough
  show d.stays ≤ (d.pfl.before.capital - d.amount).toNat + d.pfl.before.totalLockedMm.toNat
  rw [UInt64.toNat_sub_of_le _ _ enough]
  exact Nat.le_refl _

theorem promises : Promises :=
  ⟨⟨allowed_of_ok, atLeast⟩, works, worksWithoutPositions, yourFreeMoneyPays, tokensArrive, nothingElseChanges,
    leavesTheInitialMargin, examples⟩

end Percolator.Core.Proofs.Withdraw
