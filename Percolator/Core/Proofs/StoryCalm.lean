import Percolator.Core.Proofs.StoryBothWays
import Percolator.Core.Proofs.RowTables

/-!
# The history up to `apart` never cuts a side

`StoryPath.Way` asks before each step that every loss still fits. The same steps again, which also shows that no market
had a bankruptcy on the way: nothing was won by rounding there.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.StoryBothWays

/-- Neither market has had a side cut. -/
def Quiet (c : Chain) : Prop :=
  (MarketOf c program dex market → Uncut (marketAt c market)) ∧
  (MarketOf c program dex second → Uncut (marketAt c second))

macro "quiet_market" : tactic => `(tactic| first
  | exact fun _ => by decide +kernel
  | exact fun is => absurd is (by unfold MarketOf; decide +kernel))

macro "quiet_stage" : tactic => `(tactic| exact ⟨by quiet_market, by quiet_market⟩)

/-- `Way`, without a cut after any step. -/
def Calm (w w' : World) : Prop :=
  ∃ es, HistoryPath (fun a e b => Good a e b ∧ Quiet b) (chain w) es (chain w')

variable {a b c : World}

theorem Calm.trans (first : Calm a b) (then_ : Calm b c) : Calm a c :=
  let ⟨_, h⟩ := first
  let ⟨_, k⟩ := then_
  ⟨_, path_append h k⟩

theorem Calm.step {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} (rest : Calm a b)
    (fit : Fits (chain b)) (step : Leads b metas sg ix c) (quiet : Quiet (chain c) := by quiet_stage) : Calm a c :=
  let ⟨_, is⟩ := step
  rest.trans ⟨_, .entry ⟨⟨fit, is⟩, quiet⟩ (.nil _)⟩

theorem Calm.by_ {p : Pubkey} (rest : Calm a b) (fit : Fits (chain b))
    (step : EntryStep dep (chain b) (.other p) (chain c)) (quiet : Quiet (chain c) := by quiet_stage) : Calm a c :=
  rest.trans ⟨_, .entry ⟨⟨fit, step⟩, quiet⟩ (.nil _)⟩

theorem Calm.wait (rest : Calm a b) (slot : b.slot.toNat ≤ c.slot.toNat) (same : allAccounts c = allAccounts b) :
    Calm a c := by
  have accts : (chain c).accts = (chain b).accts := by
    unfold chain WitnessAuto.mkChain
    rw [same]
  exact rest.trans ⟨_, .time (c' := chain c) slot accts (.nil _)⟩

theorem calm_blank : Calm nothingYet blank :=
  ⟨_, .entry ⟨⟨fits_empty (by decide +kernel) (free_all free_nothing free_nothing free_nothing), given⟩,
    by quiet_stage⟩ (.nil _)⟩
theorem calm_withDex : Calm nothingYet withDex :=
  calm_blank.step (fits_empty (by decide +kernel) (free_all free_blank free_blank free_blank)) to_withDex
theorem calm_withBoth : Calm nothingYet withBoth :=
  calm_withDex.step (fits_empty (by decide +kernel) (free_all free_blank free_blank free_blank)) to_withBoth
theorem calm_withMarket : Calm nothingYet withMarket :=
  calm_withBoth.step (fits_empty (by decide +kernel) (free_all free_blank free_blank free_blank)) to_withMarket
theorem calm_withAnn : Calm withMarket withAnn :=
  Calm.step ⟨_, .nil _⟩ (fits_empty (by decide +kernel) (free_all free_blank free_blank free_blank)) to_withAnn
theorem calm_withBob : Calm withMarket withBob :=
  calm_withAnn.step (fits_empty (by decide +kernel) (free_all free_ann free_blank free_blank)) to_withBob
theorem calm_withCleo : Calm withMarket withCleo :=
  calm_withBob.step (fits_empty (by decide +kernel) (free_all free_ann free_bob free_blank)) to_withCleo
theorem calm_annPaid : Calm withMarket annPaid :=
  calm_withCleo.step (fits_empty (by decide +kernel) (free_all free_ann free_bob free_cleo)) to_annPaid
theorem calm_bobPaid : Calm withMarket bobPaid :=
  calm_annPaid.step (fits_empty (by decide +kernel) (free_all free_annPaid free_bob free_cleo)) to_bobPaid
theorem calm_cleoPaid : Calm withMarket cleoPaid :=
  calm_bobPaid.step (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleo)) to_cleoPaid
theorem calm_receiptsBlank : Calm withMarket receiptsBlank :=
  calm_cleoPaid.by_ (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid))
    (to_receiptsBlank dep (by decide))
theorem calm_crossMarginBufferMarked : Calm withMarket crossMarginBufferMarked :=
  calm_receiptsBlank.by_ (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid))
    to_crossMarginBufferMarked
theorem calm_crossMarginBufferMade : Calm withMarket crossMarginBufferMade :=
  calm_crossMarginBufferMarked.by_ (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid))
    to_crossMarginBufferMade
theorem calm_bankruptcyBufferMarked : Calm withMarket bankruptcyBufferMarked :=
  calm_crossMarginBufferMade.by_ (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid))
    to_bankruptcyBufferMarked
theorem calm_bankruptcyBufferMade : Calm withMarket bankruptcyBufferMade :=
  calm_bankruptcyBufferMarked.by_ (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid))
    to_bankruptcyBufferMade
theorem calm_crossMarginBufferShared : Calm withMarket crossMarginBufferShared :=
  calm_bankruptcyBufferMade.by_ (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid))
    to_crossMarginBufferShared
theorem calm_crossMarginBacked : Calm withMarket crossMarginBacked :=
  calm_crossMarginBufferShared.step (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid))
    to_crossMarginBacked
theorem calm_bankruptcyBufferShared : Calm withMarket bankruptcyBufferShared :=
  calm_crossMarginBacked.by_ (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid))
    to_bankruptcyBufferShared
theorem calm_bankruptcyBacked : Calm withMarket bankruptcyBacked :=
  calm_bankruptcyBufferShared.step (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid))
    to_bankruptcyBacked
theorem calm_nextSlot : Calm withMarket nextSlot := calm_bankruptcyBacked.wait (by decide) rfl
theorem calm_priced : Calm withMarket priced :=
  calm_nextSlot.step (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid)) to_priced
theorem calm_traded : Calm withMarket traded :=
  calm_priced.step (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid)) to_traded
theorem calm_later : Calm withMarket later := calm_traded.wait (by decide) rfl
theorem calm_moved : Calm withMarket moved := calm_later.step fits_later to_moved
theorem calm_annFresh : Calm withMarket annFresh := calm_moved.step fits_moved to_annFresh
theorem calm_afterAnn : Calm withMarket afterAnn := calm_annFresh.wait (by decide) rfl
theorem calm_higher : Calm withMarket higher := calm_afterAnn.step fits_afterAnn to_higher
theorem calm_bobFresh : Calm withMarket bobFresh := calm_higher.step fits_higher to_bobFresh
theorem calm_annAgain : Calm withMarket annAgain := calm_bobFresh.step fits_bobFresh to_annAgain
theorem calm_taken : Calm withMarket taken := calm_annAgain.step fits_annAgain to_taken
theorem calm_helped : Calm withMarket helped := calm_taken.step fits_taken to_helped
theorem calm_annOut : Calm withMarket annOut := calm_helped.step fits_helped (to_annOut sane_helped)
theorem calm_withSecond : Calm withMarket withSecond := calm_annOut.step fits_annOut to_withSecond
theorem calm_soon : Calm withMarket soon := calm_withSecond.wait (by decide) rfl
theorem calm_bothPriced : Calm withMarket bothPriced :=
  calm_soon.step (fits_as_out (by decide +kernel) rfl rfl rfl rfl) to_bothPriced
theorem calm_crossed : Calm withMarket crossed :=
  calm_bothPriced.step (fits_as_out (by decide +kernel) rfl rfl rfl rfl) to_crossed
theorem calm_idle : Calm withMarket idle := calm_crossed.wait (by decide) rfl
theorem calm_risen : Calm withMarket risen := calm_idle.step fits_idle to_risen
theorem calm_apart : Calm withMarket apart :=
  calm_risen.step (fits_of (by decide +kernel) risen_market _ (last_positions rfl rfl rfl) (by each)) to_apart

theorem counted_calm {k : Pubkey} (is : k = market ∨ k = second) (fit : ∀ a, Fits a → LossesFit a program dex k)
    {c c' : Chain} {es : List TxEntry} (path : HistoryPath (fun a e b => Good a e b ∧ Quiet b) c es c') :
    ∀ w, ∃ w', Headline.CountedHistory dep dex k [ann, bob, cleo] c w false es c' w' false := by
  induction path with
  | nil c => exact fun w => ⟨w, .nil c w false⟩
  | @entry c b _ e _ good _ ih =>
    intro w
    have calm : (if MarketOf b dep.progId dex k then false || !decide (Uncut (marketAt b k)) else false) = false := by
      split
      · rename_i market_
        have uncut : Uncut (marketAt b k) := by
          rcases is with rfl | rfl
          · exact good.2.1 market_
          · exact good.2.2 market_
        rw [decide_eq_true uncut]
        rfl
      · rfl
    obtain ⟨won, rest⟩ := ih (if MarketOf b dep.progId dex k then w + (if UpdatesPrice k e then
      ([ann, bob, cleo].map (unrounded b dep.progId dex k)).sum -
        ([ann, bob, cleo].map (unrounded c dep.progId dex k)).sum else 0) else 0)
    exact ⟨won, .entry (fit _ good.1.1) good.1.2 (fun p is_ _ => good.1.1.2.2 p is_) (by rw [calm]; exact rest)⟩
  | reap _ ih =>
    intro w
    obtain ⟨_, rest⟩ := ih w
    exact ⟨_, .reap rest⟩
  | time slot accts _ ih =>
    intro w
    obtain ⟨_, rest⟩ := ih w
    exact ⟨_, .time slot accts rest⟩

/-- Nothing was won by rounding in either market. -/
theorem nothing_won {w : World} (way : Calm nothingYet w) {k : Pubkey} (is : k = market ∨ k = second) :
    Headline.History dep dex k (chain w) 0 false := by
  obtain ⟨_, path⟩ := way
  have fit : ∀ a, Fits a → LossesFit a program dex k := fun _ good => by
    rcases is with rfl | rfl
    · exact good.1
    · exact good.2.1
  obtain ⟨won, rest⟩ := counted_calm is fit path 0
  have history : Headline.History dep dex k (chain w) won false :=
    ⟨rfl, show program ≠ systemProgId by decide, _, _, _, (by decide +kernel : [ann, bob, cleo].Nodup), starts_new,
      rest⟩
  rwa [Proofs.Lent.nothingWonWithoutABankruptcy dep dex k (chain w) won history] at history

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story.nothing_won"
