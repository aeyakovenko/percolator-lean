import Percolator.Core.Proofs.PortfolioAgain
import Percolator.Core.Proofs.PortfolioWorkable
import Percolator.Core.Proofs.StoryShown

/-!
# Two refreshes, one right after the other

`UpToDateMeansNothingToDo` is about something: anybody refreshes the portfolio of Ann, which has an open
position with a gain, and then again. The first refresh changes something, the second one succeeds too.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.StoryTwice

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.PortfolioText Percolator.Core.Proofs.Story

theorem same_acct {a b : ChainAcct} (same : a = b) : SameAcct a b := by
  subst same
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- If every emptied account was empty before, Solana removes none. -/
theorem none_removed {old new : Chain}
    (same : ∀ k a, new.accts k = some a → a.lamports = 0 → SameAcct (new.acctOrEmpty k) (old.acctOrEmpty k)) :
    removeEmptied old new = new := by
  have accts : (removeEmptied old new).accts = new.accts := by
    funext k
    unfold removeEmptied
    dsimp only
    split
    next a there =>
      rw [there]
      exact ite_eq_right fun both => both.2 (same k a there both.1)
    next nothing_ => exact nothing_.symm
  unfold removeEmptied at accts ⊢
  dsimp only at accts
  simp only [accts]

/-- The call behind a step of the history: it succeeds, and it leaves the next world. -/
theorem call_of {w w' : World} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {op : UInt8} {n : Nat}
    (step : Leads w metas sg ix w') (enough : n ≤ metas.length) (opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op) :
    ∃ cpi linked returns policy unlinked fits, let d : Attempt Percolator.Core.program op n :=
        ⟨chain w, Story.program, sg, ix, metas, cpi, linked, returns, enough, fits, opcode, policy, unlinked⟩
      d.ok ∧ d.committed = chain w' := by
  obtain ⟨calls, step⟩ := step
  generalize to : chain w' = c' at step
  cases step with
  | ours policy signed bounds unlinked done recorded accepted =>
    rename_i cpi linked returns post
    refine ⟨cpi, linked, returns, policy, unlinked, bounds, ?_⟩
    intro d
    refine ⟨⟨post, done, accepted⟩, ?_⟩
    unfold Attempt.committed
    rw [d.result_of_run done accepted]

theorem moved_sane : Sane (chain moved) Story.program dex :=
  (Proofs.Never.staysSane dep _ dex (reached (way_withMarket.trans way_moved)) (show DexOf _ _ _ by decide +kernel)).1

theorem fresh_sane : Sane (chain annFresh) Story.program dex ∧
    VaultCovers (chain annFresh) Story.program dex vault := by
  obtain ⟨sane, only⟩ := Proofs.Never.staysSane dep _ dex (reached (way_withMarket.trans way_annFresh))
    (show DexOf _ _ _ by decide +kernel)
  rw [show (dexAt (chain annFresh) dex).vaultPda = vault by decide +kernel] at only
  exact ⟨sane, (only (Percolator.Core.Proofs.HistoryMoneyAll.vaultIsOurs_of_only Percolator.Core.Proofs.Never.opsStep
    (reached (way_withMarket.trans way_annFresh)) (show DexOf _ _ _ by decide +kernel)
    (show (dexAt (chain annFresh) dex).vaultPda = vault by decide +kernel ▸ onlyItSigns.1))).2⟩

/-- Nothing has to be removed after a step whose changed accounts all have lamports. -/
theorem all_stay {w w' : World} {changed : List ChainAcct}
    (kept : ∀ a ∈ allAccounts w', a ∈ allAccounts w ∨ a ∈ changed) (alive : ∀ a ∈ changed, a.lamports ≠ 0) :
    removeEmptied (chain w) (chain w') = chain w' := by
  refine none_removed fun k a there empty_ => ?_
  by_cases in_ : k ∈ keys
  · obtain ⟨b, member, rfl⟩ := exists_of (w := w') in_
    have is : b = a := Option.some.inj ((accts_of member).symm.trans there)
    subst is
    rcases kept b member with before | new
    · exact same_acct ((holds member).trans (holds before).symm)
    · exact absurd empty_ (alive b new)
  · rw [nothing in_] at there
    cases there

theorem fresh_is : ({ Story.moved with market := annFresh.market, ann := annFresh.ann } : World) = annFresh := rfl

theorem fresh_stays : removeEmptied (chain moved) (chain annFresh) = chain annFresh := by
  have puts : Puts moved annFresh [annFresh.market.at_ market, annFresh.ann.at_ ann] := by
    rw [← fresh_is]
    exact put_annFresh _ _ _
  exact all_stay puts.1 (by decide +kernel)

def second : Call IxOp.refreshLeg :=
  call annFresh (refreshMetas .one) [] (settleData .refresh) (show 2 ≤ 3 by decide) ⟨show 0 < 1 by decide, rfl⟩
    (setup small_annFresh (show 3 ≤ MAX_TX_ACCOUNTS by decide) (show 1 ≤ _ by decide) (by decide +kernel))

theorem second_mine : second.mine = [annSettled] := annFresh_ann

theorem second_ok (up : UpToDate (chain annFresh) ann) : second.ok := by
  refine (Proofs.PortfolioWorkable.oneOfThemWorks second vault fresh_sane.1 fresh_sane.2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ (by decided) (fun m member => ?_)).1 rfl fun l member broke => ?_
  · rw [second_mine]
    exact List.Perm.of_eq (by decide +kernel)
  · exact List.pairwise_singleton _ _
  · obtain rfl := List.mem_singleton.mp (show m ∈ [_] from member)
    decided
  · have quiet := Proofs.PortfolioAgain.quiet (r := second) fresh_sane.1 (by decide +kernel) up member
    unfold Call.Broke Call.missing Call.debt at broke
    rw [quiet.loss, Nat.zero_sub, Nat.zero_sub] at broke
    exact Nat.lt_irrefl 0 broke

theorem twice : ∃ r s : Call IxOp.refreshLeg, r.Happened ∧ s.Happened ∧ s.pid = r.pid ∧
    s.portfolio.key = r.portfolio.key ∧ s.c = r.after ∧
    (r.after.acctOrEmpty r.portfolio.key).data ≠ (r.c.acctOrEmpty r.portfolio.key).data := by
  obtain ⟨cpi, linked, returns, policy, unlinked, fits, ok, to⟩ := call_of (op := IxOp.refreshLeg) (n := 2) to_annFresh
    (show 2 ≤ 3 by decide) ⟨show 0 < 1 by decide, rfl⟩
  let r : Call IxOp.refreshLeg := ⟨chain moved, Story.program, [], settleData .refresh, refreshMetas .one, cpi, linked,
    returns, show 2 ≤ 3 by decide, fits, ⟨show 0 < 1 by decide, rfl⟩, policy, unlinked⟩
  have after : r.after = chain annFresh :=
    (r.after_eq ok).trans ((congrArg (removeEmptied (chain moved)) to).trans fresh_stays)
  have happened : r.Happened := ⟨ok, moved_sane⟩
  have up := Proofs.PortfolioThen.upToDateAfterwards r (.inl rfl) happened
  rw [after] at up
  refine ⟨r, second, happened, ⟨second_ok up, fresh_sane.1⟩, rfl,
    (show second.portfolio.key = ann from rfl).trans (show r.portfolio.key = ann from rfl).symm, after.symm, ?_⟩
  rw [after]
  intro same
  have := congrArg (fun d => (Rec.Portfolio.readBytes d).capital) same
  revert this
  change (Rec.Portfolio.readBytes ((chain annFresh).acctOrEmpty ann).data).capital ≠
    (Rec.Portfolio.readBytes ((chain moved).acctOrEmpty ann).data).capital
  decide +kernel

end Percolator.Core.Proofs.StoryTwice

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.StoryTwice."
