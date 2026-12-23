import Percolator.Core.Proofs.NeverStep
import Percolator.Core.Proofs.PaySane

/-!
# The history step of the payments: ops 6, 8, 24 and 21

`Kept` speaks of the chain right after the instruction, where a token account that was emptied of lamports (wrapped SOL,
drained) still stands. A token account holds no record, so `Step` does not see whether it stays.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit.Never
open Percolator.Core.Audit (MarketOf PortfolioOf DexOf marketAt portfolioAt)

/-- A token account. -/
def Token (a : ChainAcct) : Prop := a.owner = splTokenProgId ∧ a.data.size = 165

private theorem token_no_record {c : Chain} {pid d k : Pubkey} (token : Token (c.acctOrEmpty k)) :
    ¬ LiveDex c pid k ∧ ¬ MarketOf c pid d k ∧ ¬ PortfolioOf c pid d k := by
  have sizes : Rec.Dex.size.toNat ≠ 165 ∧ Rec.Market.size.toNat ≠ 165 ∧ Rec.Portfolio.accountSize.toNat ≠ 165 := by
    decide
  exact ⟨fun is => sizes.1 (is.1.2.1.symm.trans token.2), fun is => sizes.2.1 (is.2.1.symm.trans token.2),
    fun is => sizes.2.2 (is.2.1.symm.trans token.2)⟩

/-- `Step` does not tell apart two chains that differ only in token accounts. -/
private theorem step_but_tokens {pid : Pubkey} {c a b : Chain} (step : Step pid c a)
    (near : ∀ k, b.acctOrEmpty k = a.acctOrEmpty k ∨
      Token (c.acctOrEmpty k) ∧ Token (a.acctOrEmpty k) ∧ Token (b.acctOrEmpty k)) : Step pid c b := by
  have live (d : Pubkey) (was : LiveDex c pid d) : b.acctOrEmpty d = a.acctOrEmpty d :=
    (near d).resolve_right fun tokens => (token_no_record (d := d) tokens.1).1 was
  refine ⟨fun d was => ?_, fun d k is => ?_, fun d k is => ?_, fun d is => ?_⟩
  · have now := step.dexes d was
    unfold LiveDex DexOf dexNow at now ⊢
    rw [live d was]
    exact now
  · have same := (near k).resolve_right fun tokens => (token_no_record (pid := pid) tokens.2.2).2.1 is
    have there : MarketOf a pid d k := by
      unfold MarketOf marketAt at is ⊢
      rwa [same] at is
    have read : marketNow b k = marketNow a k := by
      unfold marketNow
      rw [same]
    rw [read]
    refine (step.markets d k there).imp_right fun new => ⟨new.1, new.2.1, ?_⟩
    unfold dexNow at new ⊢
    rw [live d new.1]
    exact new.2.2
  · have same := (near k).resolve_right fun tokens => (token_no_record (pid := pid) tokens.2.2).2.2 is
    refine step.portfolios d k ?_
    unfold PortfolioOf portfolioAt at is ⊢
    rwa [same] at is
  · have same : b.acctOrEmpty d = a.acctOrEmpty d := (near d).resolve_right fun tokens =>
      absurd (is.2.1.symm.trans tokens.2.2.2) (by decide)
    have there : DexOf a pid d := by
      unfold DexOf at is ⊢
      rwa [same] at is
    have read : dexNow b d = dexNow a d := by
      unfold dexNow
      rw [same]
    rw [read, same]
    exact step.fresh d there

/-- `Kept` of the chain right after the instruction gives the step, if only token accounts were drained. -/
theorem step_of_committed {pid dex : Pubkey} {sg : List Pubkey} {c c' : Chain} (kept : Kept pid dex sg c c')
    (drained : ∀ k, (c'.acctOrEmpty k).lamports = 0 → SameAcct (c'.acctOrEmpty k) (c.acctOrEmpty k) ∨
      Token (c.acctOrEmpty k) ∧ Token (c'.acctOrEmpty k))
    (named : LiveDex c pid dex) : Step pid c c' := by
  -- the same chain with the drained token accounts as before
  let gone (k : Pubkey) : Prop := (c'.acctOrEmpty k).lamports = 0 ∧ ¬ SameAcct (c'.acctOrEmpty k) (c.acctOrEmpty k)
  let full : Chain := { c' with
    accts := fun k => if gone k then c.accts k else c'.accts k
    keysConsistent := fun k a found => by
      split at found
      · exact c.keysConsistent k a found
      · exact c'.keysConsistent k a found }
  have at_ (k : Pubkey) : full.acctOrEmpty k = if gone k then c.acctOrEmpty k else c'.acctOrEmpty k := by
    by_cases h : gone k <;> simp [Chain.acctOrEmpty, full, h]
  have keptFull : Kept pid dex sg c full := fun k => by
    rw [at_]
    split
    · exact .same rfl
    · exact kept k
  have settled (k : Pubkey) (empty : (full.acctOrEmpty k).lamports = 0) :
      SameAcct (full.acctOrEmpty k) (c.acctOrEmpty k) := by
    rw [at_] at empty ⊢
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rename_i stays
      rw [ite_eq_right stays] at empty
      exact Classical.byContradiction fun other => stays ⟨empty, other⟩
  have reaped (k : Pubkey) : (removeEmptied c full).acctOrEmpty k = full.acctOrEmpty k := by
    cases get : full.accts k with
    | none => simp [removeEmptied, Chain.acctOrEmpty, get]
    | some a =>
      have now : full.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, get]
      have stays : ¬ (a.lamports = 0 ∧ ¬ SameAcct (full.acctOrEmpty k) (c.acctOrEmpty k)) := fun h =>
        h.2 (settled k (now ▸ h.1))
      have same : (removeEmptied c full).accts k = some a := by
        simp only [removeEmptied, get, ite_eq_right stays]
      simp [Chain.acctOrEmpty, same, get]
  have step : Step pid c full :=
    step_of_kept (fun k => by rw [reaped]; exact keptFull k) (fun k empty => .inl (settled k empty)) named
  refine step_but_tokens step fun k => ?_
  by_cases out : gone k
  · have tokens := (drained k out.1).resolve_left out.2
    have back : full.acctOrEmpty k = c.acctOrEmpty k := by rw [at_, ite_eq_left out]
    exact .inr ⟨tokens.1, back ▸ tokens.1, tokens.2⟩
  · exact .inl (by rw [at_, ite_eq_right out])

/-- What a transfer leaves of its two token accounts. -/
private theorem transferred_tokens {c c' : Chain} {mint src dst auth : Pubkey} {amount : UInt64}
    (moved : Transferred c c' mint src dst auth amount) (k : Pubkey) (which : k = src ∨ k = dst) :
    Token (c.acctOrEmpty k) ∧ Token (c'.acctOrEmpty k) := by
  rcases which with rfl | rfl
  · have same := moved.sourceBytes
    exact ⟨⟨moved.source.1, moved.source.2.1⟩, same.1.trans moved.source.1, same.2.1.trans moved.source.2.1⟩
  · have same := moved.destinationBytes
    exact ⟨⟨moved.destination.1, moved.destination.2.1⟩, same.1.trans moved.destination.1,
      same.2.1.trans moved.destination.2.1⟩

/-- A call that writes one record and moves tokens drains only token accounts. -/
private theorem drained_of {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    {mint src dst auth record : Pubkey} {amount : UInt64} {keys : List Pubkey} (only : d.OnlyChanges keys)
    (listed : ∀ k ∈ keys, k = record ∨ k = src ∨ k = dst)
    (held : (d.after.acctOrEmpty record).lamports ≠ 0)
    (moved : Transferred d.c d.committed mint src dst auth amount) (k : Pubkey)
    (empty : (d.committed.acctOrEmpty k).lamports = 0) :
    SameAcct (d.committed.acctOrEmpty k) (d.c.acctOrEmpty k) ∨
      Token (d.c.acctOrEmpty k) ∧ Token (d.committed.acctOrEmpty k) := by
  by_cases written : k = record
  · subst written
    rw [← d.after_survivor ok held] at empty
    exact absurd empty held
  by_cases token : k = src ∨ k = dst
  · exact .inr (transferred_tokens moved k token)
  · rw [only k fun inside => (listed k inside).elim written token]
    exact .inl ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Ops 6, 8 and 24. -/
private theorem payIn_step (kind : Audit.PayIn.Goal) (d : Audit.PayIn.Call kind) (ok : d.ok)
    (numbered : Numbered d.c d.pid) : Step d.pid d.c d.committed := by
  have allowed := Audit.PayIn.onlyIf.1 kind d ok
  obtain ⟨-, -, -, -, -, -, -, takes, -⟩ := allowed
  have named : LiveDex d.c d.pid d.dex.key := by
    cases kind with
    | portfolio => exact numbered.portfolios _ d.goal.key ⟨takes.1.2.1, takes.1.2.2.1, takes.1.2.2.2, takes.2⟩
    | insurance | buffer =>
      exact (numbered.markets _ d.goal.key ⟨takes.1.2.1, takes.1.2.2.1, takes.1.2.2.2, takes.2.1⟩).1
  obtain ⟨-, -, after, -⟩ := Audit.PayIn.goalGetsIt kind d ok
  obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind d ok
  obtain ⟨-, -, -, moved⟩ := Audit.PayIn.tokensArrive kind d ok
  exact step_of_committed (payIn_kept d ok)
    (drained_of (record := d.goal.key) d ok only (by simp) (by cases kind <;> exact after.1.1) moved) named

/-- A token account before and after a transfer. -/
private theorem transfer_tokens {c c' : Chain} {mint src dst auth k : Pubkey} {amount : UInt64}
    (moved : Transferred c c' mint src dst auth amount) (which : k = src ∨ k = dst) :
    (c.acctOrEmpty k).data.size = 165 ∧ (c'.acctOrEmpty k).data.size = 165 := by
  rcases which with rfl | rfl
  · exact ⟨moved.source.2.1, moved.sourceBytes.2.1.trans moved.source.2.1⟩
  · exact ⟨moved.destination.2.1, moved.destinationBytes.2.1.trans moved.destination.2.1⟩

private theorem payIn_sane (kind : Audit.PayIn.Goal) (d : Audit.PayIn.Call kind) (ok : d.ok) (dex : Pubkey)
    (sane : Percolator.Core.Audit.Positions.Sane d.c d.pid dex) :
    Percolator.Core.Audit.Positions.Sane d.committed d.pid dex := by
  obtain ⟨got, data, after, legs⟩ := Audit.PayIn.goalGetsIt kind d ok
  obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind d ok
  obtain ⟨-, -, -, moved⟩ := Audit.PayIn.tokensArrive kind d ok
  have allowed := Audit.PayIn.onlyIf.1 kind d ok
  obtain ⟨-, -, -, -, -, -, -, takes, -⟩ := allowed
  refine sane_money sane fun k => ?_
  by_cases goal : k = d.goal.key
  · subst goal
    have new : d.committed.acctOrEmpty d.goal.key = d.goal.new :=
      (d.after_survivor ok (show (d.after.acctOrEmpty d.goal.key).lamports ≠ 0 by cases kind <;> exact after.1.1)).symm
    have old : d.c.acctOrEmpty d.goal.key = d.goal.old := rfl
    have size : d.goal.new.data.size = d.goal.old.data.size := data.2.2
    have owner : d.goal.new.owner = d.goal.old.owner := by rw [data.2.1]
    have lamports : d.goal.new.lamports = d.goal.old.lamports := by rw [data.2.1]
    refine .inl ⟨by rw [new, old, owner], by rw [new, old, lamports], by rw [new, old, size], ?_, ?_, ?_⟩
    · rw [new, old]
      cases kind <;> exact after.1.2.2.2.trans takes.1.2.2.2.symm
    · intro is
      rw [old] at is
      unfold Audit.marketAt
      rw [new, old]
      cases kind with
      | portfolio => exact absurd (is.symm.trans takes.1.2.2.1) (by decide)
      | insurance => exact ⟨_, _, _, got⟩
      | buffer => exact ⟨_, _, _, got⟩
    · intro is
      rw [old] at is
      unfold Audit.portfolioAt
      rw [new, old]
      cases kind with
      | portfolio => exact ⟨⟨_, got⟩, fun j hj => legs rfl j hj⟩
      | insurance => exact absurd (is.symm.trans takes.1.2.2.1) (by decide)
      | buffer => exact absurd (is.symm.trans takes.1.2.2.1) (by decide)
  by_cases source : k = d.source.key
  · exact .inr (transfer_tokens moved (.inl source))
  by_cases vault : k = d.vault.key
  · exact .inr (transfer_tokens moved (.inr vault))
  exact .inl (money_same (only k (by simp [goal, source, vault])))

private theorem claimReward_sane (d : Audit.ClaimReward.Call) (ok : d.ok) (dex : Pubkey)
    (sane : Percolator.Core.Audit.Positions.Sane d.c d.pid dex) :
    Percolator.Core.Audit.Positions.Sane d.committed d.pid dex := by
  obtain ⟨money, data, after⟩ := Audit.ClaimReward.onlyTheRewardPays d ok
  obtain ⟨only, -⟩ := Audit.ClaimReward.nothingElseChanges d ok
  have moved := (Audit.ClaimReward.tokensArrive d ok).2.2
  have allowed := Audit.ClaimReward.onlyIf.1 d ok
  obtain ⟨-, -, -, -, -, -, -, isMkt, -⟩ := allowed
  refine sane_money sane fun k => ?_
  by_cases mkt : k = d.mkt.key
  · subst mkt
    have new : d.committed.acctOrEmpty d.mkt.key = d.mkt.new := (d.after_survivor ok after.1).symm
    have old : d.c.acctOrEmpty d.mkt.key = d.mkt.old := rfl
    have owner : d.mkt.new.owner = d.mkt.old.owner := by rw [data.2.1]
    have lamports : d.mkt.new.lamports = d.mkt.old.lamports := by rw [data.2.1]
    refine .inl ⟨by rw [new, old, owner], by rw [new, old, lamports], by rw [new, old, data.2.2],
      by rw [new, old]; exact after.2.2.2.trans isMkt.2.2.2.symm, fun _ => ?_, fun is => ?_⟩
    · unfold Audit.marketAt
      rw [new, old]
      exact ⟨_, _, _, money⟩
    rw [old] at is
    exact absurd (is.symm.trans isMkt.2.2.1) (by decide)
  by_cases vault : k = d.vault.key
  · exact .inr (transfer_tokens moved (.inl vault))
  by_cases dest : k = d.dest.key
  · exact .inr (transfer_tokens moved (.inr dest))
  exact .inl (money_same (only k (by simp [mkt, vault, dest])))

private theorem claimReward_step (d : Audit.ClaimReward.Call) (ok : d.ok) (numbered : Numbered d.c d.pid) :
    Step d.pid d.c d.committed := by
  have allowed := Audit.ClaimReward.onlyIf.1 d ok
  obtain ⟨-, -, -, -, -, -, -, isMkt, mine, -⟩ := allowed
  have named : LiveDex d.c d.pid d.dex.key :=
    (numbered.markets _ d.mkt.key ⟨isMkt.2.1, isMkt.2.2.1, isMkt.2.2.2, mine⟩).1
  obtain ⟨-, -, after⟩ := Audit.ClaimReward.onlyTheRewardPays d ok
  obtain ⟨only, -⟩ := Audit.ClaimReward.nothingElseChanges d ok
  exact step_of_committed (claimReward_kept d ok)
    (drained_of (record := d.mkt.key) d ok only (by simp) after.1 (Audit.ClaimReward.tokensArrive d ok).2.2) named

theorem saneOpStep_depositCollateral : SaneOpStep IxOp.depositCollateral :=
  saneOpStep_of_handler (routes (by simp [rows] : (IxOp.depositCollateral, Impl.Deposit.collateralEntry) ∈ rows))
    fun _ run ran _ _ numbered sane => by
      let d : Audit.PayIn.Call .portfolio :=
        { run with enough := Nat.le_of_eq (Audit.PayIn.onlyIf.2 .portfolio run ran).symm }
      exact ⟨payIn_step .portfolio d ran numbered, fun dex => payIn_sane .portfolio d ran dex (sane dex)⟩

theorem saneOpStep_depositInsurance : SaneOpStep IxOp.depositInsurance :=
  saneOpStep_of_handler (routes (by simp [rows] : (IxOp.depositInsurance, Impl.Deposit.insuranceEntry) ∈ rows))
    fun _ run ran _ _ numbered sane => by
      let d : Audit.PayIn.Call .insurance :=
        { run with enough := Nat.le_of_eq (Audit.PayIn.onlyIf.2 .insurance run ran).symm }
      exact ⟨payIn_step .insurance d ran numbered, fun dex => payIn_sane .insurance d ran dex (sane dex)⟩

theorem saneOpStep_depositBuffer : SaneOpStep IxOp.depositBuffer :=
  saneOpStep_of_handler (routes (by simp [rows] : (IxOp.depositBuffer, Impl.Deposit.bufferEntry) ∈ rows))
    fun _ run ran _ _ numbered sane => by
      let d : Audit.PayIn.Call .buffer :=
        { run with enough := Nat.le_of_eq (Audit.PayIn.onlyIf.2 .buffer run ran).symm }
      exact ⟨payIn_step .buffer d ran numbered, fun dex => payIn_sane .buffer d ran dex (sane dex)⟩

theorem saneOpStep_claimReward : SaneOpStep IxOp.claimReward :=
  saneOpStep_of_handler (routes (by simp [rows] : (IxOp.claimReward, Impl.ClaimReward.claimEntry) ∈ rows))
    fun _ run ran _ _ numbered sane => by
      let d : Audit.ClaimReward.Call :=
        { run with enough := Nat.le_of_eq (Audit.ClaimReward.onlyIf.2 run ran).symm }
      exact ⟨claimReward_step d ran numbered, fun dex => claimReward_sane d ran dex (sane dex)⟩

end Percolator.Core.Proofs.Never
