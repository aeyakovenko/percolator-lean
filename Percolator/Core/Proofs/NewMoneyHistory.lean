import Percolator.Core.Proofs.RowTables

/-!
# Never 7b and 7c: new money does not count

What every instruction does to a market's buffer and its new money is `Lend.NewMoves`. 7c reads it for one step. 7b
follows it over a history in which Solana's clock stays within an hour of where it started: what the market's money
exceeds its new money by never grows beyond what was in the buffer at the start.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.NewMoneyHistory
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.Never Percolator.Core.Proofs.Lend

/-- What one instruction does to a market that is still there. -/
theorem moves {dep : Deployment} {dex k : Pubkey} {c c' : Chain} {e : TxEntry} (next : Next dep dex c e c')
    (is : MarketOf c dep.progId dex k) (now : MarketOf c' dep.progId dex k) :
    NewMoves (marketAt c k) (marketAt c' k) (hourOf c) :=
  (Lend.step next is now).elim (fun h => h.2.2 now.2.1) fun h => h.2.1 now.2.1

/-- **Sentence 7c of the never page.** -/
theorem onlyMoneyThatLeavesStopsCounting : OnlyMoneyThatLeavesStopsCounting := by
  intro dep dex k c c' e next is now open_
  have moved := (moves next is now open_).2
  generalize marketAt c k = m at moved ⊢
  generalize marketAt c' k = m' at moved ⊢
  have rolled_less : (rolled m (hourOf c)).newMoney.toNat ≤ m.newMoney.toNat := by
    unfold rolled
    split
    · exact Nat.le_refl _
    split
    · change (if m.newNow ≤ m.newMoney then m.newNow else m.newMoney).toNat ≤ m.newMoney.toNat
      split
      · next less => exact UInt64.le_iff_toNat_le.mp less
      · exact Nat.le_refl _
    · exact Nat.zero_le _
  unfold counted inBuffer
  unfold Moves SameNew raw at moved
  rcases moved with ⟨⟨money, -, -⟩, same⟩ | ⟨⟨money, -, -⟩, same⟩ | ⟨amount, fits, more, money, -, -⟩ |
      ⟨amount, less, money, -, -⟩
  · rw [money]
    omega
  · rw [money]
    omega
  · omega
  · omega

/-! ### Over a history -/

/-- The buffer at the start, `I`, and its hour, `h`, bound what the market holds beyond its new money. -/
def Bound (I h : Nat) (m : Rec.Market) : Prop :=
  raw m ≤ most ∧ (m.newWindow.toNat < h → raw m ≤ I) ∧ (m.newWindow.toNat = h → raw m - m.newNow.toNat ≤ I) ∧
    raw m - m.newMoney.toNat ≤ I

/-- Moving the hour on, within an hour of the start, keeps the bound. -/
theorem bound_rolled {I h : Nat} {m : Rec.Market} {hour : UInt64} (was : Bound I h m) (low : h ≤ hour.toNat)
    (high : hour.toNat ≤ h + 1) : Bound I h (rolled m hour) ∧ h ≤ (rolled m hour).newWindow.toNat ∧
    raw (rolled m hour) = raw m := by
  obtain ⟨small, before, during, all⟩ := was
  unfold rolled
  split
  · next past =>
    have := UInt64.le_iff_toNat_le.mp past
    exact ⟨⟨small, before, during, all⟩, by omega, rfl⟩
  next past =>
  have later : m.newWindow.toNat < hour.toNat := by
    have := mt UInt64.le_iff_toNat_le.mpr past
    omega
  have same : raw m ≤ I → Bound I h { m with newMoney := 0, newNow := 0, newWindow := hour } := fun le =>
    ⟨small, fun _ => le, fun _ => Nat.le_trans (Nat.sub_le ..) le, Nat.le_trans (Nat.sub_le ..) le⟩
  split
  · next next_ =>
    have step : hour.toNat = m.newWindow.toNat + 1 := by
      have top : m.newWindow.toNat + 1 < 2 ^ 64 := by
        have := hour.toNat_lt
        omega
      rw [next_, UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt top]
    refine ⟨⟨small, fun (early : hour.toNat < h) => by omega, fun (at_ : hour.toNat = h) => ?_, ?_⟩, low, rfl⟩
    · have le := before (by omega)
      exact Nat.le_trans (Nat.sub_le ..) le
    · change raw m - (if m.newNow ≤ m.newMoney then m.newNow else m.newMoney).toNat ≤ I
      by_cases first : hour.toNat = h
      · exact Nat.le_trans (Nat.sub_le ..) (before (by omega))
      split
      · exact during (by omega)
      · exact all
  next other =>
    have le : raw m ≤ I := by
      by_cases early : m.newWindow.toNat < h
      · exact before early
      have top : m.newWindow.toNat + 1 < 2 ^ 64 := by
        have := hour.toNat_lt
        omega
      refine absurd (UInt64.toNat_inj.mp ?_) other
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt top]
      omega
    exact ⟨same le, low, rfl⟩

/-- One instruction, within an hour of the start, keeps the bound. -/
theorem bound_moves {I h : Nat} {m m' : Rec.Market} {hour : UInt64} (was : Bound I h m) (low : h ≤ hour.toNat)
    (high : hour.toNat ≤ h + 1) (moved : Moves m m' hour) : Bound I h m' := by
  obtain ⟨rolled_, late, money_⟩ := bound_rolled was low high
  rcases moved with ⟨⟨money, now, window⟩, same⟩ | ⟨⟨money, now, window⟩, same⟩ |
      ⟨amount, fits, more, money, now, window⟩ | ⟨amount, less, money, now, window⟩
  · obtain ⟨small, before, during, all⟩ := was
    unfold Bound
    rw [money, now, window, same]
    exact ⟨small, before, during, all⟩
  · obtain ⟨small, before, during, all⟩ := rolled_
    unfold Bound
    rw [money, now, window, same, ← money_]
    exact ⟨small, before, during, all⟩
  · obtain ⟨-, -, during, all⟩ := rolled_
    rw [money_] at during all
    refine ⟨by omega, fun early => ?_, fun at_ => ?_, by omega⟩
    · rw [window] at early
      omega
    · rw [window] at at_
      have := during at_
      omega
  · obtain ⟨small, -, during, all⟩ := rolled_
    rw [money_] at small during all
    refine ⟨by omega, fun early => ?_, fun at_ => ?_, by omega⟩
    · rw [window] at early
      omega
    · rw [window] at at_
      have := during at_
      omega

/-- What a history keeps of the market at `k`, that had the number `i` at the start. -/
private def Along (dep : Deployment) (dex k : Pubkey) (i : UInt64) (I h : Nat) (x : Chain) : Prop :=
  LiveDex x dep.progId dex ∧ i < (dexAt x dex).nextMarketId ∧
    (MarketOf x dep.progId dex k → i < (marketAt x k).marketId ∨
      ((marketAt x k).marketId = i ∧ ((marketAt x k).status ≠ STATUS_RESOLVED → Bound I h (marketAt x k))))

/-- A step after which the market at `k` is the same one, moved as `moved` says, or a newer one. -/
private theorem along_step {dep : Deployment} {dex k : Pubkey} {i : UInt64} {I h : Nat} {a b : Chain}
    (was : Along dep dex k i I h a) (step : Step dep.progId a b)
    (moved : MarketOf a dep.progId dex k → MarketOf b dep.progId dex k → (marketAt b k).status ≠ STATUS_RESOLVED →
      (marketAt a k).status ≠ STATUS_RESOLVED ∧ (Bound I h (marketAt a k) → Bound I h (marketAt b k))) :
    Along dep dex k i I h b := by
  obtain ⟨live, below, market⟩ := was
  obtain ⟨now, up⟩ := step.dexes dex live
  refine ⟨now, UInt64.lt_of_lt_of_le below up, fun is => ?_⟩
  rcases step.markets dex k is with ⟨before, rules⟩ | ⟨-, fresh, -⟩
  case inr => exact .inl (UInt64.lt_of_lt_of_le below fresh)
  have number := counters_number rules
  rcases market before with later | ⟨same, bound⟩
  · exact .inl (number ▸ later)
  · refine .inr ⟨number.trans same, fun open_ => ?_⟩
    obtain ⟨old, keeps⟩ := moved before is open_
    exact keeps (bound old)

private theorem hour_within {t u : UInt64} (low : t.toNat ≤ u.toNat) (high : u.toNat ≤ t.toNat + 3600) :
    (t / 3600).toNat ≤ (u / 3600).toNat ∧ (u / 3600).toNat ≤ (t / 3600).toNat + 1 := by
  simp only [UInt64.toNat_div, show (3600 : UInt64).toNat = 3600 from rfl]
  omega

/-- **Sentence 7b of the never page.** -/
theorem newMoneyDoesNotCount : NewMoneyDoesNotCount := by
  intro dep dex k c c' es reached is path now same open_
  have ours : dep.progId ≠ Pubkey.zero := reached.2.1
  by_cases full : inBuffer (marketAt c k) = most
  · exact full ▸ Nat.le_trans (Nat.sub_le ..) (Nat.min_le_right ..)
  have start : raw (marketAt c k) = inBuffer (marketAt c k) := by
    unfold inBuffer at full ⊢
    unfold raw
    omega
  have some_ : inBuffer (marketAt c k) ≤ most := Nat.min_le_right ..
  suffices Along dep dex k (marketAt c k).marketId (inBuffer (marketAt c k)) (hourOf c).toNat c' by
    rcases this.2.2 now with later | ⟨-, bound⟩
    · rw [same] at later
      exact absurd later (UInt64.lt_irrefl _)
    obtain ⟨-, -, -, all⟩ := bound open_
    unfold counted
    unfold raw at all
    have : inBuffer (marketAt c' k) ≤ (marketAt c' k).crossMarginBuffer.toNat + (marketAt c' k).crossMarginLent.toNat :=
      Nat.min_le_left ..
    omega
  have numbered := reached_numbered opsStep reached
  obtain ⟨live, below, -⟩ := numbered.markets dex k is
  have first : Along dep dex k (marketAt c k).marketId (inBuffer (marketAt c k)) (hourOf c).toNat c := by
    refine ⟨live, below, fun _ => .inr ⟨rfl, fun _ => ?_⟩⟩
    refine ⟨by omega, fun _ => by omega, fun _ => by omega, by omega⟩
  have walk : ∀ a es b, HistoryPath (fun a e b => EntryStep dep a e b ∧
        c.unixTimestamp.toNat ≤ a.unixTimestamp.toNat ∧ a.unixTimestamp.toNat ≤ c.unixTimestamp.toNat + 3600) a es b →
      Reached Percolator.Core.program dep a → Along dep dex k (marketAt c k).marketId (inBuffer (marketAt c k))
        (hourOf c).toNat a →
      Along dep dex k (marketAt c k).marketId (inBuffer (marketAt c k)) (hourOf c).toNat b := by
    intro a es b path
    induction path with
    | nil => exact fun _ was => was
    | @entry a m b e rest one _ ih =>
      intro here was
      obtain ⟨one, low, high⟩ := one
      have onward : Reached Percolator.Core.program dep m := by
        obtain ⟨entry, ne, c₀, history, fresh, before⟩ := here
        exact ⟨entry, ne, c₀, _, fresh, path_append before (.entry one (.nil _))⟩
      refine ih onward (along_step was ?_ ?_)
      · cases e with
        | ours metas sg data calls =>
          have all := reached_sane opsStep here
          exact (opsStep dep a m metas sg data calls here all.1 all.2 one).1
        | other p => exact other_step ours one
      intro before after open_
      obtain ⟨old, moved⟩ := moves ⟨here, was.1.1, one⟩ before after open_
      obtain ⟨early, late⟩ := hour_within low high
      exact ⟨old, fun bound => bound_moves bound early late moved⟩
    | @reap a b _ _ ih =>
      intro here was
      have onward : Reached Percolator.Core.program dep (reapZeroLamportAccounts a) := by
        obtain ⟨entry, ne, c₀, history, fresh, before⟩ := here
        exact ⟨entry, ne, c₀, _, fresh, path_append before (.reap (.nil _))⟩
      refine ih onward (along_step was (step_reap ours) fun before after open_ => ?_)
      have data : marketAt (reapZeroLamportAccounts a) k = marketAt a k :=
        congrArg Rec.Market.readBytes ((quiet_reap ours).data k before.1 after.1)
      rw [data] at open_ ⊢
      exact ⟨open_, id⟩
    | @time a m b _ slot accts _ ih =>
      intro here was
      have onward : Reached Percolator.Core.program dep m := by
        obtain ⟨entry, ne, c₀, history, fresh, before⟩ := here
        exact ⟨entry, ne, c₀, _, fresh, path_append before (.time slot accts (.nil _))⟩
      refine ih onward (along_step was (step_time accts) fun before after open_ => ?_)
      have data : marketAt m k = marketAt a k :=
        congrArg Rec.Market.readBytes ((quiet_time accts).data k before.1 after.1)
      rw [data] at open_ ⊢
      exact ⟨open_, id⟩
  exact walk c es c' path reached first

end Percolator.Core.Proofs.NewMoneyHistory

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.NewMoneyHistory."
