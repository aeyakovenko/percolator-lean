import Percolator.Core.Audit.Resolved
import Percolator.Core.Proofs.PortfolioAfter

/-!
# Refresh and mode 0 keep resolved markets resolved and flat positions unlocked

Both facts need `Sane` before the call: a position in a resolved market is flat, and a flat position has no units.
Otherwise settling could book a new gain in a resolved market.
-/
set_option autoImplicit false
namespace Percolator.Core.Proofs.PortfolioKeeps
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit (positionIn)
open Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio
open Percolator.Core.Proofs.Portfolio Percolator.Core.Proofs.PortfolioAttempt Percolator.Core.Proofs.PortfolioBooked
open Percolator.Core.Proofs.PortfolioLegs Percolator.Core.Proofs.PortfolioTable Percolator.Core.Proofs.PortfolioAfter
open Percolator.Core.Proofs.PortfolioMarkets
open Percolator.Core.Impl.PortfolioWalk (walk Seen Place Written refresh closeBroken pay payOrClose)

/-! ### A flat position -/

theorem flat_amounts {l : Rec.Leg} {m : Rec.Market} {slot : UInt64} (flat : l.side = SIDE_FLAT) :
    gainOf (positionOf l m slot) = l.posPnl.toNat ∧ lossOf (positionOf l m slot) = 0 := by
  unfold gainOf lossOf gain loss
  rw [booked_same, ite_eq_left flat]
  change ((l.posPnl.toNat : Int) + 0).toNat = _ ∧ (-((l.posPnl.toNat : Int) + 0)).toNat = 0
  omega

/-- In a resolved market nothing is booked or paid for a flat position. -/
theorem resolved_owed {l : Rec.Leg} {m : Rec.Market} {slot : UInt64} {q : Position} {paidIn lock : Nat}
    (flat : l.side = SIDE_FLAT) (resolved : m.status = STATUS_RESOLVED)
    (b : BookedTo (positionOf l m slot) q paidIn lock) : q.pool.owed = m.totalPosPnl := by
  have none : paidOf (positionOf l m slot) = 0 := by
    unfold paidOf
    refine ite_eq_right fun h => ?_
    have active : (m.status == STATUS_ACTIVE) = true := h.1
    rw [resolved] at active
    exact absurd active (by decide)
  have owed := b.owed
  rw [none, (flat_amounts flat).1] at owed
  refine UInt64.toNat_inj.mp ?_
  change q.pool.owed.toNat + l.posPnl.toNat + 0 = m.totalPosPnl.toNat + l.posPnl.toNat at owed
  omega

/-- A flat position owes nothing, so no part of a debt is missing. -/
theorem flat_missing {l : Rec.Leg} {m : Rec.Market} {slot : UInt64} (flat : l.side = SIDE_FLAT) {free : UInt64}
    {ps : List Position} {i : Nat} {hi : i < ps.length} (here : ps[i] = positionOf l m slot) :
    missingOf free ps i hi = 0 := by
  have none : debtOf ps[i] = 0 := by
    unfold debtOf
    rw [here, (flat_amounts flat).2, Nat.zero_sub]
  unfold missingOf
  omega

theorem not_broke {q q' : Position} (h : (Portfolio.closeIfBroke q).eval = .ok q') (paid : q.debt = 0) : q' = q := by
  unfold Portfolio.closeIfBroke at h
  rw [paid] at h
  exact (Except.ok.inj h).symm

theorem flat_need {l : Rec.Leg} {m : Rec.Market} {slot : UInt64} (empty : l.rawBasis = 0) :
    needOf (positionOf l m slot) = 0 := by
  unfold needOf Proofs.Settle.marginNat
  exact ite_eq_left empty

variable {entry : Ptr → SolanaM Unit} {op : UInt8}

/-! ### The whole call with its positions -/

theorem refresh_did (wf : refresh.WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling (refresh.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls) (ok : d.ok)
    (sane : Sane d.c d.pid (d.key 0)) : ∃ s1 s2 settled u r after,
      Did pay (refresh.decide 0) refresh.step.accWords Scalar.pure (fun _ => false) d s1 s2 settled u r after ∧
      (refreshAll (portfolioAt d.c (d.key 1)).capital (mine d)).eval =
        .ok ((portfolioAt d.after (d.key 1)).capital, r) := by
  obtain ⟨s1, s2, settled, u, r, after, h⟩ := did pay_turn (fun h => by
    simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
    obtain ⟨_, -, rfl⟩ := h
    rfl) wf d ran ok sane
  refine ⟨s1, s2, settled, u, r, after, h, Portfolio.refreshWalk_iff.mp ?_⟩
  have decided := h.decided
  obtain ⟨_, second⟩ := h.second
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at decided
  obtain ⟨_, covers, is⟩ := decided
  rw [← is] at second
  simp only [Portfolio.refreshWalk, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, h.first, _, covers, _, second, rfl⟩

/-- The markets are still markets. -/
theorem refresh_marker (wf : refresh.WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling (refresh.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls) (ok : d.ok)
    (sane : Sane d.c d.pid (d.key 0)) : ∀ a ∈ d.passed Rec.Market.readBytes,
      byteArrayReadU32 a.new.data 0 = Rec.Market.marker := by
  intro a member
  obtain ⟨_, _, _, _, _, _, h, -⟩ := refresh_did wf d ran ok sane
  obtain ⟨p, lt, rfl⟩ := List.mem_iff_getElem.mp member
  obtain ⟨_, v, -, new, -⟩ := h.each p lt (h.lengths.1.symm ▸ lt) (h.lengths.2.1.symm ▸ lt) (h.lengths.2.2.symm ▸ lt)
  have facts := ((facts wf d ran).1.market _ member).1
  obtain ⟨_, -, -, isAt⟩ := mem_passed member
  rw [new, Words.afterWrites_eq]
  rw [isAt] at facts ⊢
  exact Words.set_marker facts.2.1 facts.2.2.1 [.realizedPool v.cash, .insurance v.insurance, .totalPosPnl v.owed,
    .insFronted v.lent, .cumFronted v.lentEver, .cumRepaid v.repaidEver] rfl

theorem close_did (wf : closeBroken.WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling (closeBroken.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls) (ok : d.ok)
    (sane : Sane d.c d.pid (d.key 0)) : ∃ s1 s2 settled u r after,
      Did payOrClose (closeBroken.decide 0) closeBroken.step.accWords Portfolio.closeIfBroke
        (fun q => decide (q.debt ≠ 0)) d s1 s2 settled u r after ∧
      (closeAll (portfolioAt d.c (d.key 1)).capital (mine d)).eval =
        .ok ((portfolioAt d.after (d.key 1)).capital, r) ∧ ∃ left, (payAll s1.a settled).eval = .ok (left, u) := by
  obtain ⟨s1, s2, settled, u, r, after, h⟩ := did payOrClose_turn (fun h => by
    simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
    obtain ⟨_, -, rfl⟩ := h
    rfl) wf d ran ok sane
  have decided := h.decided
  obtain ⟨_, before⟩ := h.before
  obtain ⟨_, second⟩ := h.second
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at decided
  obtain ⟨_, broke, is⟩ := decided
  rw [← is] at before second
  refine ⟨s1, s2, settled, u, r, after, h, Portfolio.closeWalk_iff.mp ?_, ?_⟩
  · simp only [Portfolio.closeWalk, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    exact ⟨_, h.first, _, broke, _, second, rfl⟩
  · have none : excess s1.a s1.b = 0 := Portfolio.eq_zero (by
      have := UInt64.lt_iff_toNat_lt.mp (Portfolio.require_ok broke)
      rw [Settle.excess_toNat]
      omega)
    obtain ⟨t, paid, -, same⟩ := (Portfolio.walk_iff h.first).mp before
    dsimp only at same
    rw [none, Portfolio.fillLocks_zero, Portfolio.each_pure] at same
    obtain rfl : t = u := Except.ok.inj same
    exact ⟨_, paid⟩

theorem close_marker (wf : closeBroken.WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling (closeBroken.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls) (ok : d.ok)
    (sane : Sane d.c d.pid (d.key 0)) : ∀ a ∈ d.passed Rec.Market.readBytes,
      byteArrayReadU32 a.new.data 0 = Rec.Market.marker := by
  intro a member
  obtain ⟨_, _, _, _, _, _, h, -⟩ := close_did wf d ran ok sane
  obtain ⟨p, lt, rfl⟩ := List.mem_iff_getElem.mp member
  obtain ⟨_, v, ⟨-, -, _, _, w⟩, new, -⟩ :=
    h.each p lt (h.lengths.1.symm ▸ lt) (h.lengths.2.1.symm ▸ lt) (h.lengths.2.2.symm ▸ lt)
  have facts := ((facts wf d ran).1.market _ member).1
  obtain ⟨_, -, -, isAt⟩ := mem_passed member
  have size : (d.passed Rec.Market.readBytes)[p].old.data.size = Rec.Market.size.toNat := by
    rw [isAt] at facts ⊢
    exact facts.2.1
  have tag : byteArrayReadU32 (d.passed Rec.Market.readBytes)[p].old.data 0 = Rec.Market.marker := by
    rw [isAt] at facts ⊢
    exact facts.2.2.1
  rw [new, Words.afterWrites_eq]
  generalize (d.passed Rec.Market.readBytes)[p] = a at *
  have word : ∃ st, v.word0 = setByte (byteArrayReadU64 a.old.data 0) 4 st := by
    have word := w.status
    split at word
    · exact ⟨_, word⟩
    · exact ⟨_, word.trans (setByte_same _).symm⟩
  obtain ⟨_, word⟩ := word
  exact Words.set_marker size tag _ (words_eq tag word)

/-! ### The `i`-th passed market and its position -/

section
variable {len : UInt64} {chk : Query (Fin 2) len.toNat Unit} {dec : State → Scalar State}
  {comp : State → Seen → Place → Scalar Written} {words : Written → LeanSVM.Writes}

theorem leg_of (wf : (walk len chk dec comp words).WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling ((walk len chk dec comp words).entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed
      d.calls) (sane : Sane d.c d.pid (d.key 0)) (i : Nat) (hi : i < (d.passed Rec.Market.readBytes).length) :
    let l := positionIn (tableOf d) (recordOf (tableOf d) (d.passed Rec.Market.readBytes)[i].key)
    l ∈ positions d.c (d.key 1) ∧ l.market = (d.passed Rec.Market.readBytes)[i].key ∧
    ∃ hm : i < (mine d).length, (mine d)[i] = positionOf l (marketAt d.c l.market) d.c.slot := by
  obtain ⟨list, perm, -, markets⟩ := mine_legs wf d ran sane
  have hl : i < (legs d).length := by
    unfold legs
    rwa [List.length_map]
  have at_ : (legs d)[i] = positionIn (tableOf d) (recordOf (tableOf d) (d.passed Rec.Market.readBytes)[i].key) := by
    simp only [legs, List.getElem_map]
  have key : (legs d)[i].market = (d.passed Rec.Market.readBytes)[i].key := by
    have := congrArg (fun l => l[i]?) markets
    simpa [hi, hl] using this
  rw [at_] at key
  refine ⟨at_ ▸ perm.mem_iff.mp (List.getElem_mem hl), key, by rw [list, List.length_map]; exact hl, ?_⟩
  simp only [list, List.getElem_map, at_]

/-- A market that was not passed is as before, and so is every account that is not the portfolio. -/
theorem elsewhere (wf : (walk len chk dec comp words).WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling ((walk len chk dec comp words).entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed
      d.calls) (ok : d.ok) {k : Pubkey} (other : k ≠ d.key 1)
    (absent : k ∉ (d.passed Rec.Market.readBytes).map (·.key)) : d.after.acctOrEmpty k = d.c.acctOrEmpty k :=
  d.after_of_onlyChanges ok (only_these wf d ran ok).1 (by
    rw [List.mem_cons]
    exact fun h => h.elim other absent)

/-- What is left to show for `keepsResolved`: the passed markets. -/
theorem resolved_of (wf : (walk len chk dec comp words).WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling ((walk len chk dec comp words).entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed
      d.calls) (ok : d.ok) (sane : Sane d.c d.pid (d.key 0))
    (passed : ∀ (i : Nat) (hi : i < (d.passed Rec.Market.readBytes).length),
      let k := (d.passed Rec.Market.readBytes)[i].key
      let l := positionIn (tableOf d) (recordOf (tableOf d) k)
      (marketAt d.c k).status = STATUS_RESOLVED → l.side = SIDE_FLAT →
      (marketAt d.after k).status = STATUS_RESOLVED ∧ (marketAt d.after k).activeLegs = (marketAt d.c k).activeLegs ∧
      (marketAt d.after k).totalPosPnl = (marketAt d.c k).totalPosPnl) : keepsResolved d.pid d.c d.after := by
  obtain ⟨facts, -⟩ := PortfolioAttempt.facts wf d ran
  intro k market
  dsimp only
  intro resolved
  right
  by_cases listed : k ∈ (d.passed Rec.Market.readBytes).map (·.key)
  · obtain ⟨a, member, rfl⟩ := List.mem_map.mp listed
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp member
    obtain ⟨mine_, name, -⟩ := leg_of wf d ran sane i hi
    have still := ((sane.2.1 _ facts.pfl).2.2.2 _ mine_).2.2.2.2.2
    rw [name] at still
    have flat := Decidable.byContradiction fun h => still h resolved
    obtain ⟨status, legs, owed⟩ := passed i hi resolved flat
    exact ⟨status, UInt64.le_iff_toNat_le.mpr (Nat.le_of_eq (congrArg UInt64.toNat legs)),
      UInt64.le_iff_toNat_le.mpr (Nat.le_of_eq (congrArg UInt64.toNat owed))⟩
  · have other : k ≠ d.key 1 := fun h => by
      have size : (d.c.acctOrEmpty (d.key 1)).data.size = Rec.Market.size.toNat := h ▸ market.2.2.1
      exact absurd (facts.pfl.2.1.symm.trans size) (by decide)
    rw [elsewhere wf d ran ok other listed]
    exact ⟨resolved, UInt64.le_refl _, UInt64.le_refl _⟩

/-- What is left to show for `keepsFlatUnlocked`: the records of the passed markets. -/
theorem unlocked_of {last : Position → Scalar Position} {closed : Position → Bool}
    (wf : (walk len chk dec comp words).WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling ((walk len chk dec comp words).entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed
      d.calls) (ok : d.ok) (sane : Sane d.c d.pid (d.key 0)) {s1 s2 : State} {settled u r : List Position}
    {after : List Rec.Leg} (h : Did comp dec words last closed d s1 s2 settled u r after)
    (passed : ∀ (i : Nat) (hi : i < (d.passed Rec.Market.readBytes).length) (hr : i < r.length),
      let l := positionIn (tableOf d) (recordOf (tableOf d) (d.passed Rec.Market.readBytes)[i].key)
      l.side = SIDE_FLAT → l.rawBasis = 0 → r[i].trader.cash = 0) : keepsFlatUnlocked d.pid d.c d.after := by
  obtain ⟨facts, -⟩ := PortfolioAttempt.facts wf d ran
  intro k record before
  by_cases mine_ : k = d.key 1
  · subst mine_
    intro j small
    have small : j < 8 := small
    have was := before j small
    dsimp only at was ⊢
    by_cases used : (positionIn (tableOf d) j).active = 0
    · rw [h.free j small used]
      exact was
    · obtain ⟨p, lt, hp, -, is⟩ := h.records j small used
      have hr : p < r.length := h.lengths.2.1.symm ▸ lt
      obtain ⟨s, v, ⟨-, -, _, _, w⟩, -, now⟩ := h.each p lt (h.lengths.1.symm ▸ lt) hr hp
      rw [← is, now]
      unfold written
      split
      · exact fun _ => rfl
      · intro flat
        obtain ⟨member, -⟩ := leg_of wf d ran sane p lt
        have zero := passed p lt hr
        have lock := w.trader.2.2.2.2
        generalize positionIn (tableOf d) (recordOf (tableOf d) (d.passed Rec.Market.readBytes)[p].key) = l at *
        have empty := ((sane.2.1 _ facts.pfl).2.2.2 l member).2.2.2.2.1.mp flat
        exact lock.trans (zero flat empty)
  · have absent : k ∉ (d.passed Rec.Market.readBytes).map (·.key) := fun listed => by
      obtain ⟨a, member, rfl⟩ := List.mem_map.mp listed
      obtain ⟨v, new, -⟩ := (walk len chk dec comp words).attempt_passed wf d ran ok _ member
      obtain ⟨m, -, -, isAt⟩ := mem_passed member
      have old : a.old.data.size = 464 := by
        have size := (facts.market a member).1.2.1
        rw [isAt] at size ⊢
        exact size
      have now : a.new.data.size = 976 := by
        have size := record.2.2.1
        rw [isAt] at size ⊢
        exact size
      rw [new] at now
      dsimp only at now
      rw [Words.afterWrites_eq, Words.put_size, old] at now
      exact absurd now (by decide)
    rw [elsewhere wf d ran ok mine_ absent]
    exact before

end

/-! ### The two calls -/

theorem refresh_keepsResolved (wf : refresh.WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling (refresh.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls) (ok : d.ok)
    (sane : Sane d.c d.pid (d.key 0)) : keepsResolved d.pid d.c d.after := by
  obtain ⟨free, r, computed, length, each⟩ := refresh_markets wf d ran ok
  obtain ⟨-, -, size, booked⟩ := refreshAll_exact computed
  refine resolved_of wf d ran ok sane fun i hi => ?_
  obtain ⟨-, name, hm, here⟩ := leg_of wf d ran sane i hi
  intro k l resolved flat
  have b := (booked i hm).2
  rw [here, name] at b
  have now := each i hi (length.symm ▸ hi)
  dsimp only at now
  rw [now]
  exact ⟨resolved, rfl, resolved_owed flat resolved b⟩

theorem refresh_keepsFlatUnlocked (wf : refresh.WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling (refresh.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls) (ok : d.ok)
    (sane : Sane d.c d.pid (d.key 0)) : keepsFlatUnlocked d.pid d.c d.after := by
  obtain ⟨_, _, _, _, r, _, h, computed⟩ := refresh_did wf d ran ok sane
  obtain ⟨-, -, size, booked⟩ := refreshAll_exact computed
  refine unlocked_of wf d ran ok sane h fun i hi hr => ?_
  obtain ⟨-, -, hm, here⟩ := leg_of wf d ran sane i hi
  intro l _ empty
  have b := (booked i hm).2
  rw [here] at b
  refine UInt64.toNat_inj.mp (b.lock.trans ?_)
  have need := flat_need (m := marketAt d.c l.market) (slot := d.c.slot) empty
  unfold keptOf lacksOf
  rw [need]
  simp only [Nat.min_zero, Nat.zero_sub, Nat.zero_min]
  rfl

theorem close_keepsResolved (wf : closeBroken.WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling (closeBroken.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls) (ok : d.ok)
    (sane : Sane d.c d.pid (d.key 0)) : keepsResolved d.pid d.c d.after := by
  obtain ⟨free, w, s, u, r, -, settled, ⟨left, paid⟩, lengths, length, each⟩ := close_markets wf d ran ok
  obtain ⟨-, -, -, size, booked⟩ := paid_exact settled paid
  refine resolved_of wf d ran ok sane fun i hi => ?_
  obtain ⟨-, name, hm, here⟩ := leg_of wf d ran sane i hi
  intro k l resolved flat
  obtain ⟨debt, b⟩ := booked i hm
  rw [flat_missing flat here] at debt b
  have none : u[i].debt = 0 := UInt64.toNat_inj.mp debt
  rw [here, name] at b
  obtain ⟨last, leaves⟩ := each i hi (lengths.symm ▸ hi) (length.symm ▸ hi)
  rw [not_broke last none] at leaves
  unfold Left at leaves
  rw [ite_eq_left none] at leaves
  have legs : u[i].rest.openPositions = (marketAt d.c k).activeLegs := by
    rw [b.same.2.2.1]
    rfl
  have owed := resolved_owed flat resolved b
  change marketAt d.after k = _ at leaves
  rw [leaves]
  unfold withSides withPool
  dsimp only
  split
  · exact ⟨resolved, legs, owed⟩
  · exact ⟨resolved, legs, owed⟩

theorem close_keepsFlatUnlocked (wf : closeBroken.WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling (closeBroken.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls) (ok : d.ok)
    (sane : Sane d.c d.pid (d.key 0)) : keepsFlatUnlocked d.pid d.c d.after := by
  obtain ⟨_, _, _, u, r, _, h, -, left, paid⟩ := close_did wf d ran ok sane
  obtain ⟨-, -, -, size, booked⟩ := paid_exact h.first paid
  refine unlocked_of wf d ran ok sane h fun i hi hr => ?_
  obtain ⟨-, -, hm, here⟩ := leg_of wf d ran sane i hi
  intro l flat empty
  have hu : i < u.length := h.lengths.1.symm ▸ hi
  obtain ⟨debt, b⟩ := booked i hm
  rw [flat_missing flat here] at debt b
  rw [here] at b
  obtain ⟨_, _, ⟨-, last, -⟩, -⟩ := h.each i hi hu hr (h.lengths.2.2.symm ▸ hi)
  rw [not_broke last (UInt64.toNat_inj.mp debt)]
  refine UInt64.toNat_inj.mp (b.lock.trans ?_)
  unfold keptOf
  rw [flat_need empty]
  exact Nat.min_zero _

end Percolator.Core.Proofs.PortfolioKeeps
