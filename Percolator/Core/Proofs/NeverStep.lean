import Percolator.Core.Proofs.Kept
import Percolator.Core.Proofs.History
import Percolator.Core.Proofs.Cranks
import Percolator.Core.Proofs.Claim
import Percolator.Core.Proofs.PayIn
import Percolator.Core.Proofs.PotPayout
import Percolator.Core.Proofs.ClaimReward
import Percolator.Core.Proofs.Resolve
import Percolator.Core.Proofs.OwnerOps
import Percolator.Core.Proofs.PortfolioSane
import Percolator.Core.Proofs.ClearPositionSane

/-!
# What each operation does to the records

One lemma for each finished operation, over its own call: it keeps `Kept` (see `Kept.lean`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit.Never Percolator.Core.Audit.Resolve
open Percolator.Core.Audit (IsMarket)
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler

/-! ### One lemma per operation -/

private theorem handed (m : Rec.Market) (key : m.insuranceAuth ≠ Pubkey.zero) (room : Room m) :
    (Audit.Resolve.handOn m).insurance.toNat = m.insurance.toNat + m.realizedPool.toNat + (looseBuffer m).toNat ∧
    (Audit.Resolve.handOn m).insFronted = m.insFronted := by
  unfold Room at room
  rw [ite_eq_left key] at room
  unfold Fits at room
  unfold Audit.Resolve.handOn
  rw [ite_eq_left key]
  refine ⟨?_, rfl⟩
  change (m.insurance + m.realizedPool + looseBuffer m).toNat = _
  rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_add_mod, Nat.mod_eq_of_lt room]

/-- A step that ends a market's claims does not lower its insurance. -/
private theorem insurance_settled (m : Rec.Market) (key : m.insuranceAuth ≠ Pubkey.zero)
    (room : m.totalPosPnl = 0 → Room m) :
    m.insurance.toNat ≤ (settled m).insurance.toNat ∧ (settled m).insFronted = m.insFronted := by
  unfold settled
  split
  · rename_i none
    obtain ⟨sum, lent⟩ := handed m key (room none)
    exact ⟨by omega, lent⟩
  · exact ⟨Nat.le_refl _, rfl⟩

theorem resolve_kept (d : ResolveCall) (ok : d.ok) : Kept d.pid d.mkt.before.dex d.sg d.c d.after := by
  intro k
  obtain ⟨_, _, _, was, winding, _, _, _, _, _, room⟩ := resolve_onlyIf d ok
  obtain ⟨after, _, is, only⟩ := resolve_effect d ok
  by_cases mine : k = d.mkt.key
  · subst mine
    refine .market was is rfl ?_ ?money
    case money =>
      intro key _
      have resolved : d.mkt.after.status = STATUS_RESOLVED := by
        rw [after]
        unfold settled Audit.Resolve.handOn ResolveCall.resolved
        split
        · split <;> rfl
        · rfl
      refine ⟨fun same => ?_, fun _ _ => ?_⟩
      · have open_ : STATUS_WINDDOWN ≠ STATUS_RESOLVED := by decide
        exact absurd (winding.symm.trans (same resolved)) open_
      · change d.mkt.before.insurance.toNat ≤ d.mkt.after.insurance.toNat
        rw [after]
        exact (insurance_settled d.resolved key room).1
    change OnlyMarketCounters d.mkt.before d.mkt.after
    rw [after]
    unfold settled Audit.Resolve.handOn ResolveCall.resolved
    split
    · split <;> rfl
    · rfl
  · exact .same (d.after_of_onlyChanges ok only (by simpa using mine))

/-- Op 17. -/
theorem claim_kept (d : ClaimCall) (ok : d.ok) : Kept d.pid d.mkt.before.dex d.sg d.c d.after := by
  intro k
  obtain ⟨_, _, _, _, _, was, pflWas, same, resolved, _, _, _, _, _, _, _, _, _, room⟩ := claim_onlyIf d ok
  obtain ⟨pflAfter, after, _, _, _, _, is, pflIs, only⟩ := claim_effect d ok
  by_cases mkt : k = d.mkt.key
  · subst mkt
    refine .market was is rfl ?_ ?money
    case money =>
      intro key _
      refine ⟨fun _ => ?_, fun _ notYet => absurd resolved notYet⟩
      change d.mkt.before.insurance.toNat + d.mkt.before.insFronted.toNat ≤
        d.mkt.after.insurance.toNat + d.mkt.after.insFronted.toNat
      rw [after]
      obtain ⟨more, lent⟩ := insurance_settled d.paid key room
      rw [lent]
      exact Nat.add_le_add_right more _
    change OnlyMarketCounters d.mkt.before d.mkt.after
    rw [after]
    unfold settled Audit.Resolve.handOn ClaimCall.paid
    split
    · split <;> rfl
    · rfl
  by_cases pfl : k = d.pfl.key
  · subst pfl
    refine .portfolio pflWas pflIs same ?_
    change d.pfl.after.dex = d.mkt.before.dex
    rw [pflAfter]
    exact same
  exact .same (d.after_of_onlyChanges ok only (by simp [mkt, pfl]))

/-- Op 5. -/
theorem newPfl_kept (d : Audit.Cranks.NewPfl) (ok : d.ok) : Kept d.pid d.dex.key d.sg d.c d.after := by
  intro k
  obtain ⟨-, -, -, -, -, -, -, lives, owned, size, unused⟩ := (Audit.Cranks.init_works d).mp ok
  obtain ⟨now, -, record, data, only⟩ := Audit.Cranks.init_effect d ok
  by_cases mine : k = d.pfl.key
  · subst mine
    refine .opened owned size unused record ?_
    change d.pfl.after.dex = d.dex.key
    rw [now]
  · exact .same (d.after_of_onlyChanges ok only (by simpa using mine))

/-- A token account of a payment, after it: still one, and it lost tokens only as `spent` says. -/
private theorem paid_token {pid dex vault k src dst auth mint : Pubkey} {sg : List Pubkey} {c c' : Chain}
    {amount : UInt64} (moved : Transferred c c' mint src dst auth amount) (which : k = src ∨ k = dst)
    (may : k = src → k = vault ∨ ∃ s ∈ sg, MaySpend (c.acctOrEmpty k) s) :
    Changed pid dex sg vault k (c.acctOrEmpty k) (c'.acctOrEmpty k) := by
  rcases which with rfl | rfl
  · have was := moved.source
    have same := moved.sourceBytes
    exact .token ⟨was.1, was.2.1⟩ ⟨same.1.trans was.1, same.2.1.trans was.2.1⟩ fun _ => may rfl
  · have was := moved.destination
    have same := moved.destinationBytes
    refine .token ⟨was.1, was.2.1⟩ ⟨same.1.trans was.1, same.2.1.trans was.2.1⟩ fun fell => ?_
    have more := moved.arrived
    omega

/-- Ops 6, 8 and 24. -/
theorem payIn_kept {kind : Audit.PayIn.Goal} (d : Audit.PayIn.Call kind) (ok : d.ok)
    (funded : FundedTransfer d.source.old d.vault.old d.amount) : Kept d.pid d.dex.key d.sg d.c d.after := by
  intro k
  have allowed := Audit.PayIn.onlyIf.1 kind d ok
  obtain ⟨-, distinct, -, -, -, -, isDex, takes, signed, vaultIs, -, -, -, -, -, room⟩ := allowed
  obtain ⟨got, data, after, -⟩ := Audit.PayIn.goalGetsIt kind d ok
  obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind d ok
  obtain ⟨-, -, -, moves⟩ := Audit.PayIn.tokensArrive kind d ok
  have moved := moves funded
  by_cases goal : k = d.goal.key
  · subst goal
    cases kind with
    | portfolio =>
      refine .portfolio takes.1 after.1 takes.2 ?_
      have gained : Rec.Portfolio.readBytes d.goal.new.data = { Rec.Portfolio.readBytes d.goal.old.data with
          capital := (Rec.Portfolio.readBytes d.goal.old.data).capital + d.amount } := got
      have dexSame : (Rec.Portfolio.readBytes d.goal.new.data).dex = (Rec.Portfolio.readBytes d.goal.old.data).dex := by
        rw [gained]
      exact dexSame.trans takes.2
    | insurance =>
      have gained : Rec.Market.readBytes d.goal.new.data = { Rec.Market.readBytes d.goal.old.data with
          insurance := (Rec.Market.readBytes d.goal.old.data).insurance + d.amount } := got
      have rules : OnlyMarketCounters (Rec.Market.readBytes d.goal.old.data)
          (Rec.Market.readBytes d.goal.new.data) := by
        unfold OnlyMarketCounters
        rw [gained]
      have held : (Rec.Market.readBytes d.goal.old.data).insurance.toNat + d.amount.toNat < 2 ^ 64 := room
      have more : (Rec.Market.readBytes d.goal.old.data).insurance.toNat ≤
          (Rec.Market.readBytes d.goal.new.data).insurance.toNat := by
        rw [gained]
        change _ ≤ (_ + d.amount).toNat
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt held]
        exact Nat.le_add_right ..
      have lent : (Rec.Market.readBytes d.goal.new.data).insFronted =
          (Rec.Market.readBytes d.goal.old.data).insFronted := by rw [gained]
      refine .market takes.1 after.1 takes.2.1 rules fun _ _ => ?_
      exact ⟨fun _ => Nat.add_le_add more (Nat.le_of_eq (congrArg UInt64.toNat lent.symm)), fun _ _ => more⟩
    | buffer =>
      have gained : Rec.Market.readBytes d.goal.new.data = { Rec.Market.readBytes d.goal.old.data with
          buffer := (Rec.Market.readBytes d.goal.old.data).buffer + d.amount } := got
      have rules : OnlyMarketCounters (Rec.Market.readBytes d.goal.old.data)
          (Rec.Market.readBytes d.goal.new.data) := by
        unfold OnlyMarketCounters
        rw [gained]
      have same : (Rec.Market.readBytes d.goal.new.data).insurance = (Rec.Market.readBytes d.goal.old.data).insurance ∧
          (Rec.Market.readBytes d.goal.new.data).insFronted = (Rec.Market.readBytes d.goal.old.data).insFronted := by
        rw [gained]
        exact ⟨rfl, rfl⟩
      have more := Nat.le_of_eq (congrArg UInt64.toNat same.1.symm)
      have lent := same.2
      refine .market takes.1 after.1 takes.2.1 rules fun _ _ => ?_
      exact ⟨fun _ => Nat.add_le_add more (Nat.le_of_eq (congrArg UInt64.toNat lent.symm)), fun _ _ => more⟩
  by_cases source : k = d.source.key
  · subst source
    refine paid_token moved (.inl rfl) (fun _ => .inr ⟨d.payer.key, signed, ?_⟩)
    exact moved.allowed.imp_right fun d => ⟨d.1, d.2.1⟩
  by_cases vault : k = d.vault.key
  · subst vault
    exact paid_token moved (.inr rfl) (fun same => absurd same source)
  exact .same (d.after_of_onlyChanges ok only (by simp [goal, source, vault]))

/-- Ops 9 and 25. -/
theorem potPayout_kept {pot : Audit.PotPayout.Pot} (d : Audit.PotPayout.Call pot) (ok : d.ok)
    (funded : FundedTransfer d.vault.old d.dest.old d.amount) : Kept d.pid d.dex.key d.sg d.c d.after := by
  intro k
  have allowed := Audit.PotPayout.onlyIf.1 pot d ok
  obtain ⟨-, distinct, -, -, -, -, isDex, isMkt, mine, key, signed, named, vaultIs, -⟩ := allowed
  obtain ⟨moneyAfter, data, after⟩ := Audit.PotPayout.onlyThisPotPays pot d ok
  obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot d ok
  have moved := (Audit.PotPayout.tokensArrive pot d ok).2.2 funded
  by_cases mkt : k = d.mkt.key
  · subst mkt
    have same : OnlyMarketCounters d.mkt.before d.mkt.after := by
      unfold OnlyMarketCounters
      rw [moneyAfter]
      cases pot <;> rfl
    refine .market isMkt after mine same fun _ stranger => ?_
    change d.mkt.before.insuranceAuth ∉ d.sg at stranger
    cases pot with
    | insurance =>
      have auth : d.mkt.before.insuranceAuth = d.auth.key := key
      have inside : d.auth.key ∈ d.sg := signed
      exact absurd (auth ▸ inside) stranger
    | buffer =>
      have kept : d.mkt.after.insurance = d.mkt.before.insurance ∧
          d.mkt.after.insFronted = d.mkt.before.insFronted := by
        rw [moneyAfter]
        exact ⟨rfl, rfl⟩
      have more := Nat.le_of_eq (congrArg UInt64.toNat kept.1.symm)
      exact ⟨fun _ => Nat.add_le_add more (Nat.le_of_eq (congrArg UInt64.toNat kept.2.symm)), fun _ _ => more⟩
  by_cases vault : k = d.vault.key
  · subst vault
    exact paid_token moved (.inl rfl) (fun _ => .inl vaultIs)
  by_cases dest : k = d.dest.key
  · subst dest
    exact paid_token moved (.inr rfl) (fun same => absurd same vault)
  exact .same (d.after_of_onlyChanges ok only (by simp [mkt, vault, dest]))

/-- Op 21. -/
theorem claimReward_kept (d : Audit.ClaimReward.Call) (ok : d.ok)
    (funded : FundedTransfer d.vault.old d.dest.old d.amount) : Kept d.pid d.dex.key d.sg d.c d.after := by
  intro k
  have allowed := Audit.ClaimReward.onlyIf.1 d ok
  obtain ⟨-, distinct, -, -, -, -, isDex, isMkt, mine, -, -, -, vaultIs, -⟩ := allowed
  obtain ⟨moneyAfter, data, after⟩ := Audit.ClaimReward.onlyTheRewardPays d ok
  obtain ⟨only, -⟩ := Audit.ClaimReward.nothingElseChanges d ok
  have moved := (Audit.ClaimReward.tokensArrive d ok).2.2 funded
  by_cases mkt : k = d.mkt.key
  · subst mkt
    have same : OnlyMarketCounters d.mkt.before d.mkt.after := by
      unfold OnlyMarketCounters
      rw [moneyAfter]
    refine .market isMkt after mine same fun _ _ => ?_
    have kept : d.mkt.after.insurance = d.mkt.before.insurance ∧ d.mkt.after.insFronted = d.mkt.before.insFronted := by
      rw [moneyAfter]
      exact ⟨rfl, rfl⟩
    have more := Nat.le_of_eq (congrArg UInt64.toNat kept.1.symm)
    exact ⟨fun _ => Nat.add_le_add more (Nat.le_of_eq (congrArg UInt64.toNat kept.2.symm)), fun _ _ => more⟩
  by_cases vault : k = d.vault.key
  · subst vault
    exact paid_token moved (.inl rfl) (fun _ => .inl vaultIs)
  by_cases dest : k = d.dest.key
  · subst dest
    exact paid_token moved (.inr rfl) (fun same => absurd same vault)
  exact .same (d.after_of_onlyChanges ok only (by simp [mkt, vault, dest]))

/-- Op 14. -/
theorem windDown_kept (d : Audit.Cranks.WindDown) (ok : d.ok) : Kept d.pid d.mkt.before.dex d.sg d.c d.after := by
  intro k
  obtain ⟨-, -, -, was, -⟩ := (Audit.Cranks.windDown_works d).mp ok
  obtain ⟨now, data, is, only⟩ := Audit.Cranks.windDown_effect d ok
  by_cases mine : k = d.mkt.key
  · subst mine
    have rules : OnlyMarketCounters d.mkt.before d.mkt.after := by
      unfold OnlyMarketCounters
      rw [now]
    have kept : d.mkt.after.insurance = d.mkt.before.insurance ∧ d.mkt.after.insFronted = d.mkt.before.insFronted ∧
        d.mkt.after.status ≠ STATUS_RESOLVED := by
      rw [now]
      exact ⟨rfl, rfl, by change STATUS_WINDDOWN ≠ STATUS_RESOLVED; decide⟩
    refine .market was is rfl rules fun _ _ => ?_
    have more := Nat.le_of_eq (congrArg UInt64.toNat kept.1.symm)
    exact ⟨fun _ => Nat.add_le_add more (Nat.le_of_eq (congrArg UInt64.toNat kept.2.1.symm)),
      fun resolved _ => absurd resolved kept.2.2⟩
  · exact .same (d.after_of_onlyChanges ok only (by simpa using mine))

private theorem sides_keep_rules {a b : Rec.Market} {u v : UInt32}
    (h : Audit.Positions.OnlyMoneyAndSides (Rec.Market.toLayout u a) (Rec.Market.toLayout v b)) :
    OnlyMarketCounters a b := by
  unfold Audit.Positions.OnlyMoneyAndSides Rec.Market.toLayout at h
  unfold OnlyMarketCounters
  cases a
  cases b
  simp only [Percolator.Market.mk.injEq] at h
  simp only [Rec.Market.mk.injEq]
  simp_all

/-- Refresh and mode 0 of the liquidation. -/
theorem portfolio_kept {op : UInt8} (r : Audit.PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose)
    (h : r.Happened) (funded : ∀ k ∈ r.portfolio.key :: r.markets.map (·.key), (r.c.acctOrEmpty k).lamports ≠ 0) :
    Kept r.pid r.dex.key r.sg r.c r.after := by
  intro k
  have isP := PortfolioThen.is_portfolio which h
  rcases PortfolioSane.kinds which h k with rfl | ⟨l, m, rfl⟩ | same
  · have after := (PortfolioSane.portfolio_iff which h r.portfolio.key).mpr isP
    obtain ⟨-, mine, -⟩ := PortfolioRan.onlyTheseAccounts r which h.1
    have lives := funded r.portfolio.key (List.mem_cons_self ..)
    have still : (r.after.acctOrEmpty r.portfolio.key).lamports ≠ 0 := by
      change r.portfolio.new.lamports ≠ 0
      rw [mine.2.1]
      exact lives
    have dexOf : ∀ c, (Rec.Portfolio.readBytes (c.acctOrEmpty r.portfolio.key).data).dex =
        (Audit.portfolioRec c r.portfolio.key).dex := fun c => by
      unfold Audit.portfolioRec
      rw [Rec.Portfolio.layout_readBytes]
      rfl
    exact .portfolio ⟨lives, isP.1, isP.2.1, isP.2.2.1⟩ ⟨still, after.1, after.2.1, after.2.2.1⟩
      ((dexOf r.c).trans isP.2.2.2) ((dexOf r.after).trans after.2.2.2)
  · have isM := ((h.2.2.1 _ isP).2.2.2 l m).1
    have after := (PortfolioSane.market_iff which h l.market).mpr isM
    obtain ⟨-, -, lamports⟩ := PortfolioSane.market_account which h m
    have listed : l.market ∈ r.markets.map (·.key) := by
      obtain ⟨-, -, perm, -⟩ := PortfolioRan.wholePortfolio r which h
      exact perm.mem_iff.mpr (List.mem_map.mpr ⟨l, m, rfl⟩)
    have lives := funded l.market (List.mem_cons_of_mem _ listed)
    have recOf : ∀ c, Audit.marketRec c l.market = Rec.Market.toLayout
        (byteArrayReadU32 (c.acctOrEmpty l.market).data 0) (Rec.Market.readBytes (c.acctOrEmpty l.market).data) :=
      fun c => Rec.Market.layout_readBytes _
    refine .market ⟨lives, isM.1, isM.2.1, isM.2.2.1⟩ ⟨by rwa [lamports], after.1, after.2.1, after.2.2.1⟩
      ?_ (sides_keep_rules (u := byteArrayReadU32 (r.c.acctOrEmpty l.market).data 0)
        (v := byteArrayReadU32 (r.after.acctOrEmpty l.market).data 0) ?_) ?_
    · have d := isM.2.2.2
      rw [recOf] at d
      exact d
    · rw [← recOf, ← recOf]
      exact PortfolioAgain.only_sides which h m
    · intro _ _
      have books := PortfolioMoney.marketMoney r which h l m
      obtain ⟨-, insurance, lent, -⟩ := books
      have status := (PortfolioSane.rules which h isM).2
      refine ⟨fun _ => ?_, fun now notYet => ?_⟩
      · change (r.m l).insurance.toNat + (r.m l).insFronted.toNat ≤
          (Audit.marketRec r.after l.market).insurance.toNat + (Audit.marketRec r.after l.market).insFronted.toNat
        omega
      · rcases status with same | winding
        · exact absurd (same.symm.trans now) notYet
        · have other : STATUS_WINDDOWN ≠ STATUS_RESOLVED := by decide
          exact absurd (winding.symm.trans now) other
  · exact .same same

/-- Op 13. -/
theorem clear_kept (r : Audit.ClearPosition.Clear) : Kept r.pid r.dex r.sg r.c r.after := by
  intro k
  obtain ⟨⟨l, only, free, others⟩, -, market, portfolio, lamports, rest, -⟩ := ClearPosition.closesOnePosition r
  have wasMarket : IsMarket r.c r.pid r.dex r.mkt.key := only.2.1
  have funded := r.sane.2.2.2
  have same (p : Pubkey) (m : p ∈ [r.mkt.key, r.pfl.key]) := lamports p m
  by_cases mkt : k = r.mkt.key
  · subst mkt
    have lives := funded _ (.inl wasMarket)
    have now := same r.mkt.key (List.mem_cons_self ..)
    have recOf : ∀ c, Audit.marketRec c r.mkt.key = Rec.Market.toLayout
        (byteArrayReadU32 (c.acctOrEmpty r.mkt.key).data 0) (Rec.Market.readBytes (c.acctOrEmpty r.mkt.key).data) :=
      fun c => Rec.Market.layout_readBytes _
    have moved : Audit.marketRec r.after r.mkt.key = { Audit.marketRec r.c r.mkt.key with
        oiLong := (Audit.marketRec r.after r.mkt.key).oiLong,
        oiShort := (Audit.marketRec r.after r.mkt.key).oiShort,
        rawBasisLong := (Audit.marketRec r.after r.mkt.key).rawBasisLong,
        rawBasisShort := (Audit.marketRec r.after r.mkt.key).rawBasisShort,
        adlLong := (Audit.marketRec r.after r.mkt.key).adlLong,
        adlShort := (Audit.marketRec r.after r.mkt.key).adlShort,
        activeLegs := (Audit.marketRec r.after r.mkt.key).activeLegs } := others.1
    refine .market ⟨lives, wasMarket.1, wasMarket.2.1, wasMarket.2.2.1⟩
      ⟨by rwa [now], market.1, market.2.1, market.2.2.1⟩ ?_ (sides_keep_rules
        (u := byteArrayReadU32 (r.c.acctOrEmpty r.mkt.key).data 0)
        (v := byteArrayReadU32 (r.after.acctOrEmpty r.mkt.key).data 0) ?_) ?_
    · have d := wasMarket.2.2.2
      rw [recOf] at d
      exact d
    · rw [← recOf, ← recOf]
      unfold Audit.Positions.OnlyMoneyAndSides
      rw [moved]
    · change Audit.Headline.InsuranceStays r.sg (Audit.marketRec r.c r.mkt.key) (Audit.marketRec r.after r.mkt.key)
      rw [moved]
      intro _ _
      exact ⟨fun _ => Nat.le_refl _, fun now notYet => absurd now notYet⟩
  by_cases pfl : k = r.pfl.key
  · subst pfl
    have lives := funded _ (.inr r.ours)
    have now := same r.pfl.key (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have dexOf : ∀ c, (Rec.Portfolio.readBytes (c.acctOrEmpty r.pfl.key).data).dex =
        (Audit.portfolioRec c r.pfl.key).dex := fun c => by
      unfold Audit.portfolioRec
      rw [Rec.Portfolio.layout_readBytes]
      rfl
    exact .portfolio ⟨lives, r.ours.1, r.ours.2.1, r.ours.2.2.1⟩
      ⟨by rwa [now], portfolio.1, portfolio.2.1, portfolio.2.2.1⟩
      ((dexOf r.c).trans r.ours.2.2.2) ((dexOf r.after).trans portfolio.2.2.2)
  refine .same ?_
  unfold Chain.acctOrEmpty
  rw [rest k (by simp [mkt, pfl])]

/-- Op 22. -/
theorem matcher_kept (d : Audit.OwnerOps.Matcher) (ok : d.ok) : Kept d.pid d.pfl.before.dex d.sg d.c d.after := by
  intro k
  obtain ⟨-, -, -, -, -, was, -⟩ := Audit.OwnerOps.matcher_onlyIf d ok
  obtain ⟨now, -, -, is, only⟩ := Audit.OwnerOps.matcher_effect d ok
  by_cases mine : k = d.pfl.key
  · subst mine
    refine .portfolio was is rfl ?_
    change d.pfl.after.dex = d.pfl.before.dex
    rw [now]
  · exact .same (d.after_of_onlyChanges ok only (by simpa using mine))

/-- Op 19. -/
theorem closePortfolio_kept (d : Audit.OwnerOps.ClosePfl) (ok : d.ok) :
    Kept d.pid d.pfl.before.dex d.sg d.c d.after := by
  intro k
  obtain ⟨-, -, -, -, -, -, was, -⟩ := Audit.OwnerOps.portfolio_onlyIf d ok
  obtain ⟨closed, paid, sum, only⟩ := Audit.OwnerOps.portfolio_closed d ok
  by_cases mine : k = d.pfl.key
  · subst mine
    exact .closedPortfolio was rfl (Audit.OwnerOps.gone d ok _ closed.2.1 closed.2.2).1
  by_cases owner : k = d.owner.key
  · subst owner
    exact .paid paid (sum ▸ Nat.le_add_right ..)
  exact .same (d.after_of_onlyChanges ok only (by simp [mine, owner]))

/-- Op 26. `lent` is what `Sane` should say of every resolved market. The handler does not read it. -/
theorem closeMarket_kept (d : Audit.OwnerOps.CloseMkt) (ok : d.ok) (lent : d.mkt.before.insFronted = 0) :
    Kept d.pid d.mkt.before.dex d.sg d.c d.after := by
  intro k
  obtain ⟨-, -, -, -, -, was, -, -, -, -, empty, -⟩ := Audit.OwnerOps.market_onlyIf d ok
  obtain ⟨closed, paid, sum, only⟩ := Audit.OwnerOps.market_closed d ok
  by_cases mine : k = d.mkt.key
  · subst mine
    have size := (Audit.OwnerOps.gone d ok _ closed.2.1 closed.2.2).1
    refine .closedMarket was rfl size ?_
    have data : (d.after.acctOrEmpty d.mkt.key).data = ByteArray.empty := ByteArray.size_eq_zero_iff.mp size
    rw [data]
    have none : Audit.Headline.insurers (Percolator.Market.readBytes d.mkt.old.data) = 0 := by
      change d.mkt.before.insurance.toNat + d.mkt.before.insFronted.toNat = 0
      rw [empty, lent]
      rfl
    intro _ _
    exact ⟨fun _ => Nat.le_trans (Nat.le_of_eq none) (Nat.zero_le _), fun now _ => absurd now (by decide)⟩
  by_cases dest : k = d.dest.key
  · subst dest
    exact .paid paid (sum ▸ Nat.le_add_right ..)
  exact .same (d.after_of_onlyChanges ok only (by simp [mine, dest]))

/-! ### Closed records leave nothing behind -/

theorem closePortfolio_noRemains (d : Audit.OwnerOps.ClosePfl) (ok : d.ok) : NoRemains d.c d.committed := by
  obtain ⟨-, -, -, -, -, -, was, -⟩ := Audit.OwnerOps.portfolio_onlyIf d ok
  obtain ⟨closed, -, sum, only⟩ := Audit.OwnerOps.portfolio_closed d ok
  have funded : (d.c.acctOrEmpty d.pfl.key).lamports ≠ 0 := was.1
  refine noRemains_of d ok only fun k member => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact .inr closed.2.1
  · refine .inl fun zero => funded (UInt64.toNat_inj.mp ?_)
    rw [zero] at sum
    change 0 = _ at sum
    change _ = 0
    omega

theorem closeMarket_noRemains (d : Audit.OwnerOps.CloseMkt) (ok : d.ok) : NoRemains d.c d.committed := by
  obtain ⟨-, -, -, -, -, was, -⟩ := Audit.OwnerOps.market_onlyIf d ok
  obtain ⟨closed, -, sum, only⟩ := Audit.OwnerOps.market_closed d ok
  have funded : (d.c.acctOrEmpty d.mkt.key).lamports ≠ 0 := was.1
  refine noRemains_of d ok only fun k member => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact .inr closed.2.1
  · refine .inl fun zero => funded (UInt64.toNat_inj.mp ?_)
    rw [zero] at sum
    change 0 = _ at sum
    change _ = 0
    omega

end Percolator.Core.Proofs.Never
