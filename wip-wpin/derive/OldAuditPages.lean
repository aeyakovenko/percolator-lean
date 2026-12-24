import Percolator.Core.Audit.CreateMarket
import Percolator.Core.Audit.Portfolio
import Percolator.Core.Audit.Resolve
import LeanSVM.Verify.Hygiene

/-!
# Sentences that left the pages CreateMarket, Resolve and Portfolio

Each has its old text here and follows from sentences that stay on the pages. Every hypothesis is one of those; there is
no other premise, and no proof about the program is used.
-/
set_option autoImplicit false

namespace OldAuditPages
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

theorem up_eq (a : Nat) : divUp a 10000 = (a + 9999) / 10000 := by
  unfold divUp
  split
  · omega
  · rfl

/-! ## CreateMarket -/
namespace Market
open Percolator.Core.Audit.CreateMarket Percolator.Core.Impl.CreateMarket

/-! The old words. `Sound` and `MarginRule` say what they said. -/

def MarginRule (m : Rec.Market) : Prop :=
  let swing := 5 * m.maxMoveBps.toNat + (m.maxMoveBps.toNat * m.maxMoveBps.toNat * 12 + 9999) / 10000
  m.maxMoveBps.toNat ≤ 1500 ∧ swing + (m.liqFeeBps.toNat + (m.liqFeeBps.toNat * swing + 9999) / 10000) ≤ m.mmBps.toNat

def fiveMoves (t : Terms) : Nat := 5 * t.maxMoveBps.toNat + divUp (12 * t.maxMoveBps.toNat ^ 2) 10000

def Sound (t : Terms) : Prop :=
  -- the maintenance margin covers five moves and then the fee of a takeover, see sentence 3
  fiveMoves t + t.liqFeeBps.toNat + divUp (t.liqFeeBps.toNat * fiveMoves t) 10000 ≤ t.mmBps.toNat ∧
  -- a new position is not taken over after one move
  t.mmBps.toNat + t.maxMoveBps.toNat ≤ t.imBps.toNat ∧ t.imBps ≤ 10000 ∧
  -- the price can move, at most by 15% in one update
  1 ≤ t.maxMoveBps ∧ t.maxMoveBps ≤ 1500 ∧
  1 ≤ t.maxStaleness ∧ t.maxStaleness ≤ MAX_STALENESS ∧
  0 < t.minMm ∧ t.minMm ≤ MAX_MKT_NOTIONAL ∧
  0 < t.maxOi ∧ t.maxOi ≤ MAX_OI ∧
  t.tradeFeeBps ≤ 1000 ∧ t.maxFrontBps ≤ 10000 ∧
  -- no funding, or between 0.01% and 10% in eight hours
  (t.fundingCfg = 0 ∨ (let most := (t.fundingCfg >>> 32) &&& 0xFFFF; 1 ≤ most ∧ most ≤ MAX_FUND_8H_BPS)) ∧
  -- somebody receives the trading fees, and somebody receives what is left when the market ends
  (t.tradeFeeBps = 0 ∨ t.rewardRecipient ≠ Pubkey.zero) ∧
  (t.insuranceAuth ≠ Pubkey.zero ∨ t.rewardRecipient ≠ Pubkey.zero) ∧
  -- somebody gets the SOL of the market account back
  t.rentTo ≠ Pubkey.zero

theorem sound_same (t : Terms) : Sound t ↔ CreateMarket.Sound t := Iff.rfl

theorem rule_same (m : Rec.Market) : MarginRule m ↔ Audit.MarginRule m := by
  unfold MarginRule Audit.MarginRule CoversFiveMoves
  dsimp only
  rw [up_eq, up_eq, Nat.pow_two, Nat.mul_comm (_ * _) 12, Nat.add_assoc (5 * m.maxMoveBps.toNat + _)]

theorem steps : ∀ b < 1501, (10000 + b) ^ 5 ≤ 10000 ^ 4 * (10000 + (5 * b + divUp (12 * b ^ 2) 10000)) := by
  decide +kernel
theorem covers {t : Terms} (s : Sound t) :
    (10000 + t.maxMoveBps.toNat) ^ 5 * (10000 + t.liqFeeBps.toNat) ≤ 10000 ^ 5 * (10000 + t.mmBps.toNat) := by
  obtain ⟨a, -, -, -, m, -⟩ := s
  rw [UInt64.le_iff_toNat_le] at m
  change _ ≤ 1500 at m
  have k := steps _ (by omega : t.maxMoveBps.toNat < 1501)
  change _ ≤ 10000 ^ 4 * (10000 + fiveMoves t) at k
  generalize fiveMoves t = K at *
  have fee : t.liqFeeBps.toNat * K ≤ 10000 * divUp (t.liqFeeBps.toNat * K) 10000 := by
    simp only [up_eq]
    omega
  refine Nat.le_trans (Nat.mul_le_mul_right _ k) ?_
  rw [Nat.pow_succ 10000 4, Nat.mul_assoc, Nat.mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  have e : (10000 + K) * (10000 + t.liqFeeBps.toNat) =
      10000 * 10000 + 10000 * t.liqFeeBps.toNat + 10000 * K + t.liqFeeBps.toNat * K := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm K t.liqFeeBps.toNat]
    omega
  omega
theorem steps3 : ∀ b < 1501,
    5 * (10000 + b) ^ 3 ≤ 10000 ^ 2 * (5 * 10000 + 3 * (5 * b + divUp (12 * b ^ 2) 10000)) := by
  decide +kernel
theorem covers3 {t : Terms} (s : Sound t) :
    5 * (10000 + t.maxMoveBps.toNat) ^ 3 ≤ 10000 ^ 2 * (5 * 10000 + 3 * t.mmBps.toNat) := by
  obtain ⟨a, -, -, -, m, -⟩ := s
  rw [UInt64.le_iff_toNat_le] at m
  change _ ≤ 1500 at m
  have k := steps3 _ (by omega : t.maxMoveBps.toNat < 1501)
  change _ ≤ 10000 ^ 2 * (5 * 10000 + 3 * fiveMoves t) at k
  exact Nat.le_trans k (Nat.mul_le_mul_left _ (by omega))


def MarginCoversFiveMoves : Prop := ∀ d : Call, d.ok → let m := d.market.after
  MarginRule m ∧
  (10000 + m.maxMoveBps.toNat) ^ 5 * (10000 + m.liqFeeBps.toNat) ≤ 10000 ^ 5 * (10000 + m.mmBps.toNat) ∧
  5 * (10000 + m.maxMoveBps.toNat) ^ 3 ≤ 10000 ^ 2 * (5 * 10000 + 3 * m.mmBps.toNat)

theorem marginCoversFiveMoves (works : Works) (asked : ExactlyAsAsked) (stays : CreateMarket.MarginCoversFiveMoves) :
    MarginCoversFiveMoves := by
  intro d ok
  have rules : Sound d.terms := ((works.1 d).mp ok).2.2.2.2.2.2.2.2.2.2.2
  refine ⟨(rule_same _).mpr (stays d ok), ?_⟩
  simp only [(asked d ok).2.2]
  exact ⟨covers rules, covers3 rules⟩

/-- Sentence 3 that stays follows too. -/
theorem three (works : Works) (asked : ExactlyAsAsked) : CreateMarket.MarginCoversFiveMoves := by
  intro d ok
  have rules := ((works.1 d).mp ok).2.2.2.2.2.2.2.2.2.2.2
  simp only [(asked d ok).2.2]
  exact ⟨UInt64.le_iff_toNat_le.mp rules.2.2.2.2.1, rules.1⟩

def NoPriceYet : Prop := ∀ d : Call, d.ok → let m := d.market.after
  m.markPrice = 0 ∧ m.lastOracleSlot = d.c.slot ∧ m.activeLegs = 0 ∧ m.oiLong = 0 ∧ m.oiShort = 0 ∧
  ∀ c, ¬ Positions.Young c m

theorem noPriceYet (asked : ExactlyAsAsked) : NoPriceYet := by
  intro d ok
  rw [show d.market.after = _ from (asked d ok).2.2]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ young => young.1 rfl⟩

def NumbersNeverRepeat : Prop := ∀ first second : Call, first.ok → second.ok → first.dex.key = second.dex.key →
  first.dex.after.nextMarketId ≤ second.dex.before.nextMarketId →
  0 < first.market.after.marketId ∧ first.market.after.marketId < second.market.after.marketId

theorem numbersNeverRepeat (works : Works) (asked : ExactlyAsAsked) (rest : NothingElseChanges) :
    NumbersNeverRepeat := by
  intro first second ok1 ok2 _ later
  obtain ⟨_, _, _, _, _, _, _, _, _, positive, room, _⟩ := (works.1 first).mp ok1
  rw [(rest first ok1).2.2.2] at later
  simp only [(asked first ok1).2.2, (asked second ok2).2.2]
  refine ⟨positive, UInt64.lt_iff_toNat_lt.mpr ?_⟩
  have more := UInt64.le_iff_toNat_le.mp later
  simp only [UInt64.toNat_add] at more
  change (_ + 1) % 2 ^ 64 ≤ _ at more
  rw [Nat.mod_eq_of_lt room] at more
  exact more
end Market

/-! ## Resolve -/
namespace End
open Percolator.Core.Audit.Resolve Percolator.Core.Impl.Resolve Percolator.Core.Impl.Claim

def ResolveCovers : Prop := ∀ d : ResolveCall, d.ok → Covered d.mkt.after

theorem resolveCovers (effect : ResolveCall.Effect) : ResolveCovers := by
  intro d ok
  rw [(effect d ok).1]
  unfold Covered settled
  split
  · rename_i done
    have gains : d.mkt.before.totalPosPnl = 0 := done
    have num : d.resolved.resolvedNum = 0 := by
      have le : d.resolved.resolvedNum ≤ 0 := gains ▸ (show Min.min d.mkt.before.realizedPool
        d.mkt.before.totalPosPnl ≤ d.mkt.before.totalPosPnl by
          simp only [UInt64.min_def]
          split
          · assumption
          · exact UInt64.le_refl _)
      exact UInt64.le_antisymm le (by simp)
    unfold Percolator.Core.Audit.Resolve.handOn
    split <;> simp [done, num]
  · have le : d.resolved.resolvedNum ≤ d.resolved.resolvedDen ∧
        d.resolved.resolvedNum ≤ d.resolved.realizedPool := by
      change Min.min d.mkt.before.realizedPool d.mkt.before.totalPosPnl ≤ d.mkt.before.totalPosPnl ∧
        Min.min d.mkt.before.realizedPool d.mkt.before.totalPosPnl ≤ d.mkt.before.realizedPool
      simp only [UInt64.min_def]
      split
      · rename_i h
        exact ⟨h, UInt64.le_refl _⟩
      · rename_i h
        exact ⟨UInt64.le_refl _, UInt64.le_of_lt (UInt64.not_le.mp h)⟩
    refine ⟨?_, le.1⟩
    have bound := UInt64.le_iff_toNat_le.mp le.2
    calc d.resolved.totalPosPnl.toNat * d.resolved.resolvedNum.toNat
        ≤ d.resolved.totalPosPnl.toNat * d.resolved.realizedPool.toNat := Nat.mul_le_mul_left _ bound
      _ = d.resolved.realizedPool.toNat * d.resolved.resolvedDen.toNat := Nat.mul_comm _ _

def ClaimPaidOnce : Prop := ∀ d e : ClaimCall, d.ok → e.c = d.after → e.pfl.key = d.pfl.key →
  e.index = d.index → ¬ e.ok

theorem claimPaidOnce (onlyIf : ClaimCall.OnlyIf) (effect : ClaimCall.Effect) : ClaimPaidOnce := by
  intro d e ok again samePfl sameIndex okAgain
  have active := (onlyIf e okAgain).2.2.2.2.2.2.2.2.2.2.1
  have gone := (effect d ok).2.2.1
  have data : e.pfl.old.data = d.pfl.new.data := by
    change (e.c.acctOrEmpty e.pfl.key).data = (d.after.acctOrEmpty d.pfl.key).data
    rw [again, samePfl]
  apply active
  unfold ClaimCall.leg
  rw [data, sameIndex, gone]
  rfl

def ClaimKeepsCovered : Prop := ∀ d : ClaimCall, d.ok → Covered d.mkt.before → Covered d.mkt.after

theorem claimKeepsCovered (onlyIf : ClaimCall.OnlyIf) (effect : ClaimCall.Effect) : ClaimKeepsCovered := by
  intro d ok ⟨covered, ratio⟩
  rw [(effect d ok).2.1]
  have allowed := onlyIf d ok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, enough, gains, _, _⟩ := allowed
  have small := d.mkt.before.realizedPool.toNat_lt
  have value : (UInt64.ofNat d.pay).toNat = d.pay := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt enough small)
  have left : d.paid.totalPosPnl.toNat = d.mkt.before.totalPosPnl.toNat - d.leg.posPnl.toNat :=
    UInt64.toNat_sub_of_le _ _ gains
  have pool : d.paid.realizedPool.toNat = d.mkt.before.realizedPool.toNat - d.pay := by
    change (d.mkt.before.realizedPool - UInt64.ofNat d.pay).toNat = _
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), value]
  have rounded : d.pay * d.mkt.before.resolvedDen.toNat ≤
      d.leg.posPnl.toNat * d.mkt.before.resolvedNum.toNat := by
    unfold ClaimCall.pay
    split
    · simp
    · exact Nat.div_mul_le_self _ _
  have paid : Covered d.paid := by
    refine ⟨?_, ratio⟩
    change d.paid.totalPosPnl.toNat * d.mkt.before.resolvedNum.toNat ≤
      d.paid.realizedPool.toNat * d.mkt.before.resolvedDen.toNat
    rw [left, pool, Nat.sub_mul, Nat.sub_mul]
    by_cases zero : d.mkt.before.resolvedDen = 0
    · have num : d.mkt.before.resolvedNum = 0 := UInt64.le_antisymm (zero ▸ ratio) (by simp)
      simp [num]
    · have pay : d.pay = d.leg.posPnl.toNat * d.mkt.before.resolvedNum.toNat / d.mkt.before.resolvedDen.toNat := by
        unfold ClaimCall.pay
        rw [ite_eq_right zero]
      omega
  unfold settled
  split
  · rename_i done
    refine ⟨?_, ?_⟩
    · have none : (Percolator.Core.Audit.Resolve.handOn d.paid).totalPosPnl = 0 := by
        unfold Percolator.Core.Audit.Resolve.handOn
        split <;> exact done
      rw [none]
      simp
    · have same : (Percolator.Core.Audit.Resolve.handOn d.paid).resolvedNum = d.mkt.before.resolvedNum ∧
          (Percolator.Core.Audit.Resolve.handOn d.paid).resolvedDen = d.mkt.before.resolvedDen := by
        unfold Percolator.Core.Audit.Resolve.handOn
        split <;> exact ⟨rfl, rfl⟩
      rw [same.1, same.2]
      exact ratio
  · exact paid

def PoolCoversEveryPay : Prop := ∀ (m : Rec.Market) (gain : UInt64), Covered m → gain ≤ m.totalPosPnl →
  m.resolvedDen ≠ 0 → gain.toNat * m.resolvedNum.toNat / m.resolvedDen.toNat ≤ m.realizedPool.toNat

theorem poolCoversEveryPay : PoolCoversEveryPay := by
  intro m gain ⟨covered, _⟩ le den
  have zero : m.resolvedDen.toNat ≠ 0 := fun h => den (UInt64.toNat_inj.mp h)
  refine Nat.div_le_of_le_mul ?_
  calc gain.toNat * m.resolvedNum.toNat ≤ m.totalPosPnl.toNat * m.resolvedNum.toNat :=
        Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp le)
    _ ≤ m.realizedPool.toNat * m.resolvedDen.toNat := covered
    _ = m.resolvedDen.toNat * m.realizedPool.toNat := Nat.mul_comm _ _
end End

/-! ## Portfolio -/
namespace Refresh
open Percolator.Core.Audit.PortfolioText

def SecondRefreshDoesNothing : Prop := ∀ r s : Call IxOp.refreshLeg, r.Happened → s.Happened →
  s.pid = r.pid → s.portfolio.key = r.portfolio.key → s.c = r.after → SameAccounts s.after r.after

theorem secondRefreshDoesNothing (means : UpToDateMeansNothingToDo) (after : UpToDateAfterwards) :
    SecondRefreshDoesNothing := by
  intro r s hr hs _ pfl chain
  have up := after r (.inl rfl) hr
  have again := (means s rfl hs).mp (by rw [chain, pfl]; exact up)
  rwa [chain] at again
end Refresh

end OldAuditPages

#eval LeanSVM.Verify.Hygiene.auditNamespace "OldAuditPages."
