import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.DslArith
import Percolator.Reward.Proofs.ScalarFacts
import Percolator.Reward.Proofs.StartEpochCall

/-!
# Percolator.Reward.Proofs.StartEpochChecks

Op 1 `StartEpoch`: what the checks of a successful run say about the accounts.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.StartEpoch

open Percolator.Reward.Proofs.Scalar (ofNat_eq_iff add_ok mulDiv_ok)

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open scoped LeanSVM.Verify LeanSVM.Verify.Query
open Percolator Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward.Records

/-- The market is still this reward's, stated on the accounts that the handler was given. -/
def Live (x : Query.Inputs (Fin 10)) : Prop :=
  (x.acct Start.market).owner = x.key Start.core ∧ (x.acct Start.market).data.size = Percolator.Rec.Market.size.toNat ∧
  byteArrayReadU32 (x.acct Start.market).data (0 : UInt64).toNat = MAGIC_MARKET ∧
  byteArrayReadPubkey (x.acct Start.market).data Percolator.Rec.Market.dexOff.toNat = x.key Start.dex ∧
  byteArrayReadU64 (x.acct Start.market).data Percolator.Rec.Market.marketIdOff.toNat = rewMarketId (x.acct
      Start.config).data ∧
  byteArrayReadPubkey (x.acct Start.market).data Percolator.Rec.Market.rewardRecipientOff.toNat = x.key Start.authority

instance (x : Query.Inputs (Fin 10)) : Decidable (Live x) := by unfold Live; infer_instance

theorem branch_eval {ι α : Type} {l : Nat} (q : Bool) (yes no : Query ι l α) (x : Query.Inputs ι) :
    (Query.branch q yes no).eval x = if q then yes.eval x else no.eval x := rfl

theorem market_ok {x : Query.Inputs (Fin 10)} {v : MarketRead} (h : marketRead.eval x = .ok v)
    (size : (x.acct Start.market).data.size < 2 ^ 64) :
    v.accrued = (if Live x then byteArrayReadU64 (x.acct Start.market).data
        Percolator.Rec.Market.rewardAccruedOff.toNat else 0) ∧
    (v.over = true ↔ ¬ Live x ∨ byteArrayRead (x.acct Start.market).data Percolator.Rec.Market.statusOff.toNat =
        STATUS_RESOLVED) := by
  unfold marketRead at h
  dsl_unpack marketRead at h
  simp only [branch_eval] at h
  split at h
  · next full =>
    dsl_unpack marketRead at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at full
    have sized := (ofNat_eq_iff size).mp full.2
    have live : (byteArrayReadU32 (x.acct Start.market).data (0 : UInt64).toNat == MAGIC_MARKET &&
        decide (byteArrayReadPubkey (x.acct Start.market).data Percolator.Rec.Market.dexOff.toNat = x.key Start.dex) &&
        byteArrayReadU64 (x.acct Start.market).data Percolator.Rec.Market.marketIdOff.toNat ==
          byteArrayReadU64 (x.acct Start.config).data Rec.Reward.marketIdOff.toNat &&
        decide (byteArrayReadPubkey (x.acct Start.market).data Percolator.Rec.Market.rewardRecipientOff.toNat =
          x.key Start.authority)) = true ↔ Live x := by
      simp only [Live, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨fun h => ⟨full.1, sized, h.1.1.1, h.1.1.2, h.1.2, h.2⟩,
        fun h => ⟨⟨⟨h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩⟩
    obtain ⟨accrued, first, over, second, done⟩ := h
    subst done
    by_cases ours : Live x
    · rw [ite_eq_left (live.mpr ours)] at first second
      change Except.ok (byteArrayReadU64 (x.acct Start.market).data Percolator.Rec.Market.rewardAccruedOff.toNat) =
          _ at first
      change Except.ok (byteArrayRead (x.acct Start.market).data Percolator.Rec.Market.statusOff.toNat ==
          STATUS_RESOLVED) = _ at second
      cases first
      cases second
      rw [ite_eq_left ours]
      simp only [ours, not_true_eq_false, false_or, beq_iff_eq]
      exact ⟨trivial, trivial⟩
    · rw [ite_eq_right (mt live.mp ours)] at first second
      change Except.ok 0 = _ at first
      change Except.ok true = _ at second
      cases first
      cases second
      exact ⟨(ite_eq_right ours).symm, fun _ => Or.inl ours, fun _ => rfl⟩
  · next short =>
    have dead : ¬ Live x := by
      intro live
      apply short
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨live.1, (ofNat_eq_iff size).mpr live.2.1⟩
    dsl_unpack marketRead at h
    obtain ⟨accrued, first, over, second, done⟩ := h
    subst done
    change Except.ok 0 = _ at first
    change Except.ok true = _ at second
    cases first
    cases second
    exact ⟨(ite_eq_right dead).symm, fun _ => Or.inl dead, fun _ => rfl⟩

/-- The bid that keeps the pot: the quotient, plus one if something is left over. -/
theorem ceil_ok {pot rate q : UInt64} (h : (Query.Scalar.mulDiv pot rate 1000000).eval = .ok q)
    (small : (pot.toNat * rate.toNat + 999999) / 1000000 < 2 ^ 64) :
    (if q * 1000000 = pot * rate then q else q + 1).toNat = (pot.toNat * rate.toNat + 999999) / 1000000 := by
  have quotient : q.toNat = pot.toNat * rate.toNat / 1000000 := mulDiv_ok h
  have exact : (q * 1000000 = pot * rate) ↔ pot.toNat * rate.toNat % 1000000 = 0 := by
    have left : (q * 1000000).toNat = q.toNat * 1000000 % 2 ^ 64 := UInt64.toNat_mul ..
    have right : (pot * rate).toNat = pot.toNat * rate.toNat % 2 ^ 64 := UInt64.toNat_mul ..
    rw [← UInt64.toNat_inj, left, right, quotient]
    generalize pot.toNat * rate.toNat = n
    omega
  split
  · next yes =>
    have rem := exact.mp yes
    rw [quotient]
    omega
  · next no =>
    have rem : pot.toNat * rate.toNat % 1000000 ≠ 0 := fun h => no (exact.mpr h)
    rw [UInt64.toNat_add]
    have one : (1 : UInt64).toNat = 1 := rfl
    rw [one, quotient]
    omega

/-- All of the pot's arithmetic, in natural numbers. -/
structure Priced (rollover claim minBatch rate slot slots previous : UInt64) (over : Bool) (b : StartPlan) :
    Prop where
  enough : 0 < rollover.toNat + claim.toNat ∧ (minBatch.toNat ≤ rollover.toNat + claim.toNat ∨ over = true)
  positive : 0 < b.pot.toNat
  pot : b.pot.toNat =
    if (over = true ∧ (rollover.toNat + claim.toNat < minBatch.toNat ∨ rollover.toNat + claim.toNat = 1)) ∨
      rate.toNat < 250000 then rollover.toNat + claim.toNat
    else Nat.min (rollover.toNat + claim.toNat) (MAX_VIRT_BIDS.toNat * 1000000 / rate.toNat)
  rest : b.rest.toNat + b.pot.toNat = rollover.toNat + claim.toNat
  virt : b.virtBids.toNat =
    if over = true ∧ (rollover.toNat + claim.toNat < minBatch.toNat ∨ rollover.toNat + claim.toNat = 1) then 0
    else (b.pot.toNat * rate.toNat + 999999) / 1000000
  virtSmall : b.virtBids.toNat ≤ MAX_VIRT_BIDS.toNat
  fits : rollover.toNat + claim.toNat < 2 ^ 64
  floor : b.pot.toNat * rate.toNat / 1000000 < 2 ^ 64
  endSlot : b.endSlot.toNat = slot.toNat + slots.toNat
  epochId : b.epochId.toNat = previous.toNat + 1

theorem priced {a : StartRead} {slot : UInt64} {b : StartPlan} (h : (startPlan a slot).eval = .ok b) :
    Priced a.rollover a.claim a.minBatch a.rate slot a.slots a.previous a.over b := by
  dsl_unpack startPlan at h
  obtain ⟨total, hTotal, enough, cap, hCap, positive, floor, hFloor, endSlot, hEnd, epochId, hId, rfl⟩ := h
  have hT := add_ok hTotal
  have hE := add_ok hEnd
  have hI := add_ok hId
  have pot : (if total ≤ cap then total else cap).toNat = Nat.min total.toNat cap.toNat := by
    by_cases le : total ≤ cap
    · rw [ite_eq_left le]
      exact (Nat.min_eq_left (UInt64.le_iff_toNat_le.mp le)).symm
    · rw [ite_eq_right le]
      exact (Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_le fun h => le (UInt64.le_iff_toNat_le.mpr h)))).symm
  have dusty : (a.over && (decide (total < a.minBatch) || total == 1)) = true ↔
      a.over = true ∧ (a.rollover.toNat + a.claim.toNat < a.minBatch.toNat ∨
        a.rollover.toNat + a.claim.toNat = 1) := by
    rw [← hT.1]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.lt_iff_toNat_lt]
    rw [← UInt64.toNat_inj]
    rfl
  have low : (a.rate < 250000) ↔ a.rate.toNat < 250000 := UInt64.lt_iff_toNat_lt
  have chosen : (a.over && (decide (total < a.minBatch) || total == 1) || decide (a.rate < 250000)) = true ↔
      (a.over = true ∧ (a.rollover.toNat + a.claim.toNat < a.minBatch.toNat ∨
        a.rollover.toNat + a.claim.toNat = 1)) ∨ a.rate.toNat < 250000 := by
    rw [Bool.or_eq_true, dusty, decide_eq_true_eq, low]
  have capped : (if total ≤ cap then total else cap).toNat =
      if (a.over = true ∧ (a.rollover.toNat + a.claim.toNat < a.minBatch.toNat ∨
          a.rollover.toNat + a.claim.toNat = 1)) ∨ a.rate.toNat < 250000 then a.rollover.toNat + a.claim.toNat
      else Nat.min (a.rollover.toNat + a.claim.toNat) (MAX_VIRT_BIDS.toNat * 1000000 / a.rate.toNat) := by
    rw [pot, ← hT.1]
    split at hCap
    · next yes =>
      cases hCap
      rw [ite_eq_left (hT.1 ▸ chosen.mp yes)]
      exact Nat.min_self _
    · next no =>
      rw [ite_eq_right (hT.1 ▸ fun h => no (chosen.mpr h)), mulDiv_ok hCap]
      rfl
  generalize hPot : (if total ≤ cap then total else cap) = won at capped positive hFloor ⊢
  have most : won.toNat < 2 ^ 64 := won.toNat_lt
  have bound : ¬ (a.over = true ∧ (a.rollover.toNat + a.claim.toNat < a.minBatch.toNat ∨
      a.rollover.toNat + a.claim.toNat = 1)) →
      (won.toNat * a.rate.toNat + 999999) / 1000000 ≤ MAX_VIRT_BIDS.toNat := by
    intro wet
    have top : MAX_VIRT_BIDS.toNat = 4611686018427387903 := by decide
    rw [top]
    by_cases slow : a.rate.toNat < 250000
    · have le : won.toNat * a.rate.toNat ≤ (2 ^ 64 - 1) * 249999 :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    · have le : won.toNat ≤ 4611686018427387903 * 1000000 / a.rate.toNat := by
        rw [capped, ite_eq_right (fun h => h.elim wet slow), top]
        exact Nat.min_le_right _ _
      have product := Nat.le_trans (Nat.mul_le_mul_right a.rate.toNat le) (Nat.div_mul_le_self _ _)
      omega
  have virt : (if (a.over && (decide (total < a.minBatch) || total == 1)) = true then (0 : UInt64)
      else if floor * 1000000 = won * a.rate then floor else floor + 1).toNat =
      if a.over = true ∧ (a.rollover.toNat + a.claim.toNat < a.minBatch.toNat ∨
        a.rollover.toNat + a.claim.toNat = 1) then 0 else (won.toNat * a.rate.toNat + 999999) / 1000000 := by
    by_cases dry : (a.over && (decide (total < a.minBatch) || total == 1)) = true
    · rw [ite_eq_left dry, ite_eq_left (dusty.mp dry)]
      rfl
    · have wet := fun h => dry (dusty.mpr h)
      rw [ite_eq_right dry, ite_eq_right wet]
      exact ceil_ok hFloor (Nat.lt_of_le_of_lt (bound wet) MAX_VIRT_BIDS.toNat_lt)
  have less : won ≤ total := by
    rw [← hPot]
    by_cases le : total ≤ cap
    · rw [ite_eq_left le]
      exact UInt64.le_refl _
    · rw [ite_eq_right le]
      exact UInt64.le_iff_toNat_le.mpr
        (Nat.le_of_lt (Nat.lt_of_not_le fun h => le (UInt64.le_iff_toNat_le.mpr h)))
  refine ⟨?_, UInt64.lt_iff_toNat_lt.mp positive, capped, ?_, virt, ?_, hT.2,
    mulDiv_ok hFloor ▸ floor.toNat_lt, hE.1, hI.1⟩
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at enough
    rw [← hT.1]
    exact ⟨UInt64.lt_iff_toNat_lt.mp enough.1, enough.2.imp (fun h => UInt64.le_iff_toNat_le.mp h) id⟩
  · rw [← hT.1, UInt64.toNat_sub_of_le _ _ less]
    exact Nat.sub_add_cancel (UInt64.le_iff_toNat_le.mp less)
  · rw [virt]
    split
    · exact Nat.zero_le _
    · next wet => exact bound wet

/-- What the read of a successful run checked, and what it returned. -/
structure Checked (x : Query.Inputs (Fin 10)) (a : StartRead) : Prop where
  active : byteArrayReadU64 (x.acct Start.config).data Rec.Reward.activeQuoteOff.toNat = 0
  core : x.key Start.core = rewPercProg (x.acct Start.config).data
  dex : x.key Start.dex = rewDex (x.acct Start.config).data
  market : x.key Start.market = rewMarket (x.acct Start.config).data
  quoteMint : x.key Start.quoteMint = rewQuoteMint (x.acct Start.config).data
  quoteVault : x.key Start.quoteVault = rewQuoteVault (x.acct Start.config).data
  token : x.key Start.token = splTokenProgId
  vaultOwner : byteArrayReadPubkey (x.acct Start.quoteVault).data 32 = x.key Start.authority
  notEscrow : x.key Start.dexVault ≠
    byteArrayReadPubkey (x.acct Start.config).data Rec.Reward.targetEscrowOff.toNat
  claim : a.claim = if Live x then byteArrayReadU64 (x.acct Start.market).data
      Percolator.Rec.Market.rewardAccruedOff.toNat else 0
  over : a.over = true ↔ ¬ Live x ∨ byteArrayRead (x.acct Start.market).data Percolator.Rec.Market.statusOff.toNat =
      STATUS_RESOLVED
  rollover : a.rollover = rewRollover (x.acct Start.config).data
  minBatch : a.minBatch = rewMinBatch (x.acct Start.config).data
  rate : a.rate = rewRate (x.acct Start.config).data
  slots : a.slots = rewEpochSlots (x.acct Start.config).data
  previous : a.previous = rewActiveEpochId (x.acct Start.config).data
  configKey : a.configKey = x.key Start.config
  epochKey : a.epochKey = x.key Start.epoch

theorem checked {x : Query.Inputs (Fin 10)} {a : StartRead} (h : startRead.eval x = .ok a)
    (size : (x.acct Start.market).data.size < 2 ^ 64) : Checked x a := by
  dsl_unpack startRead at h
  obtain ⟨active, core, dex, market, quoteMint, quoteVault, token, vaultOwner, notEscrow, m, hm, rfl⟩ := h
  have hM := market_ok hm size
  exact ⟨active, core, dex, market, quoteMint, quoteVault, (DslArith.pubkeyEq4_eq_true_iff _ _).mp token,
    vaultOwner, by simpa using notEscrow, hM.1, hM.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Percolator.Reward.Proofs.StartEpoch
