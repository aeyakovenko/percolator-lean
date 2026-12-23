import LeanSVM.Verify.DslAuto
import Percolator.Reward.Impl.SubmitBidDsl

/-!
# Percolator.Reward.Proofs.SubmitBidChecks

Op 2 `SubmitBid`: what the checks of a successful run say about the accounts.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.SubmitBid

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open scoped LeanSVM.Verify LeanSVM.Verify.Query
open Percolator Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward

/-- What a successful bid checked and priced, stated on the accounts it was given. -/
structure Checked (x : Query.Inputs (Fin 8)) (slot : UInt64) (a : BidRead) (b : BidPlan) : Prop where
  quote : 0 < byteArrayReadU64 (x.acct Bid.config).data Rec.Reward.activeQuoteOff.toNat
  current : x.key Bid.epoch = byteArrayReadPubkey (x.acct Bid.config).data Rec.Reward.activeEpochAccOff.toNat
  parent : byteArrayReadPubkey (x.acct Bid.epoch).data Rec.Epoch.cfgOff.toNat = x.key Bid.config
  unsettled : byteArrayRead (x.acct Bid.epoch).data Rec.Epoch.settledOff.toNat = 0
  escrow : x.key Bid.escrow = byteArrayReadPubkey (x.acct Bid.config).data Rec.Reward.targetEscrowOff.toNat
  mint : x.key Bid.mint = byteArrayReadPubkey (x.acct Bid.config).data Rec.Reward.targetMintOff.toNat
  token : x.key Bid.token = byteArrayReadPubkey (x.acct Bid.config).data Rec.Reward.targetTokProgOff.toNat
  positive : 0 < byteArrayReadU64 x.ix 1
  before : slot < byteArrayReadU64 (x.acct Bid.epoch).data Rec.Epoch.endSlotOff.toNat
  receipt : if byteArrayReadU32 (x.acct Bid.receipt).data 0 = 0 then x.signer Bid.receipt = true
    else byteArrayReadU32 (x.acct Bid.receipt).data 0 = Rec.Bid.marker ∧
      byteArrayReadPubkey (x.acct Bid.receipt).data Rec.Bid.cfgOff.toNat = x.key Bid.config ∧
      byteArrayReadPubkey (x.acct Bid.receipt).data Rec.Bid.epochAccOff.toNat = x.key Bid.epoch ∧
      byteArrayReadPubkey (x.acct Bid.receipt).data Rec.Bid.bidderOff.toNat = x.key Bid.bidder ∧
      byteArrayReadU64 (x.acct Bid.receipt).data Rec.Bid.epochIdOff.toNat =
        byteArrayReadU64 (x.acct Bid.epoch).data Rec.Epoch.epochIdOff.toNat
  total : b.total.toNat = (byteArrayReadU64 (x.acct Bid.epoch).data Rec.Epoch.totalBidsOff.toNat).toNat +
    (byteArrayReadU64 x.ix 1).toNat
  room : b.total.toNat + (byteArrayReadU64 (x.acct Bid.epoch).data Rec.Epoch.virtBidsOff.toNat).toNat < 2 ^ 64
  counted : b.counted.toNat = (if byteArrayReadU32 (x.acct Bid.receipt).data 0 = 0 then 0
      else (byteArrayReadU64 (x.acct Bid.receipt).data Rec.Bid.amountOff.toNat).toNat) + (byteArrayReadU64 x.ix 1).toNat
  read : a = { amount := byteArrayReadU64 x.ix 1,
               unused := byteArrayReadU32 (x.acct Bid.receipt).data 0 == 0,
               head := byteArrayReadU64 (x.acct Bid.receipt).data 0,
               counted := byteArrayReadU64 (x.acct Bid.receipt).data Rec.Bid.amountOff.toNat,
               total := byteArrayReadU64 (x.acct Bid.epoch).data Rec.Epoch.totalBidsOff.toNat,
               virtBids := byteArrayReadU64 (x.acct Bid.epoch).data Rec.Epoch.virtBidsOff.toNat,
               endSlot := byteArrayReadU64 (x.acct Bid.epoch).data Rec.Epoch.endSlotOff.toNat,
               epochId := byteArrayReadU64 (x.acct Bid.epoch).data Rec.Epoch.epochIdOff.toNat,
               decimals := byteArrayRead (x.acct Bid.config).data Rec.Reward.targetDecimalsOff.toNat,
               configKey := x.key Bid.config, epochKey := x.key Bid.epoch, bidderKey := x.key Bid.bidder }

theorem add_ok {p q r : UInt64} (h : (Query.Scalar.add p q).eval = .ok r) :
    r.toNat = p.toNat + q.toNat ∧ p.toNat + q.toNat < 2 ^ 64 := by
  change (if p.toNat + q.toNat < 2 ^ 64 then Except.ok (p + q) else .error Err.arithmeticOverflow) = .ok r at h
  split at h
  · next fits =>
    cases h
    exact ⟨by rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits], fits⟩
  · cases h

theorem branch_eval {ι α : Type} {l : Nat} (q : Bool) (yes no : Query ι l α) (x : Query.Inputs ι) :
    (Query.branch q yes no).eval x = if q then yes.eval x else no.eval x := rfl

theorem checked {x : Query.Inputs (Fin 8)} {slot : UInt64} {a : BidRead} {b : BidPlan}
    (hRead : bidRead.eval x = .ok a) (hComp : (bidCount a slot).eval = .ok b) : Checked x slot a b := by
  dsl_unpack bidRead at hRead
  dsl_unpack bidCount at hComp
  obtain ⟨quote, current, parent, unsettled, escrow, mint, token, positive, branched, rfl⟩ := hRead
  obtain ⟨before, total, hTotal, virt, hVirt, counted, hCounted, rfl⟩ := hComp
  simp only [UInt64.toNat_zero] at branched hCounted ⊢
  have hT := add_ok hTotal
  have hV := add_ok hVirt
  have hC := add_ok hCounted
  have receipt : if byteArrayReadU32 (x.acct Bid.receipt).data 0 = 0 then x.signer Bid.receipt = true
      else byteArrayReadU32 (x.acct Bid.receipt).data 0 = Rec.Bid.marker ∧
        byteArrayReadPubkey (x.acct Bid.receipt).data Rec.Bid.cfgOff.toNat = x.key Bid.config ∧
        byteArrayReadPubkey (x.acct Bid.receipt).data Rec.Bid.epochAccOff.toNat = x.key Bid.epoch ∧
        byteArrayReadPubkey (x.acct Bid.receipt).data Rec.Bid.bidderOff.toNat = x.key Bid.bidder ∧
        byteArrayReadU64 (x.acct Bid.receipt).data Rec.Bid.epochIdOff.toNat =
          byteArrayReadU64 (x.acct Bid.epoch).data Rec.Epoch.epochIdOff.toNat := by
    by_cases unused : byteArrayReadU32 (x.acct Bid.receipt).data 0 = 0
    · rw [ite_eq_left unused]
      simp only [branch_eval, unused, beq_self_eq_true, ↓reduceIte] at branched
      dsl_unpack bidRead at branched
      exact branched
    · rw [ite_eq_right unused]
      simp only [branch_eval, beq_eq_false_iff_ne.mpr unused, Bool.false_eq_true, ↓reduceIte] at branched
      dsl_unpack bidRead at branched
      exact branched
  refine ⟨quote, current, parent, unsettled, escrow, mint, token, positive, before, receipt, hT.1, hT.1 ▸ hV.2, ?_, rfl⟩
  rw [hC.1]
  by_cases unused : byteArrayReadU32 (x.acct Bid.receipt).data 0 = 0
  · simp only [unused, beq_self_eq_true, ↓reduceIte, UInt64.toNat_zero]
    rfl
  · simp only [beq_eq_false_iff_ne.mpr unused, unused, Bool.false_eq_true, ↓reduceIte]
    rfl

end Percolator.Reward.Proofs.SubmitBid
