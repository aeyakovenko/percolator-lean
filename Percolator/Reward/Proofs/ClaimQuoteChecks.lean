import Percolator.Reward.Proofs.ScalarFacts
import Percolator.Reward.Proofs.ClaimQuoteCall

/-!
# Percolator.Reward.Proofs.ClaimQuoteChecks

Op 4 `ClaimQuote`: what the checks of a successful run say about the accounts, and the arithmetic of its plan.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.ClaimQuote

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open scoped LeanSVM.Verify LeanSVM.Verify.Query
open Percolator Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Proofs.Scalar (add_ok mulDiv_ok)

/-- What the read of a successful run checked, and what it returned. -/
structure Checked (x : Query.Inputs (Fin 9)) (a : ClaimRead) : Prop where
  parent : epCfg (x.acct Claim.epoch).data = x.key Claim.config
  settled : epSettled (x.acct Claim.epoch).data = 1
  reward : bidCfg (x.acct Claim.receipt).data = x.key Claim.config
  epoch : bidEpochAcc (x.acct Claim.receipt).data = x.key Claim.epoch
  bidder : bidBidder (x.acct Claim.receipt).data = x.key Claim.bidder
  number : bidEpochId (x.acct Claim.receipt).data = epEpochId (x.acct Claim.epoch).data
  vault : x.key Claim.vault = rewQuoteVault (x.acct Claim.config).data
  mint : x.key Claim.quoteMint = rewQuoteMint (x.acct Claim.config).data
  token : x.key Claim.token = splTokenProgId
  read : a = { pot := epQuotePot (x.acct Claim.epoch).data,
               virtBids := epVirtBids (x.acct Claim.epoch).data,
               total := epTotalBids (x.acct Claim.epoch).data,
               bid := bidAmount (x.acct Claim.receipt).data,
               pending := rewPending (x.acct Claim.config).data,
               epochId := epEpochId (x.acct Claim.epoch).data,
               decimals := byteArrayRead (x.acct Claim.config).data Rec.Reward.quoteDecimalsOff.toNat,
               bump := byteArrayRead (x.acct Claim.config).data Rec.Reward.pdaBumpOff.toNat }

theorem checked {x : Query.Inputs (Fin 9)} {a : ClaimRead} (h : claimRead.eval x = .ok a) : Checked x a := by
  dsl_unpack claimRead at h
  obtain ⟨parent, settled, reward, epoch, bidder, number, vault, mint, token, rfl⟩ := h
  exact ⟨parent, settled, reward, epoch, bidder, number, vault, mint,
    (LeanSVM.Verify.DslArith.pubkeyEq4_eq_true_iff _ _).mp token, rfl⟩

/-- The plan of a successful run. -/
structure Priced (a : ClaimRead) (b : ClaimPlan) : Prop where
  pay : b.pay.toNat = if a.total = 0 then 0 else a.pot.toNat * a.bid.toNat / (a.total.toNat + a.virtBids.toNat)
  owed : b.pending.toNat + b.pay.toNat = a.pending.toNat
  virt : a.total.toNat + a.virtBids.toNat < 2 ^ 64

theorem priced {a : ClaimRead} {slot : UInt64} {b : ClaimPlan} (h : (claimPlan a slot).eval = .ok b) :
    Priced a b := by
  dsl_unpack claimPlan at h
  obtain ⟨bids, hBids, pay, hPay, pending, ⟨least, rfl⟩, rfl⟩ := h
  have hB := add_ok hBids
  have zero : (0 : UInt64).toNat = 0 := rfl
  refine ⟨?_, ?_, hB.2⟩
  · dsimp only
    split at hPay
    · next none =>
      cases hPay
      rw [ite_eq_left none, zero]
    · next some_ => rw [ite_eq_right some_, mulDiv_ok hPay, hB.1]
  · dsimp only
    rw [UInt64.toNat_sub_of_le _ _ least]
    have := UInt64.le_iff_toNat_le.mp least
    omega

end Percolator.Reward.Proofs.ClaimQuote
