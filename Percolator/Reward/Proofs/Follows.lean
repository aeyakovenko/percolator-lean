import Percolator.Reward.Audit.InitReward
import Percolator.Reward.Audit.StartEpoch
import Percolator.Reward.Proofs.Fields
import Percolator.Reward.Proofs.InitRewardSeen

/-!
# Percolator.Reward.Proofs.Follows

Sentences that are not on a page, because they follow from sentences that are. Each theorem `…_of` here takes those
sentences as its premises.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.Follows

open LeanSVM LeanSVM.Verify Percolator.Reward Percolator.Reward.Records

namespace InitReward
open Percolator.Reward.Audit.InitReward

/-- A reward is set up once, by the config's own key: the config signs, is this program's, has the size of a config
    and was never used. -/
def SetUpOnce : Prop := ∀ d : Call, d.ok →
  d.config.signed ∧ d.config.writable ∧ d.config.old.owner = d.pid ∧ d.config.before.size = RewOff.size.toNat ∧
  rewMagic d.config.before = 0

/-- The market is real for the recorded core program: dex and market are its records, the market uses this dex, the
    dex quotes in the quote mint, and the market pays its reward to the reward authority, which is this program's
    address for `["rewm", config]`.
    The market's admin does not sign, and does not need to: the market already names this config's authority as the one
    it pays, so a stranger's config never gets this reward. -/
def MarketPaysThisReward : Prop := ∀ d : Call, d.ok →
  d.dex.old.owner = d.core.key ∧ d.dex.old.data.size = Percolator.Rec.Dex.size.toNat ∧
    byteArrayReadU32 d.dex.old.data 0 = Percolator.Rec.Dex.marker ∧
  d.market.old.owner = d.core.key ∧ d.market.old.data.size = Percolator.Rec.Market.size.toNat ∧
    byteArrayReadU32 d.market.old.data 0 = Percolator.Rec.Market.marker ∧
  d.market.before.dex = d.dex.key ∧ d.dex.before.quoteMint = d.quoteMint.key ∧
  d.market.before.rewardRecipient = d.authority.key ∧ AtCanonical d.seeds d.pid d.authority.key

/-- Nothing is in the reward's two token accounts, and only the reward can move what will be: the quote vault and the
    target escrow are two different, empty SPL Token accounts of their mints, owned by the reward authority. The token
    program is SPL Token. -/
def VaultsAreEmpty : Prop := ∀ d : Call, d.ok →
  TokenProgramAllowed d.token.key ∧ d.quoteVault.key ≠ d.targetEscrow.key ∧
  EmptyVault d.quoteVault.old d.quoteMint.key d.authority.key ∧
  EmptyVault d.targetEscrow.old d.targetMint.key d.authority.key

/-- The mints are real. Nobody can freeze the target token. The quote mint has a freeze authority only if the dex allows that. -/
def MintsAreUsable : Prop := ∀ d : Call, d.ok →
  IsMint d.quoteMint.old ∧ IsMint d.targetMint.old ∧ NoFreeze d.targetMint.old ∧
  (NoFreeze d.quoteMint.old ∨ d.dex.before.allowFreeze = 1)

/-- The four numbers are within their limits. -/
def NumbersInRange : Prop := ∀ d : Call, d.ok → LimitsOk d.epochSlots d.minBatch d.rate d.minRate

/-- A setup that works has exactly ten accounts, not fewer or more, and at least 33 bytes of data. -/
def NothingLeftOutBefore : Prop :=
  (∀ d : Call, d.ok → d.metas.length = 10 ∧ 33 ≤ d.ix.size) ∧ Call.ExactlyThisManyAccounts

/-- What a setup needs. NARROWER than what is accepted only in `usual`. -/
structure ReadyBefore (d : Call) : Prop where
  usual : d.metas.length = 10 ∧ d.Distinct ∧ 33 ≤ d.ix.size
  /-- Every account that is read has lamports, as every account on the chain does. -/
  funded : ∀ a ∈ [d.dex.old, d.market.old, d.quoteMint.old, d.quoteVault.old, d.targetMint.old,
    d.targetEscrow.old], a.lamports ≠ 0
  config : d.config.signed ∧ d.config.writable ∧ d.config.old.owner = d.pid ∧ d.config.old.lamports ≠ 0 ∧
    d.config.before.size = RewOff.size.toNat ∧ rewMagic d.config.before = 0
  dex : d.dex.old.owner = d.core.key ∧ d.dex.old.data.size = Percolator.Rec.Dex.size.toNat ∧
    byteArrayReadU32 d.dex.old.data 0 = Percolator.Rec.Dex.marker ∧
    d.dex.before.quoteMint = d.quoteMint.key
  market : d.market.old.owner = d.core.key ∧ d.market.old.data.size = Percolator.Rec.Market.size.toNat ∧
    byteArrayReadU32 d.market.old.data 0 = Percolator.Rec.Market.marker ∧ d.market.before.dex = d.dex.key ∧
    d.market.before.rewardRecipient = d.authority.key
  authority : AtCanonical d.seeds d.pid d.authority.key
  vaults : TokenProgramAllowed d.token.key ∧ EmptyVault d.quoteVault.old d.quoteMint.key d.authority.key ∧
    EmptyVault d.targetEscrow.old d.targetMint.key d.authority.key ∧ d.quoteVault.old.splIsNative = 0 ∧
    (d.targetEscrow.old.splIsNative ≠ 0 ↔ d.targetMint.key = wrappedSol)
  mints : IsMint d.quoteMint.old ∧ IsMint d.targetMint.old ∧ NoFreeze d.targetMint.old ∧
    (NoFreeze d.quoteMint.old ∨ d.dex.before.allowFreeze = 1)
  numbers : LimitsOk d.epochSlots d.minBatch d.rate d.minRate

/-- A setup that is ready is never refused. -/
def SetUpWorks : Prop := ∀ d : Call, ReadyBefore d → d.ok

theorem setUpOnce_of (only : OnlyIf) : SetUpOnce := fun d ok => (only d ok).config

theorem marketPaysThisReward_of (only : OnlyIf) : MarketPaysThisReward := fun d ok => by
  have all := only d ok
  obtain ⟨dexOwner, dexSize, dexMarker, quote⟩ := all.dex
  obtain ⟨owner, size, marker, uses, recipient⟩ := all.market
  exact ⟨dexOwner, dexSize, dexMarker, owner, size, marker, uses, quote, recipient, all.authority⟩

theorem vaultsAreEmpty_of (only : OnlyIf) : VaultsAreEmpty := fun d ok => by
  obtain ⟨token, apart, quote, escrow, _⟩ := (only d ok).vaults
  exact ⟨token, apart, quote, escrow⟩

theorem mintsAreUsable_of (only : OnlyIf) : MintsAreUsable := fun d ok => (only d ok).mints

theorem numbersInRange_of (only : OnlyIf) : NumbersInRange := fun d ok => (only d ok).numbers

theorem nothingLeftOut_of (only : OnlyIf) (ten : Audit.InitReward.NothingLeftOut) : NothingLeftOutBefore :=
  ⟨fun d ok => (only d ok).lengths, ten⟩

theorem setUpWorks_of (works : Audit.InitReward.SetUpWorks) : SetUpWorks := fun d R => by
  obtain ⟨signed, writable, owner, live, size, blank⟩ := R.config
  refine works d
    { lengths := ⟨R.usual.1, R.usual.2.2⟩, distinct := R.usual.2.1, funded := fun a listed => ?_
      config := ⟨signed, writable, owner, size, blank⟩, dex := R.dex, market := R.market, authority := R.authority
      vaults := ⟨R.vaults.1, d.apart_of_distinct R.usual.1 R.usual.2.1 (i := 6) (j := 8) (by decide), R.vaults.2⟩
      mints := R.mints, numbers := R.numbers }
  rcases List.mem_cons.mp listed with rfl | rest
  · exact live
  · exact R.funded a rest

end InitReward

namespace StartEpoch
open Percolator.Reward.Audit.StartEpoch

/-- A market that was closed and created again at the same address has a new number. The old reward claims nothing
    from it: with another number than the one recorded at setup, no call is made. -/
def NothingFromAnotherMarket : Prop := ∀ d : Call, d.ok →
  d.market.before.marketId ≠ d.config.before.marketId → d.calls = []

theorem nothingFromAnotherMarket_of (claims : Audit.StartEpoch.ClaimsWhatAccrued) : NothingFromAnotherMarket :=
  fun d ok other => by
    have zero : d.claim = 0 := ite_eq_right fun live => other live.2.2.2.2.1
    have made := claims d ok
    rwa [ite_eq_left zero] at made

end StartEpoch

end Percolator.Reward.Proofs.Follows

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.Follows.InitReward.setUpOnce_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.Follows.InitReward.marketPaysThisReward_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.Follows.InitReward.vaultsAreEmpty_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.Follows.InitReward.mintsAreUsable_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.Follows.InitReward.numbersInRange_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.Follows.InitReward.nothingLeftOut_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.Follows.InitReward.setUpWorks_of"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.Follows.StartEpoch.nothingFromAnotherMarket_of"
