import Percolator.Reward.Impl.Module
import Percolator.Reward.Audit.Records
import LeanSVM.Verify.TransactionStepCpi
import LeanSVM.Verify.TransactionHandlerCall
import LeanSVM.Verify.DslPdaQueryCore

/-!
# Percolator.Reward.Audit.StartEpoch

Op 1 `StartEpoch`: open the next auction epoch. Anyone may call it, and whoever does picks the moment and so the last
slot. The pot is what was rolled over plus what the market has accrued for this reward, which the instruction claims
from Percolator with one call. That number is booked from the call's own data, so these sentences rest on two things:
the quote token is SPL Token, and the config's core program is Percolator, whose `ClaimReward` moves exactly the amount.
The blank record of this program that the caller passes becomes the epoch.
-/
namespace Percolator.Reward.Audit.StartEpoch
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward.Records

/-- One `StartEpoch`: an instruction of this program with its opcode, and what the chain holds. -/
structure Call where
  c : Chain
  pid : Pubkey
  sg : List Pubkey
  ix : ByteArray
  cpi : VerifyCpiHandler
  config : TxAccMeta
  epoch : TxAccMeta
  dex : TxAccMeta
  market : TxAccMeta
  authority : TxAccMeta
  quoteMint : TxAccMeta
  dexVault : TxAccMeta
  quoteVault : TxAccMeta
  token : TxAccMeta
  core : TxAccMeta
  rest : List TxAccMeta
  fits : AgaveTxBounds c
    (config :: epoch :: dex :: market :: authority :: quoteMint :: dexVault :: quoteVault :: token :: core ::
      rest) sg ix
  isStart : 0 < ix.size ∧ byteArrayRead ix 0 = 1
  rules : CpiPolicyNested pid cpi

namespace Call
variable (d : Call)
def metas : List TxAccMeta :=
  d.config :: d.epoch :: d.dex :: d.market :: d.authority :: d.quoteMint :: d.dexVault :: d.quoteVault :: d.token ::
    d.core :: d.rest
def run : SvmStep Unit := Handlers.dispatch ACC_MEM_LO (serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi)
def ok : Prop := LeanSVM.Verify.HandlerContract.Contract.succeeded d.run = true
def after : Chain := executeChainIxWithCpi d.c d.pid Handlers.dispatch d.metas d.sg d.ix d.cpi
/-- The calls that a successful run made. -/
def calls : List CpiCall := match d.run with
  | .ok _ s => s.cpiCalls
  | .err _ _ => []
def cfgData (c : Chain) : ByteArray := (c.acctOrEmpty d.config.key).data
def epochData (c : Chain) : ByteArray := (c.acctOrEmpty d.epoch.key).data
def marketData : ByteArray := (d.c.acctOrEmpty d.market.key).data
/-- The market is still this reward's: the core program's, of this DEX and market id, paying this reward. -/
def live : Prop := (d.c.acctOrEmpty d.market.key).owner = d.core.key ∧ d.marketData.size = MktOff.size.toNat ∧
  byteArrayReadU32 d.marketData MktOff.magic.toNat = MAGIC_MARKET ∧
  byteArrayReadPubkey d.marketData MktOff.dex.toNat = d.dex.key ∧
  byteArrayReadU64 d.marketData MktOff.marketId.toNat = rewMarketId (d.cfgData d.c) ∧
  byteArrayReadPubkey d.marketData MktOff.rewardRecipient.toNat = d.authority.key
instance : Decidable d.live := by
  unfold live
  infer_instance
/-- What is claimed now: all the market has accrued for this reward. -/
def claim : UInt64 := if d.live then byteArrayReadU64 d.marketData MktOff.rewardAccrued.toNat else 0
/-- Nothing more will accrue: the market is resolved, or is no longer this reward's. -/
def over : Prop := ¬ d.live ∨ byteArrayRead d.marketData MktOff.status.toNat = STATUS_RESOLVED
instance : Decidable d.over := by
  unfold over
  infer_instance
def total : Nat := (rewRollover (d.cfgData d.c)).toNat + d.claim.toNat
/-- A small last pot, which the first bid takes whole. -/
def dust : Prop := d.over ∧ (d.total < (rewMinBatch (d.cfgData d.c)).toNat ∨ d.total = 1)
instance : Decidable d.dust := by
  unfold dust
  infer_instance
/-- The largest pot whose reserve bid stays within `MAX_VIRT_BIDS`. Below a rate of 250000 every pot does. -/
def pot : Nat :=
  let rate := (rewRate (d.cfgData d.c)).toNat
  if d.dust ∨ rate < 250000 then d.total else min d.total (MAX_VIRT_BIDS.toNat * 1000000 / rate)
/-- The reserve bid, which keeps the whole pot from going to a tiny bid. -/
def virtBids : Nat := if d.dust then 0 else (d.pot * (rewRate (d.cfgData d.c)).toNat + 999999) / 1000000
end Call

/-- Bytes of the config that `StartEpoch` may change: the current epoch, its number, its pot and the rollover. -/
def cfgBytes (i : Nat) : Prop :=
  (RewOff.activeEpochAcc.toNat ≤ i ∧ i < RewOff.activeEpochAcc.toNat + 32) ∨
  (RewOff.activeEpochId.toNat ≤ i ∧ i < RewOff.rolloverQuote.toNat + 8 ∧
    ¬ (RewOff.pendingClaims.toNat ≤ i ∧ i < RewOff.pendingClaims.toNat + 8))

/-- 1. A new epoch is opened only for a reward with none running, in a blank record of this program, and only with the
    reward's own DEX, market, quote mint, quote vault and core program, and SPL Token. -/
def OnlyTheRewardsAccounts : Prop := ∀ d : Call, d.ok →
  let cfg := d.cfgData d.c
  (d.c.acctOrEmpty d.config.key).owner = d.pid ∧ cfg.size = RewOff.size.toNat ∧ rewMagic cfg = MAGIC_REWARD ∧
  rewActiveQuote cfg = 0 ∧ d.epoch.key ≠ d.config.key ∧
  (d.c.acctOrEmpty d.epoch.key).owner = d.pid ∧ (d.epochData d.c).size = EpochOff.size.toNat ∧
  epMagic (d.epochData d.c) = 0 ∧
  d.core.key = rewPercProg cfg ∧ d.dex.key = rewDex cfg ∧ d.market.key = rewMarket cfg ∧
  d.quoteMint.key = rewQuoteMint cfg ∧ d.quoteVault.key = rewQuoteVault cfg ∧ d.token.key = splTokenProgId ∧
  (d.c.acctOrEmpty d.quoteVault.key).owner = splTokenProgId ∧
  (d.c.acctOrEmpty d.quoteVault.key).splOwner = d.authority.key

/-- 2. If the market has accrued something for this reward, the instruction makes exactly one call: the core program's
    `ClaimReward` for all of it, from the DEX vault into the quote vault, signed by the reward authority. Otherwise it
    makes no call. -/
def ClaimsWhatAccrued : Prop := ∀ d : Call, d.ok →
  if d.claim = 0 then d.calls = []
  else ∃ made, d.calls = [made] ∧ made.Is d.core.key
    [(d.dex.key, true, false), (d.market.key, true, false), (d.authority.key, false, true),
      (d.quoteMint.key, false, false), (d.dexVault.key, true, false), (d.quoteVault.key, true, false),
      (d.token.key, false, false)]
    (IxOp.claimReward :: u64ToLeBytes d.claim)

/-- 3. The pot is what was rolled over plus what was claimed, and is not empty. It is enough for a batch, or nothing
    more will come. All of it is in the new epoch or rolls over again, and only the part above the price cap rolls
    over. -/
def PotIsConserved : Prop := ∀ d : Call, d.ok →
  0 < d.total ∧ ((rewMinBatch (d.cfgData d.c)).toNat ≤ d.total ∨ d.over) ∧ 0 < d.pot ∧
  (rewActiveQuote (d.cfgData d.after)).toNat = d.pot ∧
  (rewRollover (d.cfgData d.after)).toNat + d.pot = d.total

/-- 4. The record becomes the new epoch, all 112 bytes of it: of this reward, the next number, open from this slot
    for the reward's number of slots, with the pot, the reserve bid and no bids. The reward names it as current. -/
def OpensTheNextEpoch : Prop := ∀ d : Call, d.ok →
  let e := d.epochData d.after
  let cfg := d.cfgData d.c
  e.size = EpochOff.size.toNat ∧ epMagic e = MAGIC_EPOCH ∧ (∀ i, 4 ≤ i → i < 8 → byteArrayRead e i = 0) ∧
  epCfg e = d.config.key ∧ (epEpochId e).toNat = (rewActiveEpochId cfg).toNat + 1 ∧
  (epQuotePot e).toNat = d.pot ∧ (epVirtBids e).toNat = d.virtBids ∧ d.virtBids ≤ MAX_VIRT_BIDS.toNat ∧
  epTotalBids e = 0 ∧ epQuotePaid e = 0 ∧ epStartSlot e = d.c.slot ∧
  (epEndSlot e).toNat = d.c.slot.toNat + (rewEpochSlots cfg).toNat ∧ epClaimedQuote e = 0 ∧ epClaimedBids e = 0 ∧
  rewActiveEpochAcc (d.cfgData d.after) = d.epoch.key ∧ rewActiveEpochId (d.cfgData d.after) = epEpochId e

/-- 5. Of the config only the current epoch, its number and pot and the rollover change. The config and the epoch keep
    their lamports, owner and size. No account changes other than the config, the new epoch and, when something is
    claimed, the accounts that the call may write: what it does to them is Percolator's promise. -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok →
  (∀ i, ¬ cfgBytes i → byteArrayRead (d.cfgData d.after) i = byteArrayRead (d.cfgData d.c) i) ∧
  d.after.acctOrEmpty d.config.key = { d.c.acctOrEmpty d.config.key with data := d.cfgData d.after } ∧
  d.after.acctOrEmpty d.epoch.key = { d.c.acctOrEmpty d.epoch.key with data := d.epochData d.after } ∧
  (d.cfgData d.after).size = (d.cfgData d.c).size ∧ (d.epochData d.after).size = (d.epochData d.c).size ∧
  ∀ k, k ≠ d.config.key → k ≠ d.epoch.key →
    (d.claim ≠ 0 → k ∉ [d.dex.key, d.market.key, d.dexVault.key, d.quoteVault.key]) →
    d.after.acctOrEmpty k = d.c.acctOrEmpty k

/-- 6. A refused `StartEpoch` changes nothing. -/
def RefusalChangesNothing : Prop := ∀ d : Call, ¬ d.ok → d.after.accts = d.c.accts

/-- What the program asks of a `StartEpoch`. -/
structure Allowed (d : Call) : Prop where
  distinct : ((d.metas.take 10).map TxAccMeta.key).Nodup
  writable : ∀ k ∈ [d.config.key, d.epoch.key, d.quoteVault.key], metaIsWritable d.metas k = true
  funded : ∀ k ∈ [d.config.key, d.epoch.key, d.quoteVault.key], (d.c.acctOrEmpty k).lamports ≠ 0
  config : (d.c.acctOrEmpty d.config.key).owner = d.pid ∧ (d.cfgData d.c).size = RewOff.size.toNat ∧
    rewMagic (d.cfgData d.c) = MAGIC_REWARD ∧ rewActiveQuote (d.cfgData d.c) = 0
  blank : (d.c.acctOrEmpty d.epoch.key).owner = d.pid ∧ (d.epochData d.c).size = EpochOff.size.toNat ∧
    epMagic (d.epochData d.c) = 0
  accounts : d.core.key = rewPercProg (d.cfgData d.c) ∧ d.dex.key = rewDex (d.cfgData d.c) ∧
    d.market.key = rewMarket (d.cfgData d.c) ∧ d.quoteMint.key = rewQuoteMint (d.cfgData d.c) ∧
    d.quoteVault.key = rewQuoteVault (d.cfgData d.c) ∧ d.token.key = splTokenProgId
  vault : (d.c.acctOrEmpty d.quoteVault.key).owner = splTokenProgId ∧
    165 ≤ (d.c.acctOrEmpty d.quoteVault.key).data.size ∧
    (d.c.acctOrEmpty d.quoteVault.key).splOwner = d.authority.key
  /-- `["rewm", config]` at the bump the config stores. -/
  authority : LeanSVM.Verify.DslPdaQuery.pdaMatchesBytes [⟨⟨u32ToLeBytes TAG_REW_AUTH⟩⟩, ⟨⟨pubkeyToBytes d.config.key⟩⟩,
    ⟨⟨[byteArrayRead (d.cfgData d.c) RewOff.pdaBump.toNat]⟩⟩] d.pid d.authority.key = true
  /-- The sum fits, is not empty and is a batch (or nothing more will come); the pot is not empty, and the quotient
      for its reserve bid fits in 64 bits. -/
  pot : d.total < 2 ^ 64 ∧ 0 < d.total ∧ ((rewMinBatch (d.cfgData d.c)).toNat ≤ d.total ∨ d.over) ∧ 0 < d.pot ∧
    d.pot * (rewRate (d.cfgData d.c)).toNat / 1000000 < 2 ^ 64
  room : d.c.slot.toNat + (rewEpochSlots (d.cfgData d.c)).toNat < 2 ^ 64 ∧
    (rewActiveEpochId (d.cfgData d.c)).toNat + 1 < 2 ^ 64

/-- The instruction grants what the claim writes: the DEX, the market and the two vaults, none of them a program. -/
def Grants (d : Call) : Prop := d.claim ≠ 0 → ∀ k ∈ [d.dex.key, d.market.key, d.dexVault.key, d.quoteVault.key],
  metaIsWritable d.metas k = true ∧ (d.c.acctOrEmpty k).executable = false

/-- The core program accepts the claim, whatever the config and the epoch hold by then. This is a sentence about Core,
    about its Op 21 `ClaimReward` with this reward's authority as receiver: it is assumed here, not proved. -/
def CoreAccepts (d : Call) : Prop := d.claim ≠ 0 → ∀ c₁ : Chain,
  (∀ k, k ≠ d.config.key → k ≠ d.epoch.key → c₁.acctOrEmpty k = d.c.acctOrEmpty k) →
  Accepts d.cpi d.core.key (IxOp.claimReward :: u64ToLeBytes d.claim)
    [(d.dex.key, true, false), (d.market.key, true, false), (d.authority.key, false, true),
      (d.quoteMint.key, false, false), (d.dexVault.key, true, false), (d.quoteVault.key, true, false),
      (d.token.key, false, false)] c₁

/-- 7. It succeeds only if it is allowed. -/
def OnlyWhenAllowed : Prop := ∀ d : Call, d.ok → Allowed d

/-- 8. An allowed `StartEpoch` succeeds, if the instruction grants what the claim writes and the core program accepts
    the claim. -/
def WorksWhenAllowed : Prop := ∀ d : Call, Allowed d → Grants d → CoreAccepts d → d.ok

def Promises : Prop :=
  OnlyTheRewardsAccounts ∧ ClaimsWhatAccrued ∧ PotIsConserved ∧ OpensTheNextEpoch ∧ NothingElseChanges ∧
  RefusalChangesNothing ∧ OnlyWhenAllowed ∧ WorksWhenAllowed

end Percolator.Reward.Audit.StartEpoch
