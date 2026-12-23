import Percolator.Reward.Impl.Module
import Percolator.Reward.Audit.Records
import LeanSVM.Verify.TransactionStepCpi
import LeanSVM.Verify.TokenWords

/-!
# Percolator.Reward.Audit.SettleEpoch

Op 3 `SettleEpoch`: once an epoch is over, anyone can settle it. The bidders together get `Q * B / (B + V)` of the pot
`Q` for their `B` tokens, where `V` is the epoch's reserve bid, and SPL Token burns the `B` tokens. The rest of the pot
rolls over. Only rewards in burn mode 0 are accepted.

Bids are taken up to slot `endSlot - 1`, and settling starts at slot `endSlot`: no slot allows both. The chain's clock
never goes back, so nobody can bid into a settled epoch.

Risk for bidders. All tokens bid are burned, also when they buy nothing: if `Q * B < B + V` the bidders together get 0,
and a bid `b` with `Q * b < B + V` gets 0 when it is claimed.

Settling needs the escrow to hold the `B` tokens. That the escrow always holds at least the bids of the open epoch is a
sentence over all instructions of this program, not one about `SettleEpoch`; without it the epoch could never be settled
and its pot would be stuck. Rounding of the claims leaves dust in `pendingClaims` and in the quote vault for good, so the
vault holds at least what `cfg` records as open, not exactly that.
-/
namespace Percolator.Reward.Audit.SettleEpoch
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward.Records

/-- One `SettleEpoch`: an instruction of this program with its opcode, and what the chain holds. -/
structure Call where
  c : Chain
  pid : Pubkey
  sg : List Pubkey
  ix : ByteArray
  cpi : VerifyCpiHandler
  config : TxAccMeta
  epoch : TxAccMeta
  authority : TxAccMeta
  escrow : TxAccMeta
  mint : TxAccMeta
  token : TxAccMeta
  rest : List TxAccMeta
  fits : AgaveTxBounds c (config :: epoch :: authority :: escrow :: mint :: token :: rest) sg ix
  isSettle : 0 < ix.size ∧ byteArrayRead ix 0 = 3
  rules : CpiPolicyNested pid cpi

namespace Call
variable (d : Call)
def metas : List TxAccMeta := d.config :: d.epoch :: d.authority :: d.escrow :: d.mint :: d.token :: d.rest
def run : SvmStep Unit := Handlers.dispatch ACC_MEM_LO (serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi)
def ok : Prop := LeanSVM.Verify.HandlerContract.Contract.succeeded d.run = true
def after : Chain := executeChainIxWithCpi d.c d.pid Handlers.dispatch d.metas d.sg d.ix d.cpi
/-- The calls that a successful run made. -/
def calls : List CpiCall := match d.run with
  | .ok _ s => s.cpiCalls
  | .err _ _ => []
def cfgData (c : Chain) : ByteArray := (c.acctOrEmpty d.config.key).data
def epochData (c : Chain) : ByteArray := (c.acctOrEmpty d.epoch.key).data
/-- The pot. -/
def pot : UInt64 := epQuotePot (d.epochData d.c)
/-- All the tokens bid. -/
def bids : UInt64 := epTotalBids (d.epochData d.c)
def reserve : UInt64 := epVirtBids (d.epochData d.c)
/-- What the bidders together get. -/
def paid : Nat := d.pot.toNat * d.bids.toNat / (d.bids.toNat + d.reserve.toNat)
def rate : Nat := (rewRate (d.cfgData d.c)).toNat
/-- The rate for the next epoch. If the bids cover the reserve bid: what this epoch cleared at, in tokens per million
    quote, never above twice the old rate. From a quarter of the reserve bid: the old rate. Below that: half. -/
def newRate : Nat :=
  if d.reserve.toNat ≤ d.bids.toNat ∧ 0 < d.bids.toNat ∧ 0 < d.pot.toNat then
    Nat.min (Nat.min MAX_RATE_E6.toNat (2 * d.rate))
      (Nat.max MIN_RATE_E6.toNat (d.bids.toNat * 1000000 / d.pot.toNat))
  else if 0 < d.bids.toNat ∧ (d.reserve.toNat + 3) / 4 ≤ d.bids.toNat then
    Nat.min MAX_RATE_E6.toNat (Nat.max MIN_RATE_E6.toNat d.rate)
  else Nat.max MIN_RATE_E6.toNat (d.rate / 2)
end Call

/-- 1. An epoch is settled once, after its last slot: it is the one this reward names as current, it belongs to this
    reward, and it is not settled. The escrow and mint are the reward's, and the token program is SPL Token. -/
def OnlyAnEndedEpoch : Prop := ∀ d : Call, d.ok →
  let cfg := d.cfgData d.c
  let e := d.epochData d.c
  (d.c.acctOrEmpty d.config.key).owner = d.pid ∧ rewMagic cfg = MAGIC_REWARD ∧ rewBurnMode cfg = 0 ∧
  0 < (rewActiveQuote cfg).toNat ∧ rewActiveEpochAcc cfg = d.epoch.key ∧
  (d.c.acctOrEmpty d.epoch.key).owner = d.pid ∧ epMagic e = MAGIC_EPOCH ∧ epCfg e = d.config.key ∧
  epSettled e = 0 ∧ (epEndSlot e).toNat ≤ d.c.slot.toNat ∧
  d.escrow.key = rewTargetEscrow cfg ∧ d.mint.key = rewTargetMint cfg ∧ d.token.key = splTokenProgId ∧
  (d.c.acctOrEmpty d.escrow.key).owner = splTokenProgId

/-- 2. The bidders are owed their part of the pot, never more than all of it, and the rest rolls over. Nothing is
    created or lost: no pot stays open, and the pot becomes what is owed plus what rolls over. -/
def PotIsShared : Prop := ∀ d : Call, d.ok →
  let cfg := d.cfgData d.c
  let cfg' := d.cfgData d.after
  d.paid ≤ d.pot.toNat ∧ (epQuotePaid (d.epochData d.after)).toNat = d.paid ∧ rewActiveQuote cfg' = 0 ∧
  (rewPending cfg').toNat = (rewPending cfg).toNat + d.paid ∧
  (rewRollover cfg').toNat + d.paid = (rewRollover cfg).toNat + d.pot.toNat

/-- 3. If tokens were bid, the instruction makes exactly one call: SPL Token's `Burn` of all of them from the escrow,
    signed by the reward authority, and `B` leaves the escrow and the supply. Otherwise it makes no call. -/
def BurnsTheBids : Prop := ∀ d : Call, d.ok →
  if d.bids = 0 then d.calls = []
  else (∃ made, d.calls = [made] ∧ made.Is d.token.key
      [(d.escrow.key, true, false), (d.mint.key, true, false), (d.authority.key, false, true)]
      (8 :: u64ToLeBytes d.bids)) ∧
    Burned d.c d.after d.mint.key d.escrow.key d.authority.key d.bids

/-- 4. The epoch becomes settled. It keeps its magic, and after its first eight bytes only what the bidders are owed
    changes. -/
def RecordsTheSettlement : Prop := ∀ d : Call, d.ok →
  let e := d.epochData d.c
  let e' := d.epochData d.after
  epSettled e' = 1 ∧ epMagic e' = epMagic e ∧
  ∀ i, 8 ≤ i → i < EpochOff.quotePaid.toNat ∨ EpochOff.quotePaid.toNat + 8 ≤ i → byteArrayRead e' i = byteArrayRead e i

/-- 5. The next epoch's rate is the one above; without any bid it is always the halved one. From a rate within its bounds it stays within them, and it never more
    than doubles. -/
def SetsTheNextRate : Prop := ∀ d : Call, d.ok →
  (rewRate (d.cfgData d.after)).toNat = d.newRate ∧
  (MIN_RATE_E6.toNat ≤ d.rate → d.rate ≤ MAX_RATE_E6.toNat →
    MIN_RATE_E6.toNat ≤ d.newRate ∧ d.newRate ≤ MAX_RATE_E6.toNat ∧ d.newRate ≤ 2 * d.rate)

/-- Bytes of the config that `SettleEpoch` may change: the rate, the open pot, the rollover and what is owed. -/
def cfgBytes (i : Nat) : Prop :=
  (RewOff.reserveRateE6.toNat ≤ i ∧ i < RewOff.reserveRateE6.toNat + 8) ∨
  (RewOff.activeQuote.toNat ≤ i ∧ i < RewOff.pendingClaims.toNat + 8)

/-- 6. Of the config only those four numbers change. The config and the epoch keep their lamports, owner and size. No
    account changes other than the config, the epoch and, when
    tokens were bid, the escrow and the mint, which sentence 3 describes. -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok →
  (∀ i, ¬ cfgBytes i → byteArrayRead (d.cfgData d.after) i = byteArrayRead (d.cfgData d.c) i) ∧
  d.after.acctOrEmpty d.config.key = { d.c.acctOrEmpty d.config.key with data := d.cfgData d.after } ∧
  d.after.acctOrEmpty d.epoch.key = { d.c.acctOrEmpty d.epoch.key with data := d.epochData d.after } ∧
  (d.cfgData d.after).size = (d.cfgData d.c).size ∧ (d.epochData d.after).size = (d.epochData d.c).size ∧
  ∀ k, k ≠ d.config.key → k ≠ d.epoch.key → (d.bids ≠ 0 → k ≠ d.escrow.key ∧ k ≠ d.mint.key) →
    d.after.acctOrEmpty k = d.c.acctOrEmpty k

/-- 7. A refused `SettleEpoch` changes nothing. -/
def RefusalChangesNothing : Prop := ∀ d : Call, ¬ d.ok → d.after.accts = d.c.accts

def Promises : Prop :=
  OnlyAnEndedEpoch ∧ PotIsShared ∧ BurnsTheBids ∧ RecordsTheSettlement ∧ SetsTheNextRate ∧ NothingElseChanges ∧
  RefusalChangesNothing

end Percolator.Reward.Audit.SettleEpoch
