import Percolator.Reward.Impl.Module
import Percolator.Reward.Records
import Percolator.Reward.Audit.InitReward
import LeanSVM.Verify.UnwrapAccepted
import LeanSVM.Verify.BurnAccepted
import LeanSVM.Verify.TokenWords
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.DslPdaQueryCore

/-!
# Percolator.Reward.Audit.SettleEpoch

Op 3 `SettleEpoch`: once an epoch is over, anyone can settle it. The bidders together get `Q * B / (B + V)` of the pot
`Q` for their `B` tokens, where `V` is the epoch's reserve bid, and the `B` tokens are destroyed. The rest of the pot
rolls over.

A project's own token is burned, and its supply falls. Wrapped SOL is unwrapped and sent to the incinerator
(1nc1nerator11111111111111111111111111111111), where Solana destroys it: nobody has the key of that address.

Accounts, exactly these: config, epoch, reward authority, escrow, burn account, token program. Data: `[3]`. The burn
account is the target mint, or for wrapped SOL the incinerator itself, which need not exist.

Nobody has to sign: anybody may settle an epoch that is over, so nobody can hold it back. An epoch without bids always
settles, whatever its reserve bid: nobody is owed anything and the whole pot rolls over.

Bids are taken up to slot `endSlot - 1`, and settling starts at slot `endSlot`: no slot allows both. The chain's clock
never goes back, so nobody can bid into a settled epoch.

Risk for bidders. All tokens bid are destroyed, also when they buy nothing: if `Q * B < B + V` the bidders together get
0, and a bid `b` with `Q * b < B + V` gets 0 when it is claimed.

Rounding of the claims leaves dust in `pendingClaims` and in the quote vault for good, so the vault holds at least what
`cfg` records as open, not exactly that.

Settling needs the escrow to hold the `B` tokens, and two sums of quote to fit in 64 bits (`Allowed.room`). That both
are so, on a chain that the money sentences of `Audit/History.lean` cover, is `NeverStuck`.

When nothing was bid, nothing is destroyed and no call is made; the authority's address is checked all the same. A
refused call changes nothing: the runtime ensures it.
-/
set_option autoImplicit false

namespace Percolator.Reward.Audit.SettleEpoch
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator.Reward Percolator.Reward.Handlers

svm_call Call accounts Settle entry dispatch opcode 3 records config : Rec.Reward, epoch : Rec.Epoch

/-- The address that Solana empties at the end of every block. -/
def incinerator : Pubkey := ⟨0x6011348d72903300, 0xdb00ffbf11c9bd79, 0xa69cf7cccd2e4dd4, 0x00000000e13800e1⟩

/-- ASSUMED of the incinerator before an `UnwrapLamports` of `amount` to it, as it is on Solana: nobody holds its key,
    so no program and no data can come there, and Solana empties it at the end of every block, so it has room. -/
def IncineratorInOrder (c : Chain) (amount : UInt64) : Prop :=
  let a := c.acctOrEmpty incinerator
  a.executable = false ∧ a.data.size ≤ MAX_PERMITTED_DATA_LENGTH ∧ a.lamports.toNat + amount.toNat < 2 ^ 64

/-- The burn account of a reward whose bids are in `target`. -/
def burnAccount (target : Pubkey) : Pubkey := if target = InitReward.wrappedSol then incinerator else target

/-- The bids of the reward are wrapped SOL. -/
def Call.sol (d : Call) : Prop := d.config.before.targetMint = InitReward.wrappedSol
instance (d : Call) : Decidable d.sol := by
  unfold Call.sol
  infer_instance

/-- What the bidders together get. -/
def Call.paid (d : Call) : Nat :=
  d.epoch.before.pot.toNat * d.epoch.before.totalBids.toNat /
    (d.epoch.before.totalBids.toNat + d.epoch.before.virtBids.toNat)

/-- The rate for the next epoch. If the bids cover the reserve bid: what this epoch cleared at, in tokens per million
    quote, never above twice the old rate. From a quarter of the reserve bid: the old rate. Below that: half.
    Never below the lowest rate of the reward. -/
def Call.newRate (d : Call) : Nat :=
  let pot := d.epoch.before.pot.toNat
  let bids := d.epoch.before.totalBids.toNat
  let reserve := d.epoch.before.virtBids.toNat
  let rate := d.config.before.rate.toNat
  let lowest := d.config.before.minRate.toNat
  if reserve ≤ bids ∧ 0 < bids ∧ 0 < pot then
    Nat.min (Nat.min MAX_RATE_E6.toNat (2 * rate)) (Nat.max lowest (bids * 1000000 / pot))
  else if 0 < bids ∧ (reserve + 3) / 4 ≤ bids then (if rate < lowest then lowest else Nat.min MAX_RATE_E6.toNat rate)
  else Nat.max lowest (rate / 2)

/-! ### When it works -/

/-- No account is passed twice; the reward is open with this epoch, which is this reward's, not settled and over; the
    escrow is the reward's and the burn account is `burnAccount`; the token program is SPL Token; the authority is
    `["rewm", config]`. -/
structure Call.Allowed (d : Call) : Prop where
  count : d.metas.length = Settle.count
  distinct : d.Distinct
  writable : d.config.writable ∧ d.epoch.writable ∧ d.escrow.writable
  config : IsRecord d.config.old d.pid Rec.Reward.size Rec.Reward.marker ∧
    0 < d.config.before.activeQuote.toNat ∧ d.config.before.activeEpochAcc = d.epoch.key
  epoch : IsRecord d.epoch.old d.pid Rec.Epoch.size Rec.Epoch.marker ∧ d.epoch.before.cfg = d.config.key ∧
    d.epoch.before.settled = 0 ∧ d.epoch.before.endSlot.toNat ≤ d.c.slot.toNat
  accounts : d.escrow.key = d.config.before.targetEscrow ∧
    d.burnTo.key = burnAccount d.config.before.targetMint ∧ d.token.key = splTokenProgId
  escrow : d.escrow.old.lamports ≠ 0 ∧ d.escrow.old.owner = splTokenProgId ∧ 165 ≤ d.escrow.old.data.size
  /-- When tokens were bid, the mint has lamports: without them it would be gone after the transaction. -/
  mintLive : ¬ d.sol → d.epoch.before.totalBids ≠ 0 → d.burnTo.old.lamports ≠ 0
  authority : LeanSVM.Verify.DslPdaQuery.pdaMatchesBytes [⟨⟨u32ToLeBytes TAG_REW_AUTH⟩⟩,
    ⟨⟨pubkeyToBytes d.config.key⟩⟩, ⟨⟨[d.config.before.pdaBump]⟩⟩] d.pid d.authority.key = true
  /-- The bids and the reserve bid, the rollover and what is owed all stay within 64 bits. -/
  room : d.epoch.before.totalBids.toNat + d.epoch.before.virtBids.toNat < 2 ^ 64 ∧
    d.config.before.rollover.toNat + (d.epoch.before.pot.toNat - d.paid) < 2 ^ 64 ∧
    d.config.before.pendingClaims.toNat + d.paid < 2 ^ 64

/-- What the call needs of the instruction: the burn account is writable, and neither it nor the escrow is a
    program. -/
def Call.Grants (d : Call) : Prop := d.epoch.before.totalBids ≠ 0 →
  d.burnTo.writable ∧ d.burnTo.old.executable = false ∧ d.escrow.old.executable = false

/-- What the token program asks for this `UnwrapLamports`, or this `Burn`. -/
def Call.TokensReady (d : Call) : Prop := d.epoch.before.totalBids ≠ 0 →
  if d.sol then
    SplUnwrap.UnwrapReady d.c d.escrow.key d.burnTo.key d.authority.key d.epoch.before.totalBids ∧
    IncineratorInOrder d.c d.epoch.before.totalBids
  else SplBurn.BurnReady d.c d.escrow.key d.burnTo.key d.authority.key d.epoch.before.totalBids

/-- 1. Nothing else succeeds. -/
def OnlyIf : Prop := ∀ d : Call, d.ok → d.Allowed

/-- 2. -/
def Works : Prop := ∀ d : Call, d.Allowed → d.Grants → d.TokensReady → d.ok

/-! ### What it does -/

/-- 3. The bidders are owed their part of the pot, and the rest rolls over. Nothing is created or lost. -/
def PotIsShared : Prop := ∀ d : Call, d.ok →
  d.epoch.after.quotePaid.toNat = d.paid ∧
  d.config.after.pendingClaims.toNat = d.config.before.pendingClaims.toNat + d.paid ∧
  d.config.after.rollover.toNat + d.paid = d.config.before.rollover.toNat + d.epoch.before.pot.toNat

/-- 4. If tokens were bid, the program makes exactly one call, signed by the reward authority: SPL Token's `Burn` of
    all of them from the escrow (with a last byte that the token program ignores), or for wrapped SOL its
    `UnwrapLamports` of all of them from the escrow to the incinerator. Otherwise it makes no call. -/
def BurnsTheBids : Prop := ∀ d : Call, d.ok →
  if d.epoch.before.totalBids = 0 then d.calls = []
  else ∃ made, d.calls = [made] ∧ made.Is d.token.key
    [(d.escrow.key, true, false), (d.burnTo.key, true, false), (d.authority.key, false, true)]
    (if d.sol then SplUnwrap.data d.epoch.before.totalBids else 8 :: u64ToLeBytes d.epoch.before.totalBids ++ [0])

/-- 5. All the tokens bid leave the escrow: burned, so also out of the supply, or for wrapped SOL unwrapped, with as
    much SOL. (For wrapped SOL this is said of `committed`, right after the instruction. That the escrow keeps
    lamports, so that `after` shows the same, is a fact of histories: `Audit/History.lean`.) -/
def TokensAreBurned : Prop := ∀ d : Call, d.ok → d.epoch.before.totalBids ≠ 0 →
  if d.sol then SplUnwrap.Unwrapped d.c d.committed d.escrow.key d.burnTo.key d.authority.key d.epoch.before.totalBids
  else Burned d.c d.after d.burnTo.key d.escrow.key d.authority.key d.epoch.before.totalBids

/-- 6. The epoch becomes settled, and records what the bidders are owed. -/
def SettlesTheEpoch : Prop := ∀ d : Call, d.ok →
  d.epoch.after =
    { d.epoch.before with settled := 1, reserved := 0, reserved2 := 0, quotePaid := UInt64.ofNat d.paid } ∧
  d.epoch.OnlyDataChanges ∧ IsRecord d.epoch.new d.pid Rec.Epoch.size Rec.Epoch.marker

/-- 7. The next epoch's rate is the one above. From a rate within its bounds it stays within them, and it never more
    than doubles. -/
def SetsTheNextRate : Prop := ∀ d : Call, d.ok →
  d.config.after.rate.toNat = d.newRate ∧
  (d.config.before.minRate.toNat ≤ d.config.before.rate.toNat → d.config.before.rate.toNat ≤ MAX_RATE_E6.toNat →
    d.config.before.minRate.toNat ≤ d.newRate ∧ d.newRate ≤ MAX_RATE_E6.toNat ∧
      d.newRate ≤ 2 * d.config.before.rate.toNat)

/-- 8. Of the config only the rate, the open pot, the rollover and what is owed change. No account changes other than
    the config, the epoch and, when tokens were bid, the escrow and the burn account. -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok →
  d.config.after = { d.config.before with
    rate := d.config.after.rate, activeQuote := 0, rollover := d.config.after.rollover,
    pendingClaims := d.config.after.pendingClaims } ∧
  d.config.OnlyDataChanges ∧ IsRecord d.config.new d.pid Rec.Reward.size Rec.Reward.marker ∧
  d.OnlyChanges ([d.config.key, d.epoch.key] ++
    if d.epoch.before.totalBids = 0 then [] else [d.escrow.key, d.burnTo.key])

def Promises : Prop :=
  OnlyIf ∧ Works ∧ PotIsShared ∧ BurnsTheBids ∧ TokensAreBurned ∧ SettlesTheEpoch ∧ SetsTheNextRate ∧
  NothingElseChanges

end Percolator.Reward.Audit.SettleEpoch
