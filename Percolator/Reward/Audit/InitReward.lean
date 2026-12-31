import Percolator.Records
import Percolator.Reward.Impl.Layout
import Percolator.RewardModule
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.TokenWords

/-!
# Reward Op 0 `InitReward`

Set up one reward: whoever holds the key of an unused config account binds it to a market of a core program, a quote
vault, a target token and its escrow, once. The config account is the reward. Anybody can set up a reward, for any
market.

WHAT IS FIXED FOR EVER: the core program, dex, market, both mints, the quote vault, the target escrow, the length of
an epoch, the smallest batch and the lowest rate. Nobody can change them. The rate moves at each
settlement, never below the lowest rate.
That they stay so is `RewardFixed` in `History.lean`.

WHAT IS BOUGHT AND BURNT: bidders pay in the target token and get quote tokens: the fees of the market. What is bid is
destroyed at settlement. A project's own token is burned, and its supply falls. Wrapped SOL is unwrapped and sent to the
incinerator (1nc1nerator11111111111111111111111111111111), where Solana destroys it.

WHOM THE MARKET MUST PAY: the market must name as its reward recipient the reward's claim address, this program's
address for `["rewc", config]`. `InitReward` DOES NOT CHECK IT. A reward whose market names another address never
receives anything from it; nobody's money is at risk by that. To this reward such a market counts as gone: money that
somebody else sends to the vault is still sold, and less than the smallest batch goes to the first bid without a reserve
price (`StartEpoch`).

THE LOWEST RATE, chosen by whoever sets the reward up: below it the reward never sells its fees. Too high and nobody
buys; too low and a lone bidder after quiet epochs pays almost nothing.

WHERE THE MONEY IS: the quote in the quote vault and the bids in the target escrow. Only the reward authority, this
program's address for `["rewm", config]`, can move them. The claim address is another one: it only asks Core to pay,
and no call to the core program carries the reward authority's signature.

Accounts, exactly ten: config (writable, signs), core program, dex, market, reward authority, quote mint, quote vault,
target mint, target escrow, token program (SPL Token). Data: `[0]`, then the epoch length, the smallest batch, the
starting rate and the lowest rate (8 bytes each).

THE RISK OF A BIDDER: WHICH core program the reward trusts is the choice of whoever sets it up. It is recorded, not
checked. A made-up core can pay nothing, and can call a market over, so that money that is in the vault goes to the
first bid without a reserve price. It cannot make the reward sell money that is not in the vault, or take what is owed
(`History.lean`). Read the recorded core program and market before you bid. Whoever issues the target token can print
more of it. If the quote mint has a freeze authority (only where the dex allows one), its issuer can freeze the vault,
and then nobody can claim.

WARNING TO WHOEVER CREATES A MARKET: a reward belongs to one market number. A market that is closed and created again
at the same address has a new number, and the old reward never claims from it. If the new market names the old claim
address, what it accrues for the reward stays in Core for ever. Set up a new reward instead: take a new config key,
create the market with that config's claim address as reward recipient, then call `InitReward`.

NOT COVERED: a setup that another program makes for you, and what the rest of the transaction does.
-/
namespace Percolator.Reward.Audit.InitReward
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Handlers

svm_call Call accounts Setup entry dispatch opcode 0 records dex : Percolator.Rec.Dex, market : Percolator.Rec.Market

namespace Call
variable (d : Call)
def epochSlots : UInt64 := byteArrayReadU64 d.ix 1
def minBatch : UInt64 := byteArrayReadU64 d.ix 9
def rate : UInt64 := byteArrayReadU64 d.ix 17
def minRate : UInt64 := byteArrayReadU64 d.ix 25
/-- The seeds of the reward authority: `"rewm"` and the config's address. -/
def seeds : List UInt8 := u32ToLeBytes TAG_REW_AUTH ++ pubkeyToBytes d.config.key
end Call

/-- The limits of the four numbers.
    Epoch length: at least 32 slots, so that a bid can land at all (several leaders); at most 216000, about a day, so
    that bids are not locked for long.
    Smallest batch: at least one quote atom; at most 2^62 / 10^6, so that the reserve bid that the next instruction
    derives from it and the rate stays below 2^62.
    Rates (target atoms per quote atom, times 10^6): the lowest rate is at least 1, and the starting rate is from the
    lowest rate to 10^12, the range that settlement keeps it in. -/
def LimitsOk (epochSlots minBatch rate minRate : UInt64) : Prop :=
  32 ≤ epochSlots ∧ epochSlots ≤ 216000 ∧ 1 ≤ minBatch ∧ minBatch ≤ 4611686018427 ∧
  1 ≤ minRate ∧ minRate ≤ rate ∧ rate ≤ 1000000000000

def decimals (a : ChainAcct) : UInt8 := byteArrayRead a.data 44

/-- The one condition that refuses Token-2022: the program of both mints and of both token accounts is SPL Token. -/
abbrev TokenProgramAllowed (program : Pubkey) : Prop := program = splTokenProgId

/-- An SPL Token mint: initialized, 82 bytes. -/
def IsMint (a : ChainAcct) : Prop := TokenProgramAllowed a.owner ∧ a.data.size = 82 ∧ byteArrayRead a.data 45 = 1

/-- The mint of wrapped SOL. -/
def wrappedSol : Pubkey := nativeMintPubkey

/-- The mint has no freeze authority. -/
def NoFreeze (a : ChainAcct) : Prop := byteArrayReadU32 a.data 46 = 0

/-- An empty SPL Token account of `mint` that `owner` alone controls: no delegate, no close authority, not frozen. -/
def EmptyVault (a : ChainAcct) (mint owner : Pubkey) : Prop :=
  a.lamports ≠ 0 ∧ TokenProgramAllowed a.owner ∧ a.data.size = 165 ∧ a.splMint = mint ∧
  a.splOwner = owner ∧ a.splAmount = 0 ∧
  a.splDelegateOpt = 0 ∧ a.splState = 1 ∧ byteArrayReadU32 a.data 129 = 0

/-- What the program asks of a setup. -/
structure Allowed (d : Call) : Prop where
  lengths : d.metas.length = 10 ∧ 33 ≤ d.ix.size
  /-- A reward is set up once, by the config's own key: the config signs, is this program's, has the size of a config
      and was never used (it has no tag yet). -/
  config : d.config.signed ∧ d.config.writable ∧ d.config.old.owner = d.pid ∧
    d.config.before.size = RewOff.size.toNat ∧ byteArrayReadU32 d.config.before 0 = 0
  /-- The market is real for the recorded core program: dex and market are its records, the market uses this dex and
      the dex quotes in the quote mint. -/
  dex : d.dex.old.owner = d.core.key ∧ d.dex.old.data.size = Percolator.Rec.Dex.size.toNat ∧
    byteArrayReadU32 d.dex.old.data 0 = Percolator.Rec.Dex.marker ∧
    d.dex.before.quoteMint = d.quoteMint.key
  /-- The market's admin does not sign, and does not need to: which reward a market pays is the recipient that the
      market itself names (`Collect`), so a stranger's config never gets this reward. -/
  market : d.market.old.owner = d.core.key ∧ d.market.old.data.size = Percolator.Rec.Market.size.toNat ∧
    byteArrayReadU32 d.market.old.data 0 = Percolator.Rec.Market.marker ∧ d.market.before.dex = d.dex.key
  /-- The reward authority is this program's address for `["rewm", config]`. -/
  authority : AtCanonical d.seeds d.pid d.authority.key
  /-- Nothing is in the reward's two token accounts, and only the reward can move what will be: the quote vault and
      the target escrow are two different, empty SPL Token accounts of their mints, owned by the reward authority.
      The quote vault is no wrapped SOL account, so no reward pays in SOL; the escrow may be one. The token program is
      SPL Token. -/
  vaults : TokenProgramAllowed d.token.key ∧ d.quoteVault.key ≠ d.targetEscrow.key ∧
    EmptyVault d.quoteVault.old d.quoteMint.key d.authority.key ∧
    EmptyVault d.targetEscrow.old d.targetMint.key d.authority.key ∧ d.quoteVault.old.splIsNative = 0 ∧
    (d.targetEscrow.old.splIsNative ≠ 0 ↔ d.targetMint.key = wrappedSol)
  /-- The mints are real. Nobody can freeze the target token. The quote mint has a freeze authority only if the dex
      allows that. -/
  mints : IsMint d.quoteMint.old ∧ IsMint d.targetMint.old ∧ NoFreeze d.targetMint.old ∧
    (NoFreeze d.quoteMint.old ∨ d.dex.before.allowFreeze = 1)
  numbers : LimitsOk d.epochSlots d.minBatch d.rate d.minRate

/-- 1. Nothing else succeeds. -/
def OnlyIf : Prop := ∀ d : Call, d.ok → Allowed d

/-- The config record: 328 bytes, in order. Nothing else is in it. -/
def record (bump quoteDecimals : UInt8) (core dex market quoteMint quoteVault targetMint targetEscrow : Pubkey)
    (epochSlots minBatch rate marketId minRate : UInt64) :
    List UInt8 :=
  u32ToLeBytes MAGIC_REWARD ++ [bump, quoteDecimals, 0 /- free -/, 0 /- free -/] ++
  pubkeyToBytes core ++ pubkeyToBytes dex ++ pubkeyToBytes market ++ pubkeyToBytes quoteMint ++
  pubkeyToBytes quoteVault ++ pubkeyToBytes targetMint ++ pubkeyToBytes targetEscrow ++
  pubkeyToBytes Pubkey.zero /- epoch: none yet -/ ++
  u64ToLeBytes epochSlots ++ u64ToLeBytes minBatch ++ u64ToLeBytes rate ++
  u64ToLeBytes 0 /- epoch number -/ ++ u64ToLeBytes 0 /- quote of the open epoch -/ ++
  u64ToLeBytes minRate ++ u64ToLeBytes 0 /- claims not yet paid -/ ++ u64ToLeBytes marketId

/-- 2. The config holds exactly this record: what was checked, the four numbers, the canonical bump of the reward
    authority, and zero everywhere else. -/
def ConfigRecords : Prop := ∀ d : Call, d.ok → ∃ bump, CanonicalBump d.seeds d.pid d.authority.key bump ∧
  d.config.after.data.toList = record bump (decimals d.quoteMint.old)
    d.core.key d.dex.key d.market.key d.quoteMint.key d.quoteVault.key d.targetMint.key d.targetEscrow.key
    d.epochSlots d.minBatch d.rate d.market.before.marketId d.minRate

/-- 3. Nothing else changes: of the config only the data, not its length, owner or lamports, and no other account. No
    other program is called, so no tokens and no lamports move. -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok →
  d.config.committed = { d.config.old with data := d.config.committed.data } ∧
  d.OnlyChanges [d.config.key] ∧ d.calls = []

/-- 4. A setup with more or fewer than ten accounts fails. -/
def NothingLeftOut : Prop := Call.ExactlyThisManyAccounts

/-- A setup that is allowed and has these two properties. NARROWER than what is accepted only in them: the accounts
    are all different, and every account that is read has lamports, as every account on the chain does. -/
structure Ready (d : Call) : Prop extends Allowed d where
  distinct : d.Distinct
  funded : ∀ a ∈ [d.config.old, d.dex.old, d.market.old, d.quoteMint.old, d.quoteVault.old, d.targetMint.old,
    d.targetEscrow.old], a.lamports ≠ 0

/-- 5. A setup that is ready is never refused. -/
def SetUpWorks : Prop := ∀ d : Call, Ready d → d.ok

/-- One setup that works, and the same without the config's signature, which is refused. -/
def Shown (signed unsigned : Call) : Prop :=
  Ready signed ∧ signed.ok ∧ unsigned.c = signed.c ∧ unsigned.pid = signed.pid ∧ unsigned.metas = signed.metas ∧
  unsigned.ix = signed.ix ∧ signed.config.key ∉ unsigned.sg ∧ ¬ unsigned.ok

def Promises : Prop := OnlyIf ∧ ConfigRecords ∧ NothingElseChanges ∧ NothingLeftOut ∧ SetUpWorks

def PromisesNV : Prop := ∃ s u : Call, Shown s u

end Percolator.Reward.Audit.InitReward
