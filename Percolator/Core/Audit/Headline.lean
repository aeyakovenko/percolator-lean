import LeanSVM.Verify.PromiseHistory
import Percolator.Core.Audit.Money
import Percolator.Core.Audit.Portfolio
import Percolator.Core.Dispatch

/-! # Read this first: what Core promises

NOT PROVED YET. The sentences are about Core after the switch to the new trade, takeover and withdraw.

Every market is paid for by its own capital. Its INSURANCE pays winners before the losers have paid, its BUFFER pays
what a loser cannot. Anybody may open a market; it is as good as the capital behind it.

1. CAPITAL, cross margin. Paid money (free money and all locks) is shared by all my positions.
   a) Book every result at the current prices. If my paid money then covers all my maintenance margins, nobody takes
      over or closes a position of mine, whatever each single market did.
   b) Unpaid gains count too: if my paid money and my unpaid gains in active markets with a young price cover all
      margins, a position can be taken over only while my free money, its lock and its own unpaid gain cover less
      than three fifths of its margin.
   c) A new position asks for the initial margins, nothing more: my money and my credit must cover them.
   A gain is paid at once, and then counts like any money, if the market is active and (fields of the market):
       totalPosPnl <= realizedPool + min(insurance, (insurance + insFronted) * maxFrontBps / 10000 - insFronted)
   Otherwise NOTHING of my gain is paid now; it stays booked for me (`PortfolioText.GainsPaidOrKept`). Until it is
   paid it counts as credit for opening, up to what its market can pay now, and never for a withdrawal.
2. ISOLATION. A market pays only out of its own money. When a loser cannot pay, its buffer pays; when that is empty,
   it winds down. A portfolio with no position in it is not touched.
3. PERMISSIONLESS. Anybody can create a market, whatever markets exist already (`CreateMarket.Works`, not
   landed yet: the call succeeds
   exactly when allowed, and what is allowed asks nothing about any other market or any admin's key).
4. SAFE POOLS. Only price risk costs a market's capital, no trader's trick. The buffer pays only the part of a loss
   that is larger than the position's unpaid gain and locked money, and a lock shrinks only by its own loss or with its
   units. Lent insurance is back once every position is settled, while the market is active. With a keeper that
   refreshes and takes over everything at least every 3 price updates, the buffer pays nothing. (5 updates, if nobody
   holds an unpaid gain. An update moves price and funding together at most `maxMoveBps`, half of it in the slot after
   the last one.) Insurance is lent against the limit above only, whoever owes the money. It is lost only if the market
   winds down with debts beyond its buffer.

A PORTFOLIO WITH A MATCHER: 2 and 4 hold for it too. Only its own matcher can trade for it, so 1 is left to that
matcher.
NOT OURS: whether settings, fees and capital are enough for a real asset, including a price that runs away faster than
`maxMoveBps` lets the market follow.
LEAVING: a market's settings never change. Its insurance and buffer keys may take out what is not lent, at any time.
A trader reduces at the mark at any time if somebody takes the other side, or claims after the wind-down.

WHAT IS LEFT, and is not a bug:
* Cross margin covers FREE money only. A loss larger than my free money, that position's own lock and its own unpaid
  gain closes that position, even if other locks hold more. Those locks stay with their markets. So I keep the money
  locked in A, while B's buffer, or its other traders if the buffer is empty, bear the rest of my loss in B. This
  happens only while my paid money does not cover my margins (1a).
* For when a position can be taken or closed, the one difference to one account for everything is the three fifths
  floor of 1b, and that an unpaid gain elsewhere
  pays no loss: it can hold off a takeover, not the closing of a broke position. Both matter only while a gain is
  unpaid.
* So who trades in A and B and goes broke through B has less free money for A. A scam market can take all free money of
  those who trade in it, and that position's lock. Never another lock. Older markets are paid from free money first.
* An unpaid gain in any active market with a young price (my own market too) holds off a takeover of my other positions
  until that position has less than three fifths of its margin. Traders of that other market carry this.
* The first time somebody else's closed position cuts my side of a market, my maintenance margin there can rise, by at
  most a millionth of a dollar per started 2 contracts. Covered to the last unit, I am short at the next call.
* If a closed broke position held every contract of its side, the other side is out too: its units are worth nothing,
  and the market takes no new position until every one of them is cleared. Anybody may clear them, after a refresh.
  Each clearing takes its units off; that the last one leaves none is not proved.
* A market whose oracle stops blocks my new positions until someone starts its wind-down (its `maxStaleness`).
* At most 8 positions. -/
set_option autoImplicit false

namespace Percolator.Core.Audit.Headline

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.PortfolioText (resultOf)

/-- One instruction of Core that succeeded, in a sane DEX. Any accounts, signers and data, matchers included. -/
def Call (dep : Deployment) (dex : Pubkey) (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (c' : Chain) :
    Prop :=
  dep.entrypoint = Percolator.Core.dispatch ∧ Sane c dep.progId dex ∧
  ∃ data calls, EntryStep dep c (.ours metas sg data calls) c'

/-- The DEX's vault can be paid from and into, and nobody but the program can take out of it: a token account of the
    DEX's mint that owns itself, with no allowance and no close authority, and not a wrapped SOL account. -/
def VaultUsable (c : Chain) (dex : Pubkey) : Prop :=
  let d := Dex.readBytes (c.acctOrEmpty dex).data
  let v := c.acctOrEmpty d.vaultPda
  v.isInitSplTokenV1 ∧ v.splMint = d.quoteMint ∧ v.splOwner = d.vaultPda ∧ v.splDelegateOpt = 0 ∧ v.splCloseAuthOpt
    = 0 ∧
  v.splIsNative = 0

/-- 0. In every history, whatever anybody does, every DEX is sane, its vault holds what it owes, and the vault stays
    usable. CHECK: the last part is said only where no outsider can sign for the vault. It is an address of the program
    (no private key), so that is so on the real chain. -/
def StaysSane : Prop := ∀ (dep : Deployment) (c : Chain) (dex : Pubkey), Reached Percolator.Core.dispatch dep c →
  IsDex c dep.progId dex →
  let vault := (Dex.readBytes (c.acctOrEmpty dex).data).vaultPda
  Sane c dep.progId dex ∧ Backed c dep.progId dex vault ∧
  (ExternalCannotSign dep.isOffCurve dep.isProgPda dep.userSigns vault → VaultUsable c dex)

/-! ## 1. Capital -/

def money (c : Chain) (p : Pubkey) : Nat :=
  (portfolioRec c p).capital.toNat + (portfolioRec c p).totalLockedMm.toNat
def sided (c : Chain) (p : Pubkey) : List Leg := (positions c p).filter (·.side ≠ SIDE_FLAT)
/-- A position's result at the current price, not yet booked. -/
def result (c : Chain) (l : Leg) : Int :=
  resultOf (marketRec c l.market) (marketRec c l.market).totalPosPnl.toNat l
/-- The gain of a position with its result booked, or what is left of a loss after it (negative). -/
def booked (c : Chain) (l : Leg) : Int := l.posPnl.toNat + result c l
def worthNow (c : Chain) (p : Pubkey) : Int := money c p + ((positions c p).map (booked c)).sum
def marginNow (c : Chain) (p : Pubkey) : Nat := ((sided c p).map fun l => mm l (marketRec c l.market)).sum
def NoGainWaits (c : Chain) (p : Pubkey) : Prop := ∀ l ∈ positions c p, 0 < booked c l →
  let m := marketRec c l.market
  let owed := m.totalPosPnl.toNat - l.posPnl.toNat + (booked c l).toNat
  CanPay { m with totalPosPnl := UInt64.ofNat owed }

/-- **1a.** Covered at the current prices and no gain waiting: a call that I did not sign keeps every live position. -/
def NobodyTakesWhatIsCovered : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg,
  Call dep dex c metas sg c' → IsPortfolio c dep.progId dex p →
  (portfolioRec c p).owner ∉ sg → (portfolioRec c p).matcherCtx = Pubkey.zero →
  NoGainWaits c p → (marginNow c p : Int) ≤ worthNow c p →
  ∀ l ∈ sided c p, (marketRec c l.market).status = STATUS_ACTIVE → contracts l (marketRec c l.market) ≠ 0 →
    ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis

/-! **1a and 1b** are proved so far about the accounts of an up to date portfolio and the takeover's rule
(`covered_up_to_date_is_not_taken`, `covered_by_gains_up_to_date` in `Proofs/CrossMargin.lean`): no handler calls the
new takeover yet.

**1c.** What a trade asks of a trader over all markets, unpaid gains included as credit, is a sentence of the new
trade's page (`MoreNeedsAll`). It comes here with that code. -/

/-! ## 2. Isolation -/

def marketKeys (c : Chain) (p : Pubkey) : List Pubkey := (positions c p).map (·.market)

/-- **2a.** Without my signature, a call that names no market of mine leaves my positions and takes no money. -/
def Untouched : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg,
  Call dep dex c metas sg c' → IsPortfolio c dep.progId dex p →
  (portfolioRec c p).owner ∉ sg → (portfolioRec c p).matcherCtx = Pubkey.zero →
  (∀ k ∈ marketKeys c p, ∀ m ∈ metas, m.key ≠ k) →
  positions c' p = positions c p ∧ money c p ≤ money c' p

/-- **2b.** A market's money (pool, insurance, fees, buffer) falls only to pay somebody with a position in it, or at
    the request of its insurance, buffer or reward key. -/
def PaysOnlyItsOwn : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) metas sg,
  Call dep dex c metas sg c' → IsMarket c dep.progId dex k →
  recorded c' dep.progId dex k < recorded c dep.progId dex k →
  (∃ m ∈ metas, IsPortfolio c dep.progId dex m.key ∧ k ∈ marketKeys c m.key) ∨
  (marketRec c k).insuranceAuth ∈ sg ∨ (marketRec c k).bufferAuth ∈ sg ∨ (marketRec c k).rewardRecipient ∈ sg

/-! ## 4. Safe pools -/

/-- What a position has lost beyond the money that only it can use: its unpaid gain and its lock. -/
def shortBy (c : Chain) (l : Leg) : Nat := (-(booked c l)).toNat - l.lockedMm.toNat
def shortIn (c : Chain) (k p : Pubkey) : Nat := (((positions c p).filter (·.market = k)).map (shortBy c)).sum

/-- **4a.** A buffer falls only by its key, or by no more than the positions in the call have lost beyond their own
    money. Free money and other positions can only make that smaller. -/
def BufferPaysOnlyPriceRisk : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) metas sg,
  Call dep dex c metas sg c' → IsMarket c dep.progId dex k → (marketRec c k).bufferAuth ∉ sg →
  (metas.map (·.key)).Nodup →
  -- a resolved market owes nobody a loss; what is left then goes home
  (marketRec c' k).status ≠ STATUS_RESOLVED →
  (marketRec c k).buffer.toNat - (marketRec c' k).buffer.toNat ≤
    (metas.map fun m => if IsPortfolio c dep.progId dex m.key then shortIn c k m.key else 0).sum

/-- **4b.** Lent insurance is back once every position of an active market is settled. -/
def LentInsuranceComesBack : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c : Chain),
  Reached Percolator.Core.dispatch dep c → IsMarket c dep.progId dex k → (marketRec c k).status = STATUS_ACTIVE →
  (∀ p, IsPortfolio c dep.progId dex p → ∀ l ∈ sided c p, l.market = k →
    l.entryK = index (marketRec c k) l.side) →
  (marketRec c k).insFronted = 0

/-- **4c.** A lock shrinks only by its position's own loss, or together with its units (a takeover's fee comes out of
    the units taken). -/
def LockStaysWithUnits : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg,
  Call dep dex c metas sg c' → IsPortfolio c dep.progId dex p →
  ∀ l ∈ sided c p, ∀ l' ∈ sided c' p, l'.market = l.market → l'.side = l.side →
    min ((l.lockedMm.toNat - (-(booked c l)).toNat) * l'.rawBasis.toNat / l.rawBasis.toNat) l'.cachedMm.toNat ≤
      l'.lockedMm.toNat

/-- What an update `gap` slots after the last one may move: half of `maxMoveBps` in the very next slot. -/
def limit (m : Market) (gap : Nat) : Nat :=
  if gap = 1 ∧ 1 < m.maxMoveBps.toNat then m.maxMoveBps.toNat / 2 else m.maxMoveBps.toNat
/-- What these updates may take from a position, from price `p` to price `q`. Update `i` moves the price by at most
    `limits[i]` parts in 10000, and the position loses at most as much, price move and funding together. `loss` is
    the sum, per unit. -/
def Takes : List Nat → Nat → Nat → Nat → Prop
  | [], p, q, loss => q = p ∧ loss = 0
  | e :: es, p, q, loss => ∃ p' now rest, (p' - p) + (p - p') ≤ p * e / 10000 ∧ now ≤ p * e / 10000 ∧
      loss = now + rest ∧ Takes es p' q rest
/-- A position outlasts these updates: whatever the price and the funding do within them, the margin that it needed at
    the start pays what they take and the liquidation fee at the end, rounding included. -/
def Outlasts (m : Market) (limits : List Nat) : Prop := ∀ p q loss units fee : Nat, Takes limits p q loss →
  fee ≤ units * q / POS_SCALE.toNat * m.liqFeeBps.toNat / 10000 →
  units * loss / POS_SCALE.toNat + fee ≤
    (units * p + POS_SCALE.toNat - 1) / POS_SCALE.toNat * m.mmBps.toNat / 10000
/-- A market's margin covers `slots` slots without anybody acting: the first update in them may move the price fully,
    and then any updates come, each `gap` slots after the one before. -/
def Covers (m : Market) (slots : Nat) : Prop := ∀ gaps : List Nat, (∀ g ∈ gaps, 0 < g) → gaps.sum < slots →
  Outlasts m (m.maxMoveBps.toNat :: gaps.map (limit m))
/-- What Op 2 asks of a market's margin. -/
def MarginRule (m : Market) : Prop :=
  let swing := 5 * m.maxMoveBps.toNat + (m.maxMoveBps.toNat * m.maxMoveBps.toNat * 12 + 9999) / 10000
  m.maxMoveBps.toNat ≤ 1500 ∧ swing + (m.liqFeeBps.toNat + (m.liqFeeBps.toNat * swing + 9999) / 10000) ≤ m.mmBps.toNat

/-- **4d.** How long a margin lasts. (a) Every market that Op 2 creates outlasts five full price moves (updates with a
    pause between them), and three fifths of its margin covers three moves. (b) A margin covers `slots` slots, with an
    update in every one of them, whenever `slots + 1` half moves, enlarged by the room itself, fit into the room for the
    price that the margin leaves after the fee. (c) With 10% margin and 0.5% fee, a move limit of 0.25 / 0.20 / 0.12 /
    0.08% covers 71 / 89 / 149 / 224 slots. Funding is in all of this: `Takes` counts it within the limit. -/
def MarginCoversMoves : Prop := ∀ (m : Market),
  (MarginRule m → Outlasts m (List.replicate 5 m.maxMoveBps.toNat) ∧
    5 * (10000 + m.maxMoveBps.toNat) ^ 3 ≤ (50000 + 3 * m.mmBps.toNat) * 10000 ^ 2) ∧
  (∀ slots room : Nat, m.maxMoveBps.toNat ≠ 1 →
    (10000 + room) * (10000 + m.liqFeeBps.toNat) ≤ (10000 + m.mmBps.toNat) * 10000 →
    (slots + 1) * m.maxMoveBps.toNat * (10000 + room) ≤ room * 20000 → Covers m slots) ∧
  (m.mmBps = 1000 → m.liqFeeBps = 50 →
    (m.maxMoveBps = 25 → Covers m 71) ∧ (m.maxMoveBps = 20 → Covers m 89) ∧
    (m.maxMoveBps = 12 → Covers m 149) ∧ (m.maxMoveBps = 8 → Covers m 224))

/-- What a market's insurance is worth to those who put it in: what lies there, and what it has lent. LENT money has
    already gone to winners. It comes back when their losers pay. -/
def insurers (m : Market) : Nat := m.insurance.toNat + m.insFronted.toNat
/-- Without the insurance key: until a market is resolved, its insurance with what it has lent does not fall. Resolving
    writes off what is still lent, because the losers never paid it back. That is the risk an insurance LP is paid for.
    The insurance that lies there does not fall then either. -/
def InsuranceStays (sg : List Pubkey) (m m' : Market) : Prop :=
  m.insuranceAuth ≠ Pubkey.zero → m.insuranceAuth ∉ sg →
  ((m'.status = STATUS_RESOLVED → m.status = STATUS_RESOLVED) → insurers m ≤ insurers m') ∧
  (m'.status = STATUS_RESOLVED → m.status ≠ STATUS_RESOLVED → m.insurance.toNat ≤ m'.insurance.toNat)

/-- **4e.** That holds in every call. So over every history without the key's signature and without the market being
    resolved on the way, lying and lent insurance together do not fall. A history with a resolving in it compares
    nothing: what was still lent is written off there. A market can only be closed with nothing in it. (A market without
    an insurance key is left out: its insurance is nobody's and goes to the rewards at the end.) -/
def InsuranceFallsOnlyByItsKey : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) metas sg,
  Call dep dex c metas sg c' → IsMarket c dep.progId dex k → InsuranceStays sg (marketRec c k) (marketRec c' k)

end Percolator.Core.Audit.Headline
