import OldRecord
import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.TransactionHandlerSeeds
import LeanSVM.Verify.TransactionHandlerCall
import LeanSVM.Verify.CalleeDeployed
import Percolator.Core.Audit.PriceAnswers
import Percolator.Oracles.Audit.AdapterInit

/-! The old sentences about a crank of the oracle adapter and about its history, with their text at 4d4cded1: the pages
`AdapterCrank` (the two about the average are in `OldRecord`), `AdapterCrankProgram` and `AdapterHistory`. -/
set_option autoImplicit false

namespace OldCrank
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaQuery
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Oracle Percolator.OracleAdapter Percolator.Core.Audit.PriceAnswers OldRecord



/-- **What "young enough" means,** by the feed's own time: seconds for Pyth, at most 30 ahead;
slots for the other formats, never ahead. -/
def Age : Prop :=
  ∀ pyth (now : Now) time maxAge, freshAt pyth now time maxAge = true ↔
    if pyth then time.toNat ≤ now.time.toNat + 30 ∧ now.time.toNat ≤ time.toNat + maxAge.toNat
    else time.toNat ≤ now.slot.toNat ∧ now.slot.toNat - time.toNat ≤ maxAge.toNat

/-- A side's stored price may be used now. -/
structure Good (s : Side) (pyth : Bool) (lim : CrankLimits) (now : Now) : Prop where
  looked : s.lookedAt = now.slot
  live   : s.live = true
  fresh  : freshAt pyth now s.time lim.maxAge = true
  priced : 0 < s.price.toNat ∧ s.price ≤ MAX_PRICE
  narrow : s.conf.toNat ≤ s.price.toNat * lim.maxConf.toNat / 10000

/-- What the base price is, and when there is one. -/
def Base (base : Side) (pyth : Bool) (a : Average) (lim : CrankLimits) (now : Now) (p : UInt64) :
    Prop :=
  if lim.hybrid then
    base.lookedAt = now.slot ∧ p = a.value ∧ a.value ≠ 0 ∧ a.movedAt ≤ now.slot ∧
      now.slot - a.movedAt ≤ lim.horizon
  else Good base pyth lim now ∧ p = if lim.smoothed then a.value else base.price

/-- **Where the price comes from.** An accepted crank took a base price as in `Base`, and in a ratio
market divided it by a quote price that is good now. In every mode the price is above 0 and at
most `MAX_PRICE`. -/
def PriceSource : Prop :=
  ∀ base basePyth hasQuote quote quotePyth a lim m fundBps now u,
    (adapterCrank base basePyth hasQuote quote quotePyth a lim m fundBps now).eval = .ok u →
    ∃ b target, Base base basePyth a lim now b ∧
      (step m target fundBps now.slot).eval = .ok u ∧
      0 < target.toNat ∧ target ≤ MAX_PRICE ∧
      if hasQuote then Good quote quotePyth lim now ∧
        target.toNat = b.toNat * 1000000 / quote.price.toNat
      else target = b

/-- The most the mark moves in one crank. -/
def allowed (m : CrankMarket) (slot : UInt64) : Nat :=
  m.mark.toNat *
    (if slot = m.lastSlot + 1 ∧ 1 < m.maxMove then m.maxMove.toNat / 2 else m.maxMove.toNat) / 10000

/-- The funding rate per 8 hours the market allows, in millionths. -/
def rateCap (m : CrankMarket) : Nat := m.fundCfg.toNat / 4294967296 % 65536 * 100

/-- How far the mark moves: the distance to the price, but no more than `allowed`. -/
def moved (m : CrankMarket) (target : UInt64) (slot : UInt64) : Nat :=
  min (target.toNat - m.mark.toNat + (m.mark.toNat - target.toNat)) (allowed m slot)

/-- The funding, in Core's index units (10,000 to a unit of price): nothing with the mark at the price. Otherwise the
least of the adapter's rate of the mark, the market's rate over the slots since the last update (counted up to ten
windows of 72,000), and what the move left of `allowed`. It is 0 when the market's funding setting or the adapter's
rate is 0.

Funding is measured at each crank and charged for the whole time since the last one, so it is only as exact as the
cranks are frequent. -/
def funding (m : CrankMarket) (target fundBps slot : UInt64) : Nat :=
  if target = m.mark then 0
  else
    min (min (m.mark.toNat * fundBps.toNat)
        (m.mark.toNat * (rateCap m * min (slot.toNat - m.lastSlot.toNat) 720000 * 10000) / 72000000000))
      ((allowed m slot - moved m target slot) * 10000)

/-- **What the market gets for a price.** An empty market takes it at once, without funding.
Otherwise the mark goes `moved` towards it and `funding` is charged: with the mark above the price
longs pay shorts (sign 0), below it shorts pay longs (sign 1), and without funding the sign is 0. -/
def Steps : Prop :=
  ∀ m target fundBps slot u, (step m target fundBps slot).eval = .ok u →
    if m.empty then u = ⟨target, 0, 0⟩
    else
      u.mark.toNat = (if m.mark ≤ target then m.mark.toNat + moved m target slot
        else m.mark.toNat - moved m target slot) ∧
      u.fund.toNat = funding m target fundBps slot ∧
      u.fundSign = if funding m target fundBps slot = 0 then 0
        else if target < m.mark then 0 else 1

/-- **The first price of a market is exactly the feed's price:** the base price (for a smoothed or
after-hours adapter the average, which starts at the value given at Init), over the quote price in a
ratio market. No move limit, no funding. A price below $0.01 is refused, and so is a market with
open positions and no price. -/
def FirstPrice : Prop :=
  ∀ base basePyth hasQuote quote quotePyth a lim m fundBps now u, m.mark = 0 →
    (adapterCrank base basePyth hasQuote quote quotePyth a lim m fundBps now).eval = .ok u →
    ∃ b : UInt64, Base base basePyth a lim now b ∧ m.empty = true ∧ BPS_DEN ≤ u.mark ∧ u.fundSign = 0 ∧ u.fund = 0 ∧
      if hasQuote then u.mark.toNat = b.toNat * 1000000 / quote.price.toNat else u.mark = b

/-- **No price before the feed's first publication:** with a smoothed or after-hours adapter there is
none while the average is empty, otherwise none while nothing live has been stored for the feed. -/
def NotBeforeFirstPublication : Prop :=
  ∀ base basePyth hasQuote quote quotePyth a lim m fundBps now u,
    (if lim.hybrid || lim.smoothed then a.value = 0 else base.live = false) →
    (adapterCrank base basePyth hasQuote quote quotePyth a lim m fundBps now).eval ≠ .ok u

/-- **A live price is the newest publication the pinned feed was ever seen to hold.** -/
def LiveIsNewest : Prop :=
  ∀ s pyth lim now, Sound s → Good s pyth lim now → s.id = s.seen

/-- **The newest publication seen only grows.** -/
def SeenGrows : Prop := ∀ s r slot, s.seen ≤ (record s r slot).seen

/-- **When a price exists (the pure decision, both directions).** With the confidence limit, mark, move limit and
funding rate in range: the crank decides an update exactly when there is a good base price
(`Base`: looked at in this slot and `Good`, or for after-hours a look in this slot and an average moved
within the horizon), in a ratio market also a good quote price, and the result is in 1..MAX_PRICE (at
least $0.01 for a market's first price, which only a market without open positions gets).
So it is refused when the side was not looked at in this slot, is not live, is too old, has too wide a
confidence, or the after-hours horizon is over. With open positions it is also refused when the price is away from the
mark and `allowed` rounds to 0: a crank that cannot move does not keep the old price looking new. -/
def Possible : Prop :=
  ∀ base basePyth hasQuote quote quotePyth a lim m fundBps now,
    lim.maxConf ≤ BPS_DEN → m.mark ≤ MAX_PRICE → m.maxMove.toNat ≤ 10000 → fundBps.toNat ≤ 10000 →
    ((∃ u, (adapterCrank base basePyth hasQuote quote quotePyth a lim m fundBps now).eval = .ok u) ↔
      ∃ b target : UInt64, Base base basePyth a lim now b ∧ 0 < b.toNat ∧ b ≤ MAX_PRICE ∧
        0 < target.toNat ∧ target ≤ MAX_PRICE ∧ (m.mark = 0 → m.empty = true ∧ BPS_DEN ≤ target) ∧
        (m.empty = true ∨ target = m.mark ∨ 0 < allowed m now.slot) ∧
        if hasQuote then Good quote quotePyth lim now ∧ target.toNat = b.toNat * 1000000 / quote.price.toNat
        else target = b)

structure CrankPromises : Prop where
  age           : Age
  source        : PriceSource
  steps         : Steps
  liveIsNewest  : LiveIsNewest
  seenGrows     : SeenGrows
  possible : Possible
  firstPrice    : FirstPrice
  notBefore     : NotBeforeFirstPublication

/-- **The price decision on the account bytes:** the two recorded sides, the average and the setup
words of the adapter `adp`, and the market words of `mkt`, given to `adapterCrank` (see
`AdapterCrank`). -/
def decision (adp mkt : ByteArray) (now : Now) : Query.Scalar Update :=
  let flags := byteArrayRead adp Rec.Adapter.flagsOff.toNat
  let hybrid := (flags &&& FLAG_HYBRID_AH) != 0
  adapterCrank (sideOf adp Rec.Adapter.baseSeenOff) (byteArrayRead adp Rec.Adapter.feedTypeOff.toNat == FEED_PYTH_V2)
    ((flags &&& FLAG_HAS_QUOTE) != 0) (sideOf adp Rec.Adapter.quoteSeenOff)
    (byteArrayRead adp Rec.Adapter.quoteFeedTypeOff.toNat == FEED_PYTH_V2)
    ⟨wordAt adp Rec.Adapter.averageOff, wordAt adp Rec.Adapter.movedAtOff⟩
    ⟨wordAt adp Rec.Adapter.maxFeedAgeOff, wordAt adp Rec.Adapter.maxConfBpsOff,
      wordAt adp Rec.Adapter.ewmaAlphaBpsOff != 0 || hybrid, hybrid, wordAt mkt Percolator.Rec.Market.maxStalenessOff⟩
    ⟨wordAt mkt Percolator.Rec.Market.markPriceOff, wordAt mkt Percolator.Rec.Market.maxMoveBpsOff,
        wordAt mkt Percolator.Rec.Market.fundingCfgOff,
      wordAt mkt Percolator.Rec.Market.lastOracleSlotOff,
      wordAt mkt Percolator.Rec.Market.oiLongOff == 0 && wordAt mkt Percolator.Rec.Market.oiShortOff == 0 &&
        wordAt mkt Percolator.Rec.Market.rawBasisLongOff == 0 && wordAt mkt Percolator.Rec.Market.rawBasisShortOff == 0⟩
    (wordAt adp Rec.Adapter.fundingBpsOff) now

/-- The data of the call to Core. -/
def callData (u : Update) : List UInt8 :=
  (IxBytes.u8 IxOp.updateOracle
    (IxBytes.u64 u.mark (IxBytes.u8 u.fundSign (IxBytes.u64 u.fund IxBytes.nil)))).toBytes

/-- **What one accepted crank did:** the accounts were this adapter, the market it was set up for
(address, DEX and number) and that market's program; the price is `decision` of the two accounts; exactly one
`UpdateOracle` call was made with it, to that program, with the market writable and account 2 marked as signer; no
account outside the call changed. Who can sign as account 2 is `SignsOnlyAsItself`. -/
def Cranked : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix → RanCalling crankAdapter c ms sg ix pid c' calls →
    ∃ (x : Query.Inputs (Fin 4)) (u : Update) (made : CpiCall),
      Saw x c ms sg ix pid ∧ (x.acct 0).owner = pid ∧ UInt64.ofNat (x.acct 0).data.size = Rec.Adapter.size ∧
      byteArrayReadU32 (x.acct 0).data (0 : UInt64).toNat = MAGIC_ADAPTER ∧
      x.key 3 = (Key.field 0 Rec.Adapter.percProgOff).get x ∧ x.key 1 = (Key.field 0 Rec.Adapter.marketOff).get x ∧
      (Key.field 1 Percolator.Rec.Market.dexOff).get x = (Key.field 0 Rec.Adapter.dexOff).get x ∧
      wordAt (x.acct 1).data Percolator.Rec.Market.marketIdOff = wordAt (x.acct 0).data Rec.Adapter.marketIdOff ∧
      (x.acct 1).owner = x.key 3 ∧ x.writable 1 = true ∧
      UInt64.ofNat (x.acct 1).data.size = Percolator.Rec.Market.size ∧
          byteArrayReadU32 (x.acct 1).data (0 : UInt64).toNat = MAGIC_MARKET ∧
      (decision (x.acct 0).data (x.acct 1).data ⟨c.slot, c.unixTimestamp⟩).eval = .ok u ∧
      calls = [made] ∧
      made.Is (x.key 3) (asked (x.key 1) (x.key 2)) (callData u) ∧
      WroteBut c c' pid [] [x.key 1]

/-- **The oracle signs only as itself.** Whoever a successful crank's call to Core names as signer has signed this
transaction, or is the address that this program derives from the `orac` tag, the adapter account's key and the bump
stored in the adapter. Nobody else can be made to sign. `Init` stores the canonical bump (`AdapterInit`); the crank
does not check it. -/
def SignsOnlyAsItself : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix → RanCalling crankAdapter c ms sg ix pid c' calls →
    ∃ x : Query.Inputs (Fin 4), Saw x c ms sg ix pid ∧
      ∀ made ∈ calls, ∀ key writable, made.hasAccount key writable true →
        key ∈ sg ∨ pdaMatchesBytes (keySeeds TAG_ORAC_AUTH (x.key 0)
          (byteArrayRead (x.acct 0).data Rec.Adapter.pdaBumpOff.toNat)) pid key = true

/-- **A record stores its side and no other.** After the words of a record are written to an adapter
account, that side holds `record` of the old side and the reading, and the other side is as it was. -/
def SidesStored : Prop :=
  ∀ (quote : Bool) (a : ChainAcct) (r : Reading) (slot : UInt64),
    a.data.size = Rec.Adapter.size.toNat →
    let new := afterWrites a (written quote a.data r slot).words
    sideOf new (sideAt quote) = record (sideOf a.data (sideAt quote)) r slot ∧
    sideOf new (sideAt (!quote)) = sideOf a.data (sideAt (!quote))

/-- **A crank uses what the record stored.** After an accepted record, take a crank of the same
adapter, with the adapter account as the record left it. The record was `Allowed` for a reading `r`
of its feed, and the one `UpdateOracle` call of the crank carries the `decision` made from exactly
the bytes that record wrote (`SidesStored` says what they hold). -/
def CrankUsesRecord : Prop :=
  ∀ entry quote format read, Recorded entry quote format read →
  ∀ (c c' d d' : Chain) (ms ms' : List TxAccMeta) (sg sg' : List Pubkey) (ix ix' : ByteArray)
    (pid : Pubkey) (calls calls' : List CpiCall),
    AgaveTxBounds c ms sg ix → RanCalling entry c ms sg ix pid c' calls →
    AgaveTxBounds d ms' sg' ix' → RanCalling crankAdapter d ms' sg' ix' pid d' calls' →
    ∀ adapter feed mkt auth prog rest rest', ms = adapter :: feed :: rest →
      ms' = adapter :: mkt :: auth :: prog :: rest' → d.accts adapter.key = c'.accts adapter.key →
      ∃ x r a u made,
        Saw x c ms sg ix pid ∧ Allowed quote format read x ⟨c.slot, c.unixTimestamp⟩ r ∧
        c.accts adapter.key = some a ∧
        (decision (afterWrites a (written quote a.data r c.slot).words)
          (d.acctOrEmpty mkt.key).data ⟨d.slot, d.unixTimestamp⟩).eval = .ok u ∧
        calls' = [made] ∧
        made.Is prog.key (asked mkt.key auth.key) (callData u)

/-- A successful crank on an adapter for a feed of the format `feed`, whose account 2 is the
canonical program address that the adapter signs with. With `afterHours` the market uses the average
and the recorded publication is too old; without it, neither. -/
def Runs (feed : UInt8) (afterHours : Bool) : Prop :=
  ∃ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (made : CpiCall) (x : Query.Inputs (Fin 4)),
    AgaveTxBounds c ms sg ix ∧ RanCalling crankAdapter c ms sg ix pid c' [made] ∧
    Saw x c ms sg ix pid ∧
    let adp := (x.acct 0).data
    CanonicalBump (Percolator.Oracles.Audit.AdapterInit.seeds (x.key 0)) pid (x.key 2)
      (byteArrayRead adp Rec.Adapter.pdaBumpOff.toNat) ∧
    byteArrayRead adp Rec.Adapter.feedTypeOff.toNat = feed ∧
    (byteArrayRead adp Rec.Adapter.flagsOff.toNat &&& FLAG_HYBRID_AH != 0) = afterHours ∧
    freshAt (feed == FEED_PYTH_V2) ⟨c.slot, c.unixTimestamp⟩ (wordAt adp (Rec.Adapter.baseSeenOff + SideOff.time))
      (wordAt adp Rec.Adapter.maxFeedAgeOff) = !afterHours

/-- A Crank succeeds and hands Core a price: with a custom feed, with a Pyth feed, and after
hours. -/
def Example : Prop := Runs FEED_CUSTOM false ∧ Runs FEED_PYTH_V2 false ∧ Runs FEED_CUSTOM true

/-- What a crank asks, on the accounts as they are: the adapter, the market it was set up for and
that market's program, with the adapter's signing address at account 2, and a price decision `u`. -/
structure Crankable (x : Query.Inputs (Fin 4)) (now : Now) (u : Update) : Prop where
  funded     : (x.acct 0).lamports ≠ 0
  adapter    : (x.acct 0).owner = x.pid ∧ (x.acct 0).data.size = Rec.Adapter.size.toNat ∧
                 byteArrayReadU32 (x.acct 0).data (0 : UInt64).toNat = MAGIC_ADAPTER
  core       : x.key 3 = (Key.field 0 Rec.Adapter.percProgOff).get x
  named      : x.key 1 = (Key.field 0 Rec.Adapter.marketOff).get x
  /-- The market that the adapter was set up for: its DEX and its number, not only its address. -/
  sameMarket : (Key.field 1 Percolator.Rec.Market.dexOff).get x = (Key.field 0 Rec.Adapter.dexOff).get x ∧
                wordAt (x.acct 1).data Percolator.Rec.Market.marketIdOff = wordAt (x.acct 0).data
                Rec.Adapter.marketIdOff
  market     : (x.acct 1).owner = x.key 3 ∧ (x.acct 1).data.size = Percolator.Rec.Market.size.toNat ∧
                 byteArrayReadU32 (x.acct 1).data (0 : UInt64).toNat = MAGIC_MARKET
  held       : (x.acct 1).lamports ≠ 0
  writable   : x.writable 1 = true ∧ (x.acct 1).executable = false
  authority  : CanonicalBump (Percolator.Oracles.Audit.AdapterInit.seeds (x.key 0)) x.pid (x.key 2)
                 (byteArrayRead (x.acct 0).data Rec.Adapter.pdaBumpOff.toNat)
  decided    : (decision (x.acct 0).data (x.acct 1).data now).eval = .ok u

/-- **A crankable adapter can be cranked, if Core accepts.** The instruction `[1]` with four different accounts that
are `Crankable` is a step of the chain, whoever sends it, as long as the called program accepts the call. It makes
exactly one call, `UpdateOracle` with the decision, to the market's program, with the market writable and account 2
signing, and no account outside that call changes. -/
def Works : Prop :=
  ∀ (d : Deployment), d.entrypoint = Oracle.Adapter.dispatch →
  ∀ (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (_returns : Handler.ReturnData),
    CpiPolicyNested d.progId cpi → PinnedUnlinked linked →
  ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
    ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg → AgaveTxBounds c ms sg ix →
    byteArrayRead ix 0 = 1 → 1 ≤ ix.size → 4 ≤ ms.length → ((ms.take 4).map TxAccMeta.key).Nodup →
  ∀ (x : Query.Inputs (Fin 4)) (u : Update), Saw x c ms sg ix d.progId →
    Crankable x ⟨c.slot, c.unixTimestamp⟩ u →
    (∀ c₁, Wrote c c₁ d.progId [] → LeanSVM.Verify.Accepts cpi (x.key 3) (callData u)
      (asked (x.key 1) (x.key 2)) c₁) →
    ∃ c' made, EntryStep d c (.ours ms sg ix [made]) c' ∧
      made.Is (x.key 3) (asked (x.key 1) (x.key 2)) (callData u) ∧
      WroteBut c c' d.progId [] [x.key 1]

/-- **With the real Core.** If the price that the crank decides is one that Core takes (`CoreWouldTake`: Core's own
`Allowed` of Op 4. This program is not Core itself), the crank succeeds. Nothing is assumed about what Core answers.
ASSUMED about Solana (`CoreAnswers`): a call of the real Core that would succeed does succeed. -/
def SucceedsWithTheRealCore : Prop :=
  ∀ (d : Deployment), d.entrypoint = Oracle.Adapter.dispatch →
  ∀ (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (_returns : Handler.ReturnData),
    CpiPolicyNested d.progId cpi → PinnedUnlinked linked →
  ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
    ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg → AgaveTxBounds c ms sg ix →
    byteArrayRead ix 0 = 1 → 1 ≤ ix.size → 4 ≤ ms.length → ((ms.take 4).map TxAccMeta.key).Nodup →
  ∀ (x : Inputs (Fin 4)) (u : Oracle.Update), Saw x c ms sg ix d.progId →
    Crankable x ⟨c.slot, c.unixTimestamp⟩ u →
    CoreWouldTake c d.progId (x.key 3) (x.key 1) (x.key 2) (callData u) →
    CoreAnswers cpi c d.progId (x.key 3) (x.key 1) (x.key 2) [] (callData u) →
    ∃ c' made, EntryStep d c (.ours ms sg ix [made]) c' ∧
      made.Is (x.key 3) (asked (x.key 1) (x.key 2)) (callData u) ∧
      WroteBut c c' d.progId [] [x.key 1]

/-- There is a chain on which all premises of `SucceedsWithTheRealCore` hold, with Core's program deployed at
account 3. -/
def RealExample : Prop :=
  ∃ (d : Deployment) (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (c : Chain) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (x : Query.Inputs (Fin 4)) (u : Update),
    d.entrypoint = Oracle.Adapter.dispatch ∧ Deployed (x.key 3) Percolator.Core.program cpi linked ∧
    CpiPolicyNested d.progId cpi ∧ PinnedUnlinked linked ∧
    ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg ∧ AgaveTxBounds c ms sg ix ∧
    byteArrayRead ix 0 = 1 ∧ 1 ≤ ix.size ∧ 4 ≤ ms.length ∧ ((ms.take 4).map TxAccMeta.key).Nodup ∧
    Saw x c ms sg ix d.progId ∧ Crankable x ⟨c.slot, c.unixTimestamp⟩ u ∧
    CoreWouldTake c d.progId (x.key 3) (x.key 1) (x.key 2) (callData u) ∧
    CoreAnswers cpi c d.progId (x.key 3) (x.key 1) (x.key 2) [] (callData u)

/-- The entries of `Record`, by the second byte: the format of the feed and the side. What each does is in
`AdapterRecordProgram.RecordProgram`. -/
def recordEntries : List (UInt8 × (Ptr → SolanaM Unit)) :=
  [(0, recordCustomBase), (1, recordPythBase), (2, recordChainlinkBase), (3, recordSwitchboardBase),
   (4, recordCustomQuote), (5, recordPythQuote), (6, recordChainlinkQuote), (7, recordSwitchboardQuote)]

/-- **There are three instructions.** A successful run of the program is one of Init, Crank and
Record, chosen by the first byte; a Record is one of `recordEntries`, chosen by the second. Anything
else, empty data included, is refused. -/
def OnlyThreeInstructions : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling Percolator.Oracle.Adapter.dispatch c ms sg ix pid c' calls →
    0 < ix.size ∧
      ((byteArrayRead ix 0 = 0 ∧ RanCalling Percolator.Oracle.Adapter.init c ms sg ix pid c' calls) ∨
        (byteArrayRead ix 0 = 1 ∧ RanCalling Percolator.Oracle.crankAdapter c ms sg ix pid c' calls) ∨
        (byteArrayRead ix 0 = 2 ∧ 2 ≤ ix.size ∧
          ∃ entry, (byteArrayRead ix 1, entry) ∈ recordEntries ∧ RanCalling entry c ms sg ix pid c' calls))

/-- `r` is what an allowed record of this side reads from the feed of the adapter, in one of the four
formats. `Allowed` says that the feed account and its owner are those fixed at Init. -/
def FromFeed (quote : Bool) (x : Query.Inputs (Fin 2)) (now : Handler.ClockNow) (r : Reading) : Prop :=
  Allowed quote FEED_CUSTOM (judged false (seeCustom 1)) x now r ∨
  Allowed quote FEED_PYTH_V2 (fun lim => pythReading lim quote) x now r ∨
  Allowed quote FEED_CHAINLINK (judged false (seeChainlink 1)) x now r ∨
  Allowed quote FEED_SWITCHBOARD (judged false (seeSwitchboard 1)) x now r

/-- **Every Record reads the adapter's own feed and writes the adapter.** The second byte is below 8;
from 4 on it records the quote side. The side gets what the feed holds, no other account changes and
no program is called. So there is no other kind of record. -/
def EveryRecordReadsTheFeed : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling Percolator.Oracle.Adapter.dispatch c ms sg ix pid c' calls →
    0 < ix.size → byteArrayRead ix 0 = 2 →
    2 ≤ ix.size ∧ byteArrayRead ix 1 < 8 ∧ calls = [] ∧
    ∃ x r, Saw x c ms sg ix pid ∧
      FromFeed (decide (4 ≤ byteArrayRead ix 1)) x ⟨c.slot, c.unixTimestamp⟩ r ∧
      Wrote c c' pid
        [(x.key 0, (written (decide (4 ≤ byteArrayRead ix 1)) (x.acct 0).data r c.slot).words)]

/-- **The adapter calls a program, and signs for it, only in Crank.** Which call that is, with which
price, is `AdapterCrankProgram.Cranked`. -/
def CallsOnlyInCrank : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling Percolator.Oracle.Adapter.dispatch c ms sg ix pid c' calls → calls ≠ [] →
    byteArrayRead ix 0 = 1 ∧ RanCalling Percolator.Oracle.crankAdapter c ms sg ix pid c' calls

/-- The account at `key` is an adapter of the program `pid`. -/
def IsAdapter (pid key : Pubkey) (c : Chain) : Prop :=
  ∃ a, c.accts key = some a ∧ a.owner = pid ∧ a.data.size = Rec.Adapter.size.toNat ∧ a.lamports ≠ 0 ∧
    byteArrayReadU32 a.data (0 : UInt64).toNat = MAGIC_ADAPTER

/-- What Init chose: the adapter's record without the average and the two recorded sides. -/
def settings (data : ByteArray) : Percolator.Oracle.Rec.Adapter :=
  { Percolator.Oracle.Rec.Adapter.readBytes data with
    average := 0, movedAt := 0,
    baseSeen := 0, baseLive := 0, baseId := 0, basePrice := 0, baseConf := 0, baseTime := 0,
    baseLookedAt := 0, quoteSeen := 0, quoteLive := 0, quoteId := 0, quotePrice := 0,
    quoteConf := 0, quoteTime := 0, quoteLookedAt := 0 }

/-- **An adapter stays, and its settings never change:** market (address, DEX and number) and its program,
feeds, their owners and formats, limits, average weight and limit, funding, and the bump of its oracle authority. -/
def SettingsFixed : Prop :=
  ∀ (d : Deployment), d.entrypoint = Percolator.Oracle.Adapter.dispatch →
  ∀ (c c' : Chain) (history : List TxEntry) (key : Pubkey),
    HistoryPath (EntryStep d) c history c' → IsAdapter d.progId key c →
    IsAdapter d.progId key c' ∧ settings (c'.acctOrEmpty key).data = settings (c.acctOrEmpty key).data

/-- The entry `e`, run on `s`, was a record of this side of the adapter at `key`, reading its feed,
and `s'` holds the side that the record makes from the one in `s`. -/
def RecordsTheFeed (quote : Bool) (dep : Deployment) (key : Pubkey) (s : Chain) (e : TxEntry) (s' : Chain) :
    Prop :=
  ∃ ms sg ix calls x r, e = .ours ms sg ix calls ∧ Saw x s ms sg ix dep.progId ∧ x.key 0 = key ∧
    FromFeed quote x ⟨s.slot, s.unixTimestamp⟩ r ∧
    sideOf (s'.acctOrEmpty key).data (sideAt quote) =
      record (sideOf (s.acctOrEmpty key).data (sideAt quote)) r s.slot

/-- What `held` reads from the adapter is at the end what it was at the start, or what some entry of
the history that satisfies `made` left there. -/
def FromStartOr {α : Type} (held : ByteArray → α) (made : Chain → TxEntry → Chain → Prop)
    (dep : Deployment) (key : Pubkey) (c : Chain) (history : List TxEntry) (c' : Chain) : Prop :=
  held (c'.acctOrEmpty key).data = held (c.acctOrEmpty key).data ∨
  ∃ before e after s s', history = before ++ e :: after ∧ HistoryPath (EntryStep dep) c before s ∧
    EntryStep dep s e s' ∧ HistoryPath (EntryStep dep) s' after c' ∧ made s e s' ∧
    held (c'.acctOrEmpty key).data = held (s'.acctOrEmpty key).data

/-- **Only a record of the pinned feed moves a side.** Over any history, a side of an adapter is what it
was, or what a record of that side that read the adapter's own feed left there. -/
def SidesComeFromTheFeed : Prop :=
  ∀ (d : Deployment), d.entrypoint = Percolator.Oracle.Adapter.dispatch →
  ∀ (c c' : Chain) (history : List TxEntry) (key : Pubkey) (quote : Bool),
    HistoryPath (EntryStep d) c history c' → IsAdapter d.progId key c →
    FromStartOr (fun data => sideOf data (sideAt quote)) (RecordsTheFeed quote d key) d key c history c'

/-- **So does the average:** only a record of the base feed changes it. -/
def AverageComesFromTheFeed : Prop :=
  ∀ (d : Deployment), d.entrypoint = Percolator.Oracle.Adapter.dispatch →
  ∀ (c c' : Chain) (history : List TxEntry) (key : Pubkey),
    HistoryPath (EntryStep d) c history c' → IsAdapter d.progId key c →
    FromStartOr (fun data => wordAt data Rec.Adapter.averageOff) (RecordsTheFeed false d key) d key c history c'

/-- What a side says was published: the number, price, confidence and time. -/
def publication (s : Side) : UInt64 × UInt64 × UInt64 × UInt64 := (s.id, s.price, s.conf, s.time)

/-- The entry `e`, run on `s`, was a record of this side of the adapter at `key` that read the usable
publication `p` from its feed. -/
def ReadTheFeed (quote : Bool) (dep : Deployment) (key : Pubkey) (p : UInt64 × UInt64 × UInt64 × UInt64)
    (s : Chain) (e : TxEntry) : Prop :=
  ∃ ms sg ix calls x r, e = .ours ms sg ix calls ∧ Saw x s ms sg ix dep.progId ∧ x.key 0 = key ∧
    FromFeed quote x ⟨s.slot, s.unixTimestamp⟩ r ∧ r.usable = true ∧ p = (r.id, r.price, r.conf, r.time)

/-- **A live price was recorded from the pinned feed.** If a side is live after a history, its
publication was live there before the history, or an entry of the history read it from the adapter's
own feed. Init leaves both sides empty (`AdapterInit.Effect`), so every live price was read from the
feed. -/
def LivePriceWasRecorded : Prop :=
  ∀ (d : Deployment), d.entrypoint = Percolator.Oracle.Adapter.dispatch →
  ∀ (c c' : Chain) (history : List TxEntry) (key : Pubkey) (quote : Bool),
    HistoryPath (EntryStep d) c history c' → IsAdapter d.progId key c →
    let old := sideOf (c.acctOrEmpty key).data (sideAt quote)
    let new := sideOf (c'.acctOrEmpty key).data (sideAt quote)
    new.live = true →
      (old.live = true ∧ publication new = publication old) ∨
      ∃ before e after s s', history = before ++ e :: after ∧ HistoryPath (EntryStep d) c before s ∧
        EntryStep d s e s' ∧ HistoryPath (EntryStep d) s' after c' ∧
        ReadTheFeed quote d key (publication new) s e

end OldCrank
