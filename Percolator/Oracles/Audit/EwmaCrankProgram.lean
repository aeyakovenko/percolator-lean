import LeanSVM.Verify.TransactionKept
import LeanSVM.Verify.TransactionHandler
import Percolator.EwmaOracle
import Percolator.Oracles.Audit.EwmaCrank

/-!
# Percolator.Oracles.Audit.EwmaCrankProgram

What one successful `EwmaOracle` crank did to the chain. The instruction is `[1, kind]`.
Accounts: `0: cfg`, `1: mkt`, `2: liveFeed`, `3: ewoPda`, `4: percProg`.

Kind 0 reads a Custom feed, kind 1 a Pyth feed, kind 2 a Chainlink feed, kind 3 a Switchboard feed,
kind 4 reads no feed
and steps a settling oracle. The price itself is decided by
`crankPlan`, about which `Percolator.Oracles.Audit.EwmaCrank` speaks.

What links these sentences, which are about the Lean program, to the ELF on chain is the lean-svm
compiler's certificate, checked by compiled validators and not by the Lean kernel.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Audit.EwmaCrankProgram

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt Percolator Percolator.EwmaOracle
open Percolator.Oracle Percolator.OracleAdapter

/-- The words of the config that the price decision reads. -/
def cfgOf (d : ByteArray) : CrankCfg where
  settled  := byteArrayReadU64 d Rec.Oracle.settledPriceOff.toNat
  lastLive := byteArrayReadU64 d Rec.Oracle.lastLivePriceOff.toNat
  decay    := byteArrayReadU64 d Rec.Oracle.decaySlotsOff.toNat
  horizon  := byteArrayReadU64 d Rec.Oracle.markHorizonSlotsOff.toNat
  maxConf  := byteArrayReadU64 d Rec.Oracle.maxConfBpsOff.toNat
  maxAge   := byteArrayReadU64 d Rec.Oracle.maxFeedAgeOff.toNat
  band     := byteArrayReadU16 d Rec.Oracle.ahBandBpsOff.toNat
  feedKind := byteArrayRead d Rec.Oracle.feedKindOff.toNat
  flags    := byteArrayRead d Rec.Oracle.flagsOff.toNat
  bump     := byteArrayRead d Rec.Oracle.pdaBumpOff.toNat

/-- The words of the market that the price decision reads. -/
def mktOf (d : ByteArray) : CrankMkt :=
  let word := fun (off : UInt64) => byteArrayReadU64 d off.toNat
  { mark := word Percolator.Rec.Market.markPriceOff
    lastSlot := word Percolator.Rec.Market.lastOracleSlotOff
    maxMove := word Percolator.Rec.Market.maxMoveBpsOff
    empty := word Percolator.Rec.Market.oiLongOff == 0 && word Percolator.Rec.Market.oiShortOff == 0 &&
      word Percolator.Rec.Market.rawBasisLongOff == 0 && word Percolator.Rec.Market.rawBasisShortOff == 0
    premium := word Percolator.Rec.Market.premiumEwmaOff }

/-- The live feed is the account fixed at Init, held by the owner fixed at Init. -/
def Pinned (x : Query.Inputs (Fin 5)) (kind : UInt8) : Prop :=
  byteArrayRead (x.acct 0).data Rec.Oracle.feedKindOff.toNat = kind ∧
  x.key 2 = (Key.field 0 Rec.Oracle.liveFeedOff).get x ∧
  (x.acct 2).owner = (Key.field 0 Rec.Oracle.liveFeedOwnerOff).get x

/-- **What a feed gives a crank or a settlement.** `s` is what the shared reader finds in the pinned
account, per format as `Percolator.Oracles.Audit.AdapterRead` says. There are three outcomes:
* **Refused:** the account is not a publication of its format, or the price is fresh and is 0 or
  above `MAX_PRICE`.
* **After hours:** a crank goes on without the price if it is not fresh (older than `maxAge` or dated
  in the future, whatever it says), or fresh with a confidence above `maxConfBps` of the price. A
  settlement is refused in both cases.
* **Used:** all the rest.

Here: the refusals, and that fresh means not dated in the future and young enough by the feed's own
time (`Percolator.Oracles.Audit.AdapterCrank.Age`). The confidence is judged by `crankPlan`
(`Percolator.Oracles.Audit.EwmaCrank`). -/
def Quoted (pyth : Bool) (s : Seen) (now : Now) (maxAge : UInt64) (q : Quote) : Prop :=
  s.formed = true ∧
  (q.fresh = true ↔ s.dated = true ∧ freshAt pyth now s.time maxAge = true) ∧
  (q.fresh = true → 0 < q.price ∧ q.price ≤ MAX_PRICE) ∧
  q.price = s.price ∧ q.conf = s.conf

/-- A Custom feed. -/
def CustomQuoted (x : Query.Inputs (Fin 5)) (now : Handler.ClockNow) (cfg : CrankCfg)
    (q : Quote) : Prop :=
  Pinned x Percolator.OracleAdapter.FEED_CUSTOM ∧
  ∃ s, (seeCustom (l := 2) (2 : Fin 5) ⟨now.slot, 0⟩).eval x = .ok s ∧
    Quoted false s ⟨now.slot, 0⟩ cfg.maxAge q

/-- A Chainlink feed. -/
def ChainlinkQuoted (x : Query.Inputs (Fin 5)) (now : Handler.ClockNow) (cfg : CrankCfg)
    (q : Quote) : Prop :=
  Pinned x Percolator.OracleAdapter.FEED_CHAINLINK ∧
  ∃ s, (seeChainlink (l := 2) (2 : Fin 5) ⟨now.slot, 0⟩).eval x = .ok s ∧
    Quoted false s ⟨now.slot, 0⟩ cfg.maxAge q

/-- A Switchboard feed. -/
def SwitchboardQuoted (x : Query.Inputs (Fin 5)) (now : Handler.ClockNow) (cfg : CrankCfg)
    (q : Quote) : Prop :=
  Pinned x Percolator.OracleAdapter.FEED_SWITCHBOARD ∧
  ∃ s, (seeSwitchboard (l := 2) (2 : Fin 5) ⟨now.slot, 0⟩).eval x = .ok s ∧
    Quoted false s ⟨now.slot, 0⟩ cfg.maxAge q

/-- A Pyth feed. A feed id given at Init must match. -/
def PythQuoted (x : Query.Inputs (Fin 5)) (now : Handler.ClockNow) (cfg : CrankCfg)
    (q : Quote) : Prop :=
  Pinned x Percolator.OracleAdapter.FEED_PYTH_V2 ∧
  ∃ s, (seePyth (l := 2) (2 : Fin 5) ⟨now.slot, now.unixTime⟩ ((cfg.flags &&& FLAG_PIN_LIVE_FID) != 0)
    (.field 0 Rec.Oracle.liveFeedIdOff)).eval x = .ok s ∧
    Quoted true s ⟨now.slot, now.unixTime⟩ cfg.maxAge q

/-- A settling crank reads no feed. -/
def NoQuote (_x : Query.Inputs (Fin 5)) (_now : Handler.ClockNow) (_cfg : CrankCfg)
    (q : Quote) : Prop := q = ⟨false, 0, 0⟩

/-- **One crank.** The accounts were the config of this program in state `state`, the market and the
program that it names, and the market belongs to that program. `crankPlan` decided on what those
accounts held. Then exactly one call was made: to that program, `UpdateOracle` with the decided
price, the market writable and account 3 marked as signer. Four words of the config hold the result,
and no other account that was not passed to the call changed. It does not say whose address account 3
is, or who else could sign for it. -/
def Cranked (state : UInt8)
    (quoted : Query.Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop)
    (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall) : Prop :=
  ∃ x : Query.Inputs (Fin 5), Saw x c ms sg ix pid ∧
    let cfg := (x.acct 0).data
    let mkt := (x.acct 1).data
    (x.acct 0).owner = pid ∧ x.writable 0 = true ∧ UInt64.ofNat cfg.size = Rec.Oracle.size ∧
    byteArrayReadU32 cfg (0 : UInt64).toNat = MAGIC_EWMA_ORACLE ∧
    byteArrayRead cfg Rec.Oracle.stateOff.toNat = state ∧
    x.key 4 = (Key.field 0 Rec.Oracle.percProgOff).get x ∧
    x.key 1 = (Key.field 0 Rec.Oracle.marketOff).get x ∧
    (x.acct 1).owner = x.key 4 ∧ UInt64.ofNat mkt.size = Percolator.Rec.Market.size ∧
    byteArrayReadU32 mkt (0 : UInt64).toNat = MAGIC_MARKET ∧
    ∃ (q : Quote) (o : CrankOut) (made : CpiCall),
      quoted x ⟨c.slot, c.unixTimestamp⟩ (cfgOf cfg) q ∧
      (crankPlan ⟨state, cfgOf cfg, mktOf mkt, c.slot, q⟩).eval = .ok o ∧
      calls = [made] ∧
      made.Is (x.key 4) [(x.key 1, true, false), (x.key 3, false, true)]
        (IxBytes.u8 IxOp.updateOracle
          (IxBytes.u64 o.mark (IxBytes.u8 0 (IxBytes.u64 0 IxBytes.nil)))).toBytes ∧
      WroteBut c c' pid
        [(x.key 0, (Writes.nil
          |>.put Rec.Oracle.lastCrankSlotOff c.slot
          |>.put Rec.Oracle.ewmaPriceOff o.mark
          |>.put Rec.Oracle.lastLivePriceOff o.lastLive
          |>.put 0 (patchStateWord0 (byteArrayReadU64 cfg 0)
            (if o.done then STATE_TERMINATED else state))).words)]
        [x.key 1]

/-- Every successful `[1, kind]` of this `kind` is one crank of the oracle in `state`. -/
def CrankOfKind (kind state : UInt8)
    (quoted : Query.Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop) : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling dispatch c ms sg ix pid c' calls →
    byteArrayRead ix 0 = 1 → byteArrayRead ix 1 = kind →
    Cranked state quoted c c' ms sg ix pid calls

/-- **There is no other crank.** A successful instruction with first byte 1 names one of the five
kinds; any other second byte, or none, is refused. -/
def OnlyKinds : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling dispatch c ms sg ix pid c' calls → byteArrayRead ix 0 = 1 →
    2 ≤ ix.size ∧ (byteArrayRead ix 1 = Percolator.OracleAdapter.FEED_CUSTOM ∨
      byteArrayRead ix 1 = Percolator.OracleAdapter.FEED_PYTH_V2 ∨
      byteArrayRead ix 1 = Percolator.OracleAdapter.FEED_CHAINLINK ∨
      byteArrayRead ix 1 = Percolator.OracleAdapter.FEED_SWITCHBOARD ∨
      byteArrayRead ix 1 = KIND_SETTLING)

structure CrankProgram : Prop where
  custom      : CrankOfKind Percolator.OracleAdapter.FEED_CUSTOM STATE_LIVE CustomQuoted
  pyth        : CrankOfKind Percolator.OracleAdapter.FEED_PYTH_V2 STATE_LIVE PythQuoted
  chainlink   : CrankOfKind Percolator.OracleAdapter.FEED_CHAINLINK STATE_LIVE ChainlinkQuoted
  switchboard : CrankOfKind Percolator.OracleAdapter.FEED_SWITCHBOARD STATE_LIVE SwitchboardQuoted
  settling    : CrankOfKind KIND_SETTLING STATE_SETTLING NoQuote
  onlyKinds   : OnlyKinds

end Percolator.Oracles.Audit.EwmaCrankProgram
