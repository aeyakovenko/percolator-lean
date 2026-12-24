import LeanSVM.Verify.DslArithU128
import Percolator.Oracle.Impl.AdapterRead

/-!
# Percolator.Oracles.Audit.AdapterRead

That a `Reading` is what the pinned feed's bytes say, per format. Account 1 is the feed, account 0
the adapter. Each sentence also says that reading never fails once the account is large enough, so
no content can block a record.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Audit.AdapterRead

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.OracleAdapter Percolator.Oracle

/-- Usable: a price in `(0, MAX_PRICE]`, young enough by the feed's own time, and narrow enough. -/
def Usable (pyth : Bool) (lim : Limits) (time : UInt64) (price conf : Nat) : Prop :=
  0 < price ∧ price ≤ 1000000000000 ∧ freshAt pyth lim.now time lim.maxAge = true ∧
    lim.maxConf ≤ 10000 ∧ conf ≤ price * lim.maxConf.toNat / 10000

/-- `r` reports a publication: `wellFormed` decides `ok`; then `id` is its number, `usable` decides
`r.usable`, and a good one carries these values. -/
structure Says (r : Reading) (wellFormed : Prop) (id time : UInt64) (price conf : Nat)
    (good : Prop) : Prop where
  ok     : r.ok = true ↔ wellFormed
  id     : wellFormed → r.id = id
  usable : wellFormed → (r.usable = true ↔ good)
  values : wellFormed → good → r.price.toNat = price ∧ r.conf.toNat = conf ∧ r.time = time

/-- The custom feed: magic `FEED`, E6 price and confidence, published at a slot, which is also the
publication's number. -/
def Custom : Prop :=
  ∀ (l : Nat) lim (x : Inputs (Fin 2)), FeedOff.size ≤ UInt64.ofNat (x.acct 1).data.size →
    let data := (x.acct 1).data
    let price := byteArrayReadU64 data 8
    let conf := byteArrayReadU64 data 16
    let slot := byteArrayReadU64 data 24
    ∃ r, (customReading (l := l) lim).eval x = .ok r ∧
      Says r (byteArrayReadU32 data 0 = MAGIC_FEED ∧ slot ≤ lim.now.slot) slot slot price.toNat
        conf.toNat (Usable false lim slot price.toNat conf.toNat)

/-- A Pyth price update: full verification, the pinned feed id if one is pinned for this side, a
positive price with an exponent in `[-18, 6]`, not dated more than 30 s ahead, posted by now.
Price and confidence in E6 are rounded down and up; the number is the publish time. -/
def Pyth : Prop :=
  ∀ (l : Nat) lim quote (x : Inputs (Fin 2)), PythOff.minSize ≤ UInt64.ofNat (x.acct 1).data.size →
    let data := (x.acct 1).data
    let pinBit := if quote then FLAG_PIN_QFID else FLAG_PIN_FID
    let pinned := byteArrayRead (x.acct 0).data 7 &&& pinBit ≠ 0
    let fid := if quote then (Key.field 0 Rec.Adapter.quoteFeedIdOff).get x else (Key.field 0
        Rec.Adapter.feedIdOff).get x
    let price := byteArrayReadU64 data 73
    let conf := byteArrayReadU64 data 81
    let expo := byteArrayReadU32 data 89
    let time := byteArrayReadU64 data 93
    let priceE6 := DslArithU128.scaleE6SpecNat price.toNat expo false
    let confE6 := DslArithU128.scaleE6SpecNat conf.toNat expo true
    ∃ r, (pythReading (l := l) lim quote).eval x = .ok r ∧
      Says r
        (byteArrayReadU64 data 0 = DISC_PYTH_V2 ∧ byteArrayRead data 40 = 1 ∧
          (pinned → (Key.field 1 PythOff.feedId).get x = fid) ∧
          0 < price.toNat ∧ price.toNat < 2 ^ 63 ∧
          -18 ≤ DslArithU128.i32Val expo ∧ DslArithU128.i32Val expo ≤ 6 ∧
          time.toNat < 2 ^ 63 ∧ lim.now.time.toNat < 2 ^ 63 ∧
          time.toNat ≤ lim.now.time.toNat + 30 ∧ byteArrayReadU64 data 125 ≤ lim.now.slot)
        time time priceE6 confE6 (Usable true lim time priceE6 confE6)

/-- The newest report of a Chainlink ring buffer: version 2, a positive answer with at most 18
decimals, published by now. Its number is the round; it has no confidence. The account has to hold
that report. -/
def Chainlink : Prop :=
  ∀ (l : Nat) lim (x : Inputs (Fin 2)),
    let data := (x.acct 1).data
    let len := (byteArrayReadU32 data 148).toUInt64
    let index := if len = 0 then 0 else ((byteArrayReadU32 data 152).toUInt64 + len - 1) % len
    let entry := 200 + index * 48
    248 ≤ UInt64.ofNat data.size → entry + 48 ≤ UInt64.ofNat data.size →
    let dec := byteArrayRead data 138
    let round := byteArrayReadU32 data 143
    let slot := byteArrayReadU64 data entry.toNat
    let lo := byteArrayReadU64 data (entry + 16).toNat
    let hi := byteArrayReadU64 data (entry + 24).toNat
    let price := DslArithU128.scaleE6SpecNat (hi.toNat * 2 ^ 64 + lo.toNat) (0 - dec.toUInt32) false
    ∃ r, (chainlinkReading (l := l) lim).eval x = .ok r ∧
      Says r
        (byteArrayReadU64 data 0 = DISC_CHAINLINK ∧ byteArrayRead data 8 = 2 ∧ round ≠ 0 ∧
          len ≠ 0 ∧ hi.toNat < 2 ^ 63 ∧ (hi ≠ 0 ∨ lo ≠ 0) ∧ dec ≤ 18 ∧ slot ≤ lim.now.slot)
        round.toUInt64 slot price 0 (Usable false lim slot price 0)

/-- A Switchboard result: samples, a positive value and a non-negative deviation in 18 decimals,
from a slot in `(0, now]`, which is also its number. -/
def Switchboard : Prop :=
  ∀ (l : Nat) lim (x : Inputs (Fin 2)), SwitchboardOff.minSize ≤ UInt64.ofNat (x.acct 1).data.size →
    let data := (x.acct 1).data
    let lo := byteArrayReadU64 data 2264
    let hi := byteArrayReadU64 data 2272
    let stdLo := byteArrayReadU64 data 2280
    let stdHi := byteArrayReadU64 data 2288
    let slot := byteArrayReadU64 data 2368
    let price := (hi.toNat * 2 ^ 64 + lo.toNat) / 10 ^ 12
    let conf := (stdHi.toNat * 2 ^ 64 + stdLo.toNat + 10 ^ 12 - 1) / 10 ^ 12
    ∃ r, (switchboardReading (l := l) lim).eval x = .ok r ∧
      Says r
        (byteArrayReadU64 data 0 = DISC_SWITCHBOARD ∧ byteArrayRead data 2360 ≠ 0 ∧ slot ≠ 0 ∧
          hi.toNat < 2 ^ 63 ∧ (hi ≠ 0 ∨ lo ≠ 0) ∧ stdHi.toNat < 2 ^ 63 ∧ slot ≤ lim.now.slot)
        slot slot price conf (Usable false lim slot price conf)

structure ReadPromises : Prop where
  custom      : Custom
  pyth        : Pyth
  chainlink   : Chainlink
  switchboard : Switchboard

end Percolator.Oracles.Audit.AdapterRead
