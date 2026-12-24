import Percolator.Oracles.Audit.EwmaCrankProgram
import Percolator.Oracles.Audit.EwmaSettle
import LeanSVM.Verify.TypedRecordLemmas
import LeanSVM.Verify.DslArithU128
import Percolator.Oracles.Proofs.AdapterRead

/-!
The old promises 3 to 6 of `Percolator.Oracles.Audit.EwmaOracle` (the crank and the settlement), restated over the
successful instructions of the program and proved from the new promises alone.

Changed or weaker than before:
- What says anything about the scaled quote of a Pyth feed now asks `maxConfBps` (settle: `settleMaxConfBps`) to be
  at most 10000, which is all that Init accepts (`Audit/EwmaInit`): `LivePrice`, the Pyth case of `crank_rejects`,
  the quote in
  `SettleRead.pyth` and the price-range item of `LatePyth`. The other facts about a Pyth settlement ask nothing.
  Today's reader reports a confidence above the price only as "wider", not as the exact number the old text named.
- `pow10Loop` went with the old handler; it is defined here, as it was. `EwoOff` and `MktOff` here name the words of
  today's records.
- The instruction is `[1, kind]` or `[2, kind]`; the old one had one byte and took the format from the config.
- A "successful run" is `RanCalling`: the handler of the calls is any that the chain allows (`CpiPolicyNested`), no
  longer any function at all.
- "Refused before any call" is "no successful run": a refused instruction changes nothing and its calls are undone.
- Accounts that did not change are said with `acctOrEmpty`.
- The band after hours is stated in whole numbers, `lastLive ± halfBand`; the old text computed `lastLive ± delta`
  in 64 bits, which agrees unless it wraps.
- `settle_accepted` does not state the age limit for Chainlink and Switchboard feeds. The page does:
  `SettlePromises.chainlink` and `.switchboard`.
- The old call bound (`UpdateOracleCpiBound`) also said that account 3 is the address of the config's seeds. The page
  says it in `SignsOnlyAsItself`: whoever signs the call has signed the transaction or has that address.

`ewmaOracle_triggerSettle_requires_active_and_fresh_pyth` of `Verify/TypedCompanionFixes` is
`triggerSettle_requires_active_and_fresh_pyth` below, from `settle_accepted`: the market is active and the Pyth
publication passes the old freshness test, with its age bounded by `effMaxAge`. The old row was the whole Pyth
settlement sentence: `settle_accepted` with `SettleRead.pyth` says the rest, except that the config was funded, the
market's size and marker, and that the confidence bound did not overflow, which today's page says as before.

Not derived: `ewmaOracle_crank_price_clamp_and_horizon`, `ewmaOracle_terminal_monotonic` and
`certified_ewmaOracle_crank_sound` of `Verify/TypedEwmaAndOcoSpecs`. They were about the old handler function and are
on no page. The names now state the new
pages.
-/
set_option autoImplicit false

namespace OldEwma
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.TypedRecord
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.EwmaOracle Percolator.OracleAdapter LeanSVM.Verify.DslArithU128
open Percolator.Oracles.Audit.EwmaCrank Percolator.Oracles.Audit.EwmaCrankProgram
open Percolator.Oracles.Audit.EwmaSettle

/-! ### Where the words are now, under the old names -/

namespace EwoOff
  abbrev size             : UInt64 := Percolator.EwmaOracle.Rec.Oracle.size
  abbrev lastCrankSlot    : UInt64 := Percolator.EwmaOracle.Rec.Oracle.lastCrankSlotOff
  abbrev ewmaPrice        : UInt64 := Percolator.EwmaOracle.Rec.Oracle.ewmaPriceOff
  abbrev lastLivePrice    : UInt64 := Percolator.EwmaOracle.Rec.Oracle.lastLivePriceOff
  abbrev settledPrice     : UInt64 := Percolator.EwmaOracle.Rec.Oracle.settledPriceOff
  abbrev expirySlot       : UInt64 := Percolator.EwmaOracle.Rec.Oracle.expirySlotOff
  abbrev settleMaxConfBps : UInt64 := Percolator.EwmaOracle.Rec.Oracle.settleMaxConfBpsOff
  abbrev settleFeedKind   : UInt64 := Percolator.EwmaOracle.Rec.Oracle.settleFeedKindOff
end EwoOff

namespace MktOff
  abbrev size           : UInt64 := Percolator.Rec.Market.size
  abbrev magic          : UInt64 := 0
  abbrev status         : UInt64 := Percolator.Rec.Market.statusOff
  abbrev oiLong         : UInt64 := Percolator.Rec.Market.oiLongOff
  abbrev oiShort        : UInt64 := Percolator.Rec.Market.oiShortOff
  abbrev rawBasisLong   : UInt64 := Percolator.Rec.Market.rawBasisLongOff
  abbrev rawBasisShort  : UInt64 := Percolator.Rec.Market.rawBasisShortOff
  abbrev markPrice      : UInt64 := Percolator.Rec.Market.markPriceOff
  abbrev lastOracleSlot : UInt64 := Percolator.Rec.Market.lastOracleSlotOff
  abbrev maxMoveBps     : UInt64 := Percolator.Rec.Market.maxMoveBpsOff
  abbrev premiumEwma    : UInt64 := Percolator.Rec.Market.premiumEwmaOff
end MktOff

/-! ### The old words: the config, the two feed formats -/

structure EwmaView where
  magic            : UInt32
  state            : UInt8
  pdaBump          : UInt8
  feedKind         : UInt8
  settleFeedKind   : UInt8
  flags            : UInt8
  mode             : UInt8
  ahBandBps        : UInt16
  percProg         : Pubkey
  market           : Pubkey
  liveFeed         : Pubkey
  liveFeedOwner    : Pubkey
  liveFeedId       : Pubkey
  settleFeed       : Pubkey
  settleFeedOwner  : Pubkey
  settleFeedId     : Pubkey
  maxFeedAge       : UInt64
  maxConfBps       : UInt64
  markHorizonSlots : UInt64
  expirySlot       : UInt64
  minSettlePrice   : UInt64
  maxSettlePrice   : UInt64
  settleMaxAge     : UInt64
  settleMaxConfBps : UInt64
  ewmaPrice        : UInt64
  settledPrice     : UInt64
  lastCrankSlot    : UInt64
  decaySlots       : UInt64
  lastLivePrice    : UInt64

def readEwma (data : ByteArray) : EwmaView :=
  { magic            := byteArrayReadU32 data 0
  , state            := byteArrayRead data 4
  , pdaBump          := byteArrayRead data 5
  , feedKind         := byteArrayRead data 6
  , settleFeedKind   := byteArrayRead data 7
  , flags            := byteArrayRead data 8
  , mode             := byteArrayRead data 9
  , ahBandBps        := byteArrayReadU16 data 10
  , percProg         := byteArrayReadPubkey data 16
  , market           := byteArrayReadPubkey data 48
  , liveFeed         := byteArrayReadPubkey data 80
  , liveFeedOwner    := byteArrayReadPubkey data 112
  , liveFeedId       := byteArrayReadPubkey data 144
  , settleFeed       := byteArrayReadPubkey data 176
  , settleFeedOwner  := byteArrayReadPubkey data 208
  , settleFeedId     := byteArrayReadPubkey data 240
  , maxFeedAge       := byteArrayReadU64 data 272
  , maxConfBps       := byteArrayReadU64 data 280
  , markHorizonSlots := byteArrayReadU64 data 288
  , expirySlot       := byteArrayReadU64 data 296
  , minSettlePrice   := byteArrayReadU64 data 304
  , maxSettlePrice   := byteArrayReadU64 data 312
  , settleMaxAge     := byteArrayReadU64 data 320
  , settleMaxConfBps := byteArrayReadU64 data 328
  , ewmaPrice        := byteArrayReadU64 data 336
  , settledPrice     := byteArrayReadU64 data 344
  , lastCrankSlot    := byteArrayReadU64 data 352
  , decaySlots       := byteArrayReadU64 data 360
  , lastLivePrice    := byteArrayReadU64 data 368 }

def EwmaImmutableEq (v1 v0 : EwmaView) : Prop :=
  v1.magic = v0.magic ∧ v1.pdaBump = v0.pdaBump ∧ v1.feedKind = v0.feedKind ∧
  v1.settleFeedKind = v0.settleFeedKind ∧ v1.flags = v0.flags ∧ v1.mode = v0.mode ∧
  v1.ahBandBps = v0.ahBandBps ∧ v1.percProg = v0.percProg ∧ v1.market = v0.market ∧
  v1.liveFeed = v0.liveFeed ∧ v1.liveFeedOwner = v0.liveFeedOwner ∧ v1.liveFeedId = v0.liveFeedId ∧
  v1.settleFeed = v0.settleFeed ∧ v1.settleFeedOwner = v0.settleFeedOwner ∧ v1.settleFeedId = v0.settleFeedId ∧
  v1.maxFeedAge = v0.maxFeedAge ∧ v1.maxConfBps = v0.maxConfBps ∧ v1.markHorizonSlots = v0.markHorizonSlots ∧
  v1.expirySlot = v0.expirySlot ∧ v1.minSettlePrice = v0.minSettlePrice ∧ v1.maxSettlePrice = v0.maxSettlePrice ∧
  v1.settleMaxAge = v0.settleMaxAge ∧ v1.settleMaxConfBps = v0.settleMaxConfBps ∧ v1.decaySlots = v0.decaySlots

/-- The old scaling loop, gone with the old handler. -/
def pow10Loop (acc n : UInt64) : UInt64 :=
  if h : n = 0 then acc
  else pow10Loop (acc * 10) (n - 1)
termination_by n.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < n.toNat := by
    have hne : n.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
  omega

def pythScaleOk (rawPrice rawConf : UInt64) (rawExpo : UInt32) (feedP feedC : UInt64) : Prop :=
  if (rawExpo &&& 0x80000000) != 0 then
    let negExp := (0 - rawExpo).toUInt64
    negExp ≤ 18 ∧
    (if negExp == 6 then
      feedP = rawPrice ∧ feedC = rawConf
    else if negExp > 6 then
      let div := pow10Loop 1 (negExp - 6)
      feedP = rawPrice / div ∧
      feedC = rawConf / div + (if rawConf % div != 0 then 1 else 0)
    else
      let mult := pow10Loop 1 (6 - negExp)
      feedP = rawPrice * mult ∧ feedP / mult = rawPrice ∧
      feedC = rawConf * mult ∧ feedC / mult = rawConf) ∧
    0 < feedP ∧ feedP ≤ MAX_PRICE
  else
    let posExp := rawExpo.toUInt64
    let mult := pow10Loop 1 (posExp + 6)
    posExp ≤ 6 ∧
    feedP = rawPrice * mult ∧ feedC = rawConf * mult ∧
    feedP / mult = rawPrice ∧ 0 < feedP ∧ feedP ≤ MAX_PRICE ∧
    (rawConf = 0 ∨ feedC / mult = rawConf)

def pythFreshOk (data : ByteArray) (curSlot curTs maxAge : UInt64) : Prop :=
  let pubTime := byteArrayReadU64 data 93
  let posted := byteArrayReadU64 data 125
  (pubTime >>> 63) = 0 ∧ (curTs >>> 63) = 0 ∧
  ((pubTime ≤ curTs ∧ curTs - pubTime ≤ maxAge) ∨ (curTs < pubTime ∧ pubTime - curTs ≤ 30)) ∧
  posted ≤ curSlot

def pythValidQuote (b : ByteArray) (curSlot curTs maxAge maxConfBps feedP feedC : UInt64) : Prop :=
  PythOff.minSize.toNat ≤ b.size ∧ byteArrayReadU64 b 0 = DISC_PYTH_V2 ∧
  byteArrayRead b PythOff.verLevel.toNat = 1 ∧
  0 < byteArrayReadU64 b PythOff.price.toNat ∧ (byteArrayReadU64 b PythOff.price.toNat >>> 63) = 0 ∧
  pythFreshOk b curSlot curTs maxAge ∧
  pythScaleOk (byteArrayReadU64 b PythOff.price.toNat) (byteArrayReadU64 b PythOff.conf.toNat)
    (byteArrayReadU32 b PythOff.expo.toNat) feedP feedC ∧
  feedC.toNat ≤ feedP.toNat * maxConfBps.toNat / BPS_DEN.toNat

def customValidQuote (b : ByteArray) (curSlot maxAge maxConfBps feedP feedC : UInt64) : Prop :=
  let price := byteArrayReadU64 b FeedOff.price.toNat
  let conf := byteArrayReadU64 b FeedOff.conf.toNat
  let publishSlot := byteArrayReadU64 b FeedOff.publishSlot.toNat
  FeedOff.size.toNat ≤ b.size ∧ byteArrayReadU32 b FeedOff.magic.toNat = MAGIC_FEED ∧
  publishSlot ≤ curSlot ∧ curSlot - publishSlot ≤ maxAge ∧
  0 < price ∧ price ≤ MAX_PRICE ∧ conf.toNat ≤ price.toNat * maxConfBps.toNat / BPS_DEN.toNat ∧
  feedP = price ∧ feedC = conf

def ewmaLiveStepBound (curMark maxAllowedNat : Nat) (feedP cpiNewP : UInt64) (isEmpty : Bool) : Prop :=
  let flooredP := if feedP < BPS_DEN then BPS_DEN else feedP
  (isEmpty = true → cpiNewP = flooredP) ∧
  (isEmpty = false →
    min curMark flooredP.toNat ≤ cpiNewP.toNat ∧
    cpiNewP.toNat ≤ max curMark flooredP.toNat ∧
    (if curMark ≤ cpiNewP.toNat then cpiNewP.toNat - curMark ≤ maxAllowedNat
     else curMark - cpiNewP.toNat ≤ maxAllowedNat))

/-! ### What the two feed readers accepted -/

theorem eval_ok_bind {ι α β : Type} {l : Nat} {q : Query ι l α} {f : α → Query ι l β} {x : Query.Inputs ι}
    {y : β} : (q >>= f).eval x = .ok y ↔ ∃ a, q.eval x = .ok a ∧ (f a).eval x = .ok y := by
  change (q.eval x >>= fun a => (f a).eval x) = .ok y ↔ _
  cases q.eval x
  · exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  · exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, same, h⟩ => by
      cases same
      exact h⟩

theorem eval_ok_check {ι : Type} {l : Nat} {b : Bool} {err : UInt64} {x : Query.Inputs ι} {u : Unit} :
    (Query.check (ι := ι) (l := l) b err).eval x = .ok u ↔ b = true := by
  cases b
  · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem size_le {n : Nat} {k : UInt64} (h : UInt64.ofNat n ≥ k) : k.toNat ≤ n := by
  rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat'] at h
  exact Nat.le_trans h (Nat.mod_le _ _)

/-- What an accepted Custom reading says. -/
structure CustomRead (b : ByteArray) (slot maxAge : UInt64) (q : Percolator.EwmaOracle.Quote) : Prop where
  size  : FeedOff.size.toNat ≤ b.size
  magic : byteArrayReadU32 b FeedOff.magic.toNat = MAGIC_FEED
  price : q.price = byteArrayReadU64 b FeedOff.price.toNat
  conf  : q.conf = byteArrayReadU64 b FeedOff.conf.toNat
  fresh : q.fresh = true ↔
    byteArrayReadU64 b FeedOff.publishSlot.toNat ≤ slot ∧
    slot - byteArrayReadU64 b FeedOff.publishSlot.toNat ≤ maxAge
  range : q.fresh = true → 0 < q.price ∧ q.price ≤ MAX_PRICE

theorem custom_read {ι : Type} {l : Nat} {i : ι} {now : Percolator.Oracle.Now} {maxAge : UInt64}
    {x : Query.Inputs ι} {s : Percolator.Oracle.Seen} {q : Percolator.EwmaOracle.Quote}
    (h : (Percolator.Oracle.seeCustom (l := l) i now).eval x = .ok s) (quoted : Quoted false s now maxAge q) :
    CustomRead (x.acct i).data now.slot maxAge q := by
  unfold Percolator.Oracle.seeCustom at h
  obtain ⟨_, size, h⟩ := eval_ok_bind.mp h
  cases size
  obtain ⟨_, long, h⟩ := eval_ok_bind.mp h
  replace long := of_decide_eq_true (eval_ok_check.mp long)
  obtain ⟨_, magic, h⟩ := eval_ok_bind.mp h
  cases magic
  obtain ⟨_, price, h⟩ := eval_ok_bind.mp h
  cases price
  obtain ⟨_, conf, h⟩ := eval_ok_bind.mp h
  cases conf
  obtain ⟨_, pub, h⟩ := eval_ok_bind.mp h
  cases pub
  cases Except.ok.inj h
  obtain ⟨formed, fresh, range, price, conf⟩ := quoted
  refine ⟨size_le long, beq_iff_eq.mp formed, price, conf, fresh.trans ?_, range⟩
  simp only [Percolator.Oracle.freshAt, Bool.false_eq_true, ↓reduceIte, ge_iff_le, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem pow10_eq (n acc : UInt64) : pow10Loop acc n = acc * UInt64.ofNat (10 ^ n.toNat) := by
  induction h : n.toNat generalizing n acc with
  | zero =>
    have zero : n = 0 := UInt64.toNat_inj.mp h
    rw [pow10Loop, dite_eq_left zero, Nat.pow_zero]
    exact (UInt64.mul_one acc).symm
  | succ k ih =>
    have ne : n ≠ 0 := fun z => by
      rw [z] at h
      exact absurd h (by simp)
    have less : (n - 1).toNat = k := by
      have one : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), one]
      omega
    rw [pow10Loop, dite_eq_right ne, ih _ _ less, Nat.pow_succ', UInt64.ofNat_mul, UInt64.mul_assoc]
    rfl

theorem pow10_toNat {n : UInt64} (h : n.toNat ≤ 19) : (pow10Loop 1 n).toNat = 10 ^ n.toNat := by
  have small : 10 ^ n.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) h) (by decide)
  rw [pow10_eq, UInt64.one_mul, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]

/-- The two signs of a Pyth exponent. -/
theorem expo_sign (e : UInt32) :
    ((e &&& 0x80000000) != 0) = true ∧ 2 ^ 31 ≤ e.toNat ∨
    ((e &&& 0x80000000) != 0) = false ∧ e.toNat < 2 ^ 31 := by
  have top : (e &&& 0x80000000 = 0) ↔ e.toNat < 2 ^ 31 := by
    have and : (e &&& 0x80000000).toNat = e.toNat &&& 2 ^ 31 := by
      rw [UInt32.toNat_and]
      rfl
    rw [← UInt32.toNat_inj, and, UInt32.toNat_zero]
    cases bit : e.toNat.testBit 31 with
    | true =>
      have big := Nat.ge_two_pow_of_testBit bit
      refine ⟨fun zero => ?_, fun low => by omega⟩
      have at31 := congrArg (Nat.testBit · 31) zero
      simp only [Nat.testBit_and, bit, Nat.testBit_two_pow_self, Bool.and_self, Nat.zero_testBit] at at31
      cases at31
    | false =>
      have zero : e.toNat &&& 2 ^ 31 = 0 := Nat.eq_of_testBit_eq fun i => by
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases top : 31 = i
        · rw [← top, bit, Bool.false_and]
        · rw [decide_eq_false top, Bool.and_false]
      refine ⟨fun _ => Nat.lt_pow_two_of_testBit _ fun i ge => ?_, fun _ => zero⟩
      by_cases top : i = 31
      · rw [top, bit]
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
  by_cases h : e.toNat < 2 ^ 31
  · exact .inr ⟨by
      rw [bne_eq_false_iff_eq]
      exact top.mpr h, h⟩
  · exact .inl ⟨bne_iff_ne.mpr fun z => h (top.mp z), by omega⟩

theorem times_iff (a m p : UInt64) (pos : 0 < m.toNat) : p = a * m ∧ p / m = a ↔ p.toNat = a.toNat * m.toNat := by
  constructor
  · rintro ⟨rfl, back⟩
    have h := congrArg UInt64.toNat back
    rw [UInt64.toNat_div, UInt64.toNat_mul] at h
    rw [UInt64.toNat_mul]
    have le : (a.toNat * m.toNat) % 2 ^ 64 ≤ a.toNat * m.toNat := Nat.mod_le _ _
    have ge := (Nat.le_div_iff_mul_le pos).mp (Nat.le_of_eq h.symm)
    omega
  · intro h
    have small := p.toNat_lt
    refine ⟨UInt64.toNat_inj.mp ?_, UInt64.toNat_inj.mp ?_⟩
    · rw [UInt64.toNat_mul, ← h, Nat.mod_eq_of_lt small]
    · rw [UInt64.toNat_div, h, Nat.mul_div_cancel _ pos]

theorem ceil_div (n d : Nat) (pos : 0 < d) : (n + d - 1) / d = n / d + if n % d = 0 then 0 else 1 := by
  have split : n / d * d + n % d = n := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod n d
  have less := Nat.mod_lt n pos
  by_cases exact : n % d = 0
  · rw [ite_eq_left exact, Nat.add_zero]
    refine Nat.div_eq_of_lt_le ?_ ?_
    · omega
    · rw [Nat.add_mul, Nat.one_mul]
      omega
  · rw [ite_eq_right exact]
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega

/-- The old scaling relation and the number that the reader computes. -/
theorem scale_iff (raw rawConf : UInt64) (e : UInt32) (p c : UInt64)
    (range : if ((e &&& 0x80000000) != 0) = true then (0 - e) ≤ 18 else e ≤ 6) :
    pythScaleOk raw rawConf e p c ↔
      p.toNat = scaleE6SpecNat raw.toNat e false ∧ c.toNat = scaleE6SpecNat rawConf.toNat e true ∧
      0 < p ∧ p ≤ MAX_PRICE := by
  have small := e.toNat_lt
  rcases expo_sign e with ⟨sign, high⟩ | ⟨sign, low⟩
  · rw [ite_eq_left sign, UInt32.le_iff_toNat_le, UInt32.toNat_sub] at range
    change (2 ^ 32 - e.toNat + 0) % 2 ^ 32 ≤ 18 at range
    have negExp : (0 - e).toUInt64.toNat = 2 ^ 32 - e.toNat := by
      rw [UInt32.toNat_toUInt64, UInt32.toNat_sub]
      change (2 ^ 32 - e.toNat + 0) % 2 ^ 32 = _
      omega
    have value : i32Val e = (e.toNat : Int) - 2 ^ 32 := by
      unfold i32Val
      rw [ite_eq_right (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, k = 2 ^ 32 - e.toNat := ⟨_, rfl⟩
    have k18 : k ≤ 18 := by omega
    have within : (0 - e).toUInt64 ≤ 18 := UInt64.le_iff_toNat_le.mpr (by
      rw [negExp, ← hk]
      exact k18)
    have spec : ∀ (n : Nat) (ceil : Bool), scaleE6SpecNat n e ceil =
        if k ≤ 6 then n * 10 ^ (6 - k) else if ceil then (n + 10 ^ (k - 6) - 1) / 10 ^ (k - 6)
          else n / 10 ^ (k - 6) := by
      intro n ceil
      unfold scaleE6SpecNat
      rw [value]
      by_cases six : k ≤ 6
      · rw [ite_eq_left six, ite_eq_left (by omega)]
        congr 2
        omega
      · have down : (-((e.toNat : Int) - 2 ^ 32 + 6)).toNat = k - 6 := by omega
        rw [ite_eq_right six, ite_eq_right (by omega), down]
    unfold pythScaleOk
    rw [ite_eq_left sign]
    simp only [spec]
    have six : (6 : UInt64).toNat = 6 := rfl
    have isSix : ((0 - e).toUInt64 == 6) = true ↔ k = 6 := by
      rw [beq_iff_eq, ← UInt64.toNat_inj, negExp, ← hk, six]
    have above : (0 - e).toUInt64 > 6 ↔ 6 < k := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, negExp, ← hk, six]
    by_cases h6 : k = 6
    · rw [ite_eq_left (isSix.mpr h6)]
      subst h6
      simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, Nat.pow_zero, Nat.mul_one, UInt64.toNat_inj]
      exact ⟨fun ⟨_, ⟨a, b⟩, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨within, ⟨a, b⟩, c, d⟩⟩
    rw [ite_eq_right (mt isSix.mp h6)]
    by_cases hi : 6 < k
    · rw [ite_eq_left (above.mpr hi)]
      have sub : ((0 - e).toUInt64 - 6).toNat = k - 6 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
            rw [negExp, ← hk, six]
            omega)), negExp,
          ← hk, six]
      have div : (pow10Loop 1 ((0 - e).toUInt64 - 6)).toNat = 10 ^ (k - 6) := by
        rw [pow10_toNat (by
            rw [sub]
            omega), sub]
      have pos : 0 < 10 ^ (k - 6) := Nat.pow_pos (by decide)
      have big : 10 ≤ 10 ^ (k - 6) := by
        have := Nat.pow_le_pow_right (n := 10) (by decide) (show 1 ≤ k - 6 by omega)
        simpa using this
      generalize pow10Loop 1 ((0 - e).toUInt64 - 6) = d at div ⊢
      have quotient : (rawConf / d + if (rawConf % d != 0) = true then 1 else 0).toNat =
          (rawConf.toNat + 10 ^ (k - 6) - 1) / 10 ^ (k - 6) := by
        have bound : rawConf.toNat / 10 ^ (k - 6) ≤ rawConf.toNat / 10 := Nat.div_le_div_left big (by decide)
        have fits := rawConf.toNat_lt
        have isZero : (rawConf % d != 0) = true ↔ rawConf.toNat % 10 ^ (k - 6) ≠ 0 := by
          rw [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, div]
          rfl
        rw [ceil_div _ _ pos, UInt64.toNat_add, UInt64.toNat_div, div]
        have next : rawConf.toNat / 10 ^ (k - 6) + 1 < 2 ^ 64 := by omega
        by_cases z : rawConf.toNat % 10 ^ (k - 6) = 0
        · rw [ite_eq_right (mt isZero.mp (not_not_intro z)), ite_eq_left z, UInt64.toNat_zero, Nat.add_zero]
          exact Nat.mod_eq_of_lt (Nat.lt_of_succ_lt next)
        · rw [ite_eq_left (isZero.mpr z), ite_eq_right z, UInt64.toNat_one]
          exact Nat.mod_eq_of_lt next
      have first : p = raw / d ↔ p.toNat = raw.toNat / 10 ^ (k - 6) := by
        rw [← UInt64.toNat_inj, UInt64.toNat_div, div]
      have second : c = rawConf / d + (if (rawConf % d != 0) = true then 1 else 0) ↔
          c.toNat = (rawConf.toNat + 10 ^ (k - 6) - 1) / 10 ^ (k - 6) := by
        rw [← UInt64.toNat_inj, quotient]
      have no6 : ¬ k ≤ 6 := by omega
      simp only [ite_eq_right no6, Bool.false_eq_true, ↓reduceIte, first, second]
      exact ⟨fun ⟨_, ⟨a, b⟩, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨within, ⟨a, b⟩, c, d⟩⟩
    · rw [ite_eq_right (mt above.mp hi)]
      have sub : (6 - (0 - e).toUInt64).toNat = 6 - k := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
            rw [negExp, ← hk, six]
            omega)), negExp,
          ← hk, six]
      have mult : (pow10Loop 1 (6 - (0 - e).toUInt64)).toNat = 10 ^ (6 - k) := by
        rw [pow10_toNat (by
            rw [sub]
            omega), sub]
      have pos : 0 < (pow10Loop 1 (6 - (0 - e).toUInt64)).toNat := by
        rw [mult]
        exact Nat.pow_pos (by decide)
      have one := times_iff raw _ p pos
      have two := times_iff rawConf _ c pos
      rw [mult] at one two
      rw [ite_eq_left (show k ≤ 6 by omega), ite_eq_left (show k ≤ 6 by omega), ← one, ← two]
      exact ⟨fun ⟨_, ⟨a, b, c, d⟩, e, f⟩ => ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩,
        fun ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩ => ⟨within, ⟨a, b, c, d⟩, e, f⟩⟩
  · rw [ite_eq_right (by
      rw [sign]
      decide)] at range
    have six : e.toNat ≤ 6 := UInt32.le_iff_toNat_le.mp range
    have value : i32Val e = (e.toNat : Int) := by
      unfold i32Val
      rw [ite_eq_left low]
    have spec : ∀ (n : Nat) (ceil : Bool), scaleE6SpecNat n e ceil = n * 10 ^ (e.toNat + 6) := by
      intro n ceil
      unfold scaleE6SpecNat
      rw [value, ite_eq_left (by omega)]
      congr 2
    have posExp : e.toUInt64.toNat = e.toNat := UInt32.toNat_toUInt64 e
    have six64 : (6 : UInt64).toNat = 6 := rfl
    have add : (e.toUInt64 + 6).toNat = e.toNat + 6 := by
      rw [UInt64.toNat_add, posExp, six64]
      omega
    have mult : (pow10Loop 1 (e.toUInt64 + 6)).toNat = 10 ^ (e.toNat + 6) := by
      rw [pow10_toNat (by
          rw [add]
          omega), add]
    have pos : 0 < (pow10Loop 1 (e.toUInt64 + 6)).toNat := by
      rw [mult]
      exact Nat.pow_pos (by decide)
    have one := times_iff raw _ p pos
    have two := times_iff rawConf _ c pos
    rw [mult] at one two
    have within : e.toUInt64 ≤ 6 := UInt64.le_iff_toNat_le.mpr (by
        rw [posExp, six64]
        exact six)
    unfold pythScaleOk
    rw [ite_eq_right (by
        rw [sign]
        decide)]
    simp only [spec, ← one, ← two]
    constructor
    · rintro ⟨-, hp, hc, back, above, cap, conf⟩
      refine ⟨⟨hp, back⟩, ⟨hc, ?_⟩, above, cap⟩
      rcases conf with zero | same
      · rw [hc, zero, UInt64.zero_mul, UInt64.zero_div]
      · exact same
    · rintro ⟨⟨hp, back⟩, ⟨hc, same⟩, above, cap⟩
      exact ⟨within, hp, hc, back, above, cap, .inr same⟩

/-- What an accepted Pyth reading says. The price is scaled as the old text said; the confidence is,
when the scaled confidence is at most the scaled price (above it the reader now says only "wider"). -/
structure PythRead (b : ByteArray) (pin : Bool) (fid : Pubkey) (slot ts maxAge : UInt64)
    (q : Percolator.EwmaOracle.Quote) : Prop where
  size  : PythOff.minSize.toNat ≤ b.size
  disc  : byteArrayReadU64 b 0 = DISC_PYTH_V2
  ver   : byteArrayRead b PythOff.verLevel.toNat = 1
  id    : pin = true → byteArrayReadPubkey b PythOff.feedId.toNat = fid
  price : 0 < byteArrayReadU64 b PythOff.price.toNat ∧ (byteArrayReadU64 b PythOff.price.toNat >>> 63) = 0
  fresh : q.fresh = true ↔ pythFreshOk b slot ts maxAge
  expo  : if ((byteArrayReadU32 b PythOff.expo.toNat &&& 0x80000000) != 0) = true
      then (0 - byteArrayReadU32 b PythOff.expo.toNat) ≤ 18 else byteArrayReadU32 b PythOff.expo.toNat ≤ 6
  scaled : q.fresh = true →
    scaleE6SpecNat (byteArrayReadU64 b PythOff.conf.toNat).toNat (byteArrayReadU32 b PythOff.expo.toNat) true ≤
      scaleE6SpecNat (byteArrayReadU64 b PythOff.price.toNat).toNat (byteArrayReadU32 b PythOff.expo.toNat) false →
    pythScaleOk (byteArrayReadU64 b PythOff.price.toNat) (byteArrayReadU64 b PythOff.conf.toNat)
      (byteArrayReadU32 b PythOff.expo.toNat) q.price q.conf
  narrow : q.fresh = true → q.conf ≤ q.price →
    scaleE6SpecNat (byteArrayReadU64 b PythOff.conf.toNat).toNat (byteArrayReadU32 b PythOff.expo.toNat) true ≤
      scaleE6SpecNat (byteArrayReadU64 b PythOff.price.toNat).toNat (byteArrayReadU32 b PythOff.expo.toNat) false

theorem top_bit (w : UInt64) (h : w.toNat < 2 ^ 63) : (w >>> 63) = 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight]
  change w.toNat >>> (63 % 64) = 0
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt h

theorem top_bit_lt (w : UInt64) (h : (w >>> 63) = 0) : w.toNat < 2 ^ 63 := by
  have h' := congrArg UInt64.toNat h
  rw [UInt64.toNat_shiftRight] at h'
  change w.toNat >>> (63 % 64) = 0 at h'
  rw [Nat.shiftRight_eq_div_pow] at h'
  exact (Nat.div_eq_zero_iff.mp h').resolve_left (by decide)

theorem expo_range (e : UInt32) (low : -18 ≤ i32Val e) (high : i32Val e ≤ 6) :
    if ((e &&& 0x80000000) != 0) = true then (0 - e) ≤ 18 else e ≤ 6 := by
  have small := e.toNat_lt
  rcases expo_sign e with ⟨sign, big⟩ | ⟨sign, less⟩
  · rw [ite_eq_left sign, UInt32.le_iff_toNat_le, UInt32.toNat_sub]
    have value : i32Val e = (e.toNat : Int) - 2 ^ 32 := by
      unfold i32Val
      rw [ite_eq_right (by omega)]
    change (2 ^ 32 - e.toNat + 0) % 2 ^ 32 ≤ 18
    omega
  · rw [ite_eq_right (by rw [sign]; decide), UInt32.le_iff_toNat_le]
    have value : i32Val e = (e.toNat : Int) := by
      unfold i32Val
      rw [ite_eq_left (by omega)]
    change e.toNat ≤ 6
    omega

theorem pyth_read {n : Nat} {i : Fin n} {pin : Bool} {fid : Query.Key (Fin n)}
    {now : Percolator.Oracle.Now} {maxAge : UInt64} {x : Query.Inputs (Fin n)} {s : Percolator.Oracle.Seen}
    {q : Percolator.EwmaOracle.Quote}
    (h : (Percolator.Oracle.seePyth (l := 2) i now pin fid).eval x = .ok s) (quoted : Quoted true s now maxAge q) :
    PythRead (x.acct i).data pin (fid.get x) now.slot now.time maxAge q := by
  have long : PythOff.minSize ≤ UInt64.ofNat (x.acct i).data.size := by
    have h := h
    unfold Percolator.Oracle.seePyth at h
    obtain ⟨_, size, h⟩ := eval_ok_bind.mp h
    cases size
    obtain ⟨_, long, _⟩ := eval_ok_bind.mp h
    exact of_decide_eq_true (eval_ok_check.mp long)
  have page := Percolator.Oracles.Proofs.AdapterRead.pyth n 2 i now pin fid x long
  dsimp only at page
  obtain ⟨s', same, says⟩ := page
  rw [h] at same
  cases Except.ok.inj same
  obtain ⟨formed, fresh, range, priceIs, confIs⟩ := quoted
  have wf := says.formed.mp formed
  obtain ⟨disc, ver, pinned, positive, sign, low, high⟩ := wf
  have dated := says.dated (says.formed.mp formed)
  have time := (says.id (says.formed.mp formed)).2
  have exact : q.fresh = true →
      q.price.toNat = scaleE6SpecNat (byteArrayReadU64 (x.acct i).data 73).toNat
        (byteArrayReadU32 (x.acct i).data 89) false ∧
      (scaleE6SpecNat (byteArrayReadU64 (x.acct i).data 81).toNat (byteArrayReadU32 (x.acct i).data 89) true ≤
          q.price.toNat →
        q.conf.toNat = scaleE6SpecNat (byteArrayReadU64 (x.acct i).data 81).toNat
          (byteArrayReadU32 (x.acct i).data 89) true) ∧
      (q.price.toNat < scaleE6SpecNat (byteArrayReadU64 (x.acct i).data 81).toNat
          (byteArrayReadU32 (x.acct i).data 89) true → q.price.toNat < q.conf.toNat) := by
    intro is
    have used : Percolator.Oracles.Audit.AdapterRead.Priced s.price.toNat := by
      have r := range is
      rw [priceIs] at r
      refine ⟨by simpa [UInt64.lt_iff_toNat_lt] using r.1, ?_⟩
      have top := UInt64.le_iff_toNat_le.mp r.2
      exact top
    have spec := (says.priced (says.formed.mp formed)).mp used
    obtain ⟨p, c1, c2⟩ := says.values (says.formed.mp formed) spec
    rw [priceIs, confIs]
    refine ⟨p, fun h => ?_, fun h => ?_⟩
    · exact c1 (p ▸ h)
    · rw [p] at h ⊢
      exact c2 h
  have expoOk := expo_range _ low high
  refine ⟨size_le long, disc, ver, fun yes => pinned yes, ⟨?_, top_bit _ sign⟩, fresh.trans ?_, expoOk,
    fun is narrow => ?_, fun is below => ?_⟩
  · exact UInt64.lt_iff_toNat_lt.mpr positive
  · rw [dated, time]
    unfold pythFreshOk Percolator.Oracle.freshAt
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    have late : (byteArrayReadU64 (x.acct i).data 93 > now.time) ↔
        now.time.toNat < (byteArrayReadU64 (x.acct i).data 93).toNat := UInt64.lt_iff_toNat_lt
    constructor
    · rintro ⟨⟨t, ts, ahead, posted⟩, -, age⟩
      refine ⟨top_bit _ t, top_bit _ ts, ?_, posted⟩
      by_cases future : byteArrayReadU64 (x.acct i).data 93 > now.time
      · refine .inr ⟨future, ?_⟩
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt future)]
        change _ ≤ 30
        have := late.mp future
        omega
      · rw [ite_eq_right future] at age
        exact .inl ⟨UInt64.not_lt.mp future, age⟩
    · rintro ⟨t, ts, either, posted⟩
      rcases either with ⟨past, age⟩ | ⟨future, near⟩
      · have no : ¬ byteArrayReadU64 (x.acct i).data 93 > now.time := UInt64.not_lt.mpr past
        refine ⟨⟨top_bit_lt _ t, top_bit_lt _ ts, ?_, posted⟩, ?_, ?_⟩
        · have := UInt64.le_iff_toNat_le.mp past
          omega
        · rw [ite_eq_right no]
          exact UInt64.le_iff_toNat_le.mpr (by change 0 ≤ 30; omega)
        · rw [ite_eq_right no]
          exact age
      · have yes : byteArrayReadU64 (x.acct i).data 93 > now.time := future
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt future)] at near
        change _ ≤ 30 at near
        have := late.mp yes
        refine ⟨⟨top_bit_lt _ t, top_bit_lt _ ts, by omega, posted⟩, ?_, ?_⟩
        · rw [ite_eq_left yes, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt future)]
          change _ ≤ 30
          exact near
        · rw [ite_eq_left yes]
          exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
  · obtain ⟨p, c1, _⟩ := exact is
    have c := c1 (p ▸ narrow)
    refine (scale_iff _ _ _ _ _ expoOk).mpr ⟨p, c, (range is).1, (range is).2⟩
  · obtain ⟨p, _, c2⟩ := exact is
    change scaleE6SpecNat (byteArrayReadU64 (x.acct i).data 81).toNat (byteArrayReadU32 (x.acct i).data 89) true ≤
      scaleE6SpecNat (byteArrayReadU64 (x.acct i).data 73).toNat (byteArrayReadU32 (x.acct i).data 89) false
    rw [← p]
    refine Nat.not_lt.mp fun wider => ?_
    exact Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp below) (c2 wider)

/-! ### The config after a write of its first word -/

theorem byte_of_patch (w : UInt64) (st : UInt8) (j : Nat) (small : j < 8) (ne : j ≠ 4) :
    (patchStateWord0 w st >>> UInt64.ofNat (8 * j)).toUInt8 = (w >>> UInt64.ofNat (8 * j)).toUInt8 := by
  have case_ : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bit : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases case_ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rcases bit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [patchStateWord0]

theorem byte_of_state (w : UInt64) (st : UInt8) : (patchStateWord0 w st >>> 32).toUInt8 = st := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bit : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases bit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [patchStateWord0]

theorem bits_of_bytes (a b c d : UInt8) (i : Nat) (hi : i < 32) :
    (a.toUInt32 ||| b.toUInt32 <<< 8 ||| c.toUInt32 <<< 16 ||| d.toUInt32 <<< 24).toBitVec.getLsbD i =
      if i < 8 then a.toBitVec.getLsbD i else if i < 16 then b.toBitVec.getLsbD (i - 8)
      else if i < 24 then c.toBitVec.getLsbD (i - 16) else d.toBitVec.getLsbD (i - 24) := by
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.getLsbD_or]
  simp only [BitVec.shiftLeft_eq', BitVec.toNat_umod, UInt32.toBitVec_ofNat, BitVec.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h1 : i < 8
  · simp [h1, hi, show i < 16 by omega, show i < 24 by omega]
  by_cases h2 : i < 16
  · simp [h1, h2, hi, show i - 8 < 32 by omega, show i < 24 by omega, BitVec.getLsbD_of_ge a.toBitVec i (by omega)]
  by_cases h3 : i < 24
  · simp [h1, h2, h3, hi, show i - 8 < 32 by omega, show i - 16 < 32 by omega,
      BitVec.getLsbD_of_ge a.toBitVec i (by omega), BitVec.getLsbD_of_ge b.toBitVec (i - 8) (by omega)]
  · simp [h1, h2, h3, hi, show i - 8 < 32 by omega, show i - 16 < 32 by omega, show i - 24 < 32 by omega,
      BitVec.getLsbD_of_ge a.toBitVec i (by omega), BitVec.getLsbD_of_ge b.toBitVec (i - 8) (by omega),
      BitVec.getLsbD_of_ge c.toBitVec (i - 16) (by omega)]

theorem byte_of_word (d : ByteArray) (j : Nat) (small : j < 8) :
    (byteArrayReadU64 d 0 >>> UInt64.ofNat (8 * j)).toUInt8 = byteArrayRead d j := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have low : (byteArrayReadU64 d 0 >>> UInt64.ofNat (8 * j)).toUInt8.toBitVec.getLsbD i =
      (byteArrayReadU64 d 0).toBitVec.getLsbD (8 * j + i) := by
    simp [hi, Nat.mod_eq_of_lt (show 8 * j < 64 by omega),
      Nat.mod_eq_of_lt (show 8 * j < 18446744073709551616 by omega)]
  rw [low]
  unfold byteArrayReadU64 byteArrayReadU32
  simp only [Nat.zero_add, Nat.reduceAdd, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    BitVec.getLsbD_or]
  simp only [BitVec.shiftLeft_eq', BitVec.toNat_umod, UInt64.toBitVec_ofNat, BitVec.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod, show BitVec.toNat (64 : BitVec 64) = 64 from rfl, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth]
  have wide : 8 * j + i < 64 := by omega
  by_cases half : j < 4
  · have under : 8 * j + i < 32 := by omega
    simp only [wide, decide_true, Bool.true_and]
    rw [bits_of_bytes _ _ _ _ _ under]
    have case_ : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases case_ with rfl | rfl | rfl | rfl
    all_goals
      simp (disch := omega) [ite_eq_left, ite_eq_right]
      try congr 1
      try omega
  · have over : ¬ 8 * j + i < 32 := by omega
    have under : 8 * j + i - 32 < 32 := by omega
    have under64 : 8 * j + i - 32 < 64 := by omega
    simp only [wide, over, under64, decide_true, decide_false, Bool.true_and, Bool.not_false,
      Bool.false_or,
      BitVec.getLsbD_of_ge _ (8 * j + i) (show 32 ≤ 8 * j + i by omega)]
    rw [bits_of_bytes _ _ _ _ _ under]
    have case_ : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases case_ with rfl | rfl | rfl | rfl
    all_goals
      simp (disch := omega) [ite_eq_left, ite_eq_right]
      try congr 1
      try omega

theorem scale_unique {raw rawConf : UInt64} {e : UInt32} {p c p' c' : UInt64}
    (one : pythScaleOk raw rawConf e p c) (two : pythScaleOk raw rawConf e p' c') : p = p' ∧ c = c' := by
  unfold pythScaleOk at one two
  split at one
  · rename_i sign
    rw [ite_eq_left sign] at two
    have one := one.2.1
    have two := two.2.1
    split at one
    · rename_i six
      rw [ite_eq_left six] at two
      exact ⟨one.1.trans two.1.symm, one.2.trans two.2.symm⟩
    · rename_i six
      rw [ite_eq_right six] at two
      split at one
      · rename_i above
        rw [ite_eq_left above] at two
        exact ⟨one.1.trans two.1.symm, one.2.trans two.2.symm⟩
      · rename_i above
        rw [ite_eq_right above] at two
        exact ⟨one.1.trans two.1.symm, one.2.2.1.trans two.2.2.1.symm⟩
  · rename_i sign
    rw [ite_eq_right sign] at two
    exact ⟨one.2.1.trans two.2.1.symm, one.2.2.1.trans two.2.2.1.symm⟩

/-- Every field from byte 8 on that no word of the list touches is as before; bytes 0 to 7 but the state too. -/
structure KeepsHead (a b : ByteArray) : Prop where
  bytes : ∀ j < 8, j ≠ 4 → byteArrayRead b j = byteArrayRead a j

theorem KeepsHead.magic {a b : ByteArray} (h : KeepsHead a b) : byteArrayReadU32 b 0 = byteArrayReadU32 a 0 := by
  unfold byteArrayReadU32
  rw [h.bytes 0 (by omega) (by omega), h.bytes (0 + 1) (by omega) (by omega),
    h.bytes (0 + 2) (by omega) (by omega), h.bytes (0 + 3) (by omega) (by omega)]

/-- The state word, written last. -/
theorem head_write (a X : ByteArray) (st : UInt8) (long : 8 ≤ X.size) :
    let b := store X 0 (patchStateWord0 (byteArrayReadU64 a 0) st)
    KeepsHead a b ∧ byteArrayRead b 4 = st := by
  have each : ∀ j < 8, byteArrayRead (store X 0 (patchStateWord0 (byteArrayReadU64 a 0) st)) j =
      (patchStateWord0 (byteArrayReadU64 a 0) st >>> UInt64.ofNat (8 * j)).toUInt8 := fun j small => by
    rw [read8_in X 0 j _ (by omega), Nat.sub_zero]
  refine ⟨⟨fun j small ne => ?_⟩, ?_⟩
  · rw [each j small, byte_of_patch _ _ _ small ne, byte_of_word _ _ small]
  · rw [each 4 (by omega)]
    exact byte_of_state _ _

/-! ### The crank -/

/-- The words of a crank. -/
def crankWords (cfg : ByteArray) (slot mark lastLive : UInt64) (st : UInt8) : Contract.Words :=
  (Writes.nil
    |>.put EwoOff.lastCrankSlot slot
    |>.put EwoOff.ewmaPrice mark
    |>.put EwoOff.lastLivePrice lastLive
    |>.put 0 (patchStateWord0 (byteArrayReadU64 cfg 0) st)).words

structure AfterCrank (a b : ByteArray) (slot mark lastLive : UInt64) (st : UInt8) : Prop where
  head    : KeepsHead a b
  state   : byteArrayRead b 4 = st
  rest    : ∀ j n, 8 ≤ j → j + n ≤ 336 ∨ (344 ≤ j ∧ j + n ≤ 352) ∨ (360 ≤ j ∧ j + n ≤ 368) →
    ∀ w ∈ crankWords a slot mark lastLive st, w.1.toNat + 8 ≤ j ∨ j + n ≤ w.1.toNat
  price   : byteArrayReadU64 b 336 = mark
  crank   : byteArrayReadU64 b 352 = slot
  live    : byteArrayReadU64 b 368 = lastLive

theorem afterCrank (a : ByteArray) (slot mark lastLive : UInt64) (st : UInt8) (long : a.size = 376) :
    AfterCrank a (DslLifecycle.applyWordsBytes a (crankWords a slot mark lastLive st)) slot mark lastLive st := by
  obtain ⟨X, hX⟩ : ∃ X, X = store a 0 (patchStateWord0 (byteArrayReadU64 a 0) st) := ⟨_, rfl⟩
  have shape : DslLifecycle.applyWordsBytes a (crankWords a slot mark lastLive st) =
      store (store (store X 368 lastLive) 336 mark) 352 slot := hX ▸ rfl
  have s0 : X.size = 376 := hX ▸ (store_size _ _ _).trans long
  have s1 : (store X 368 lastLive).size = 376 := (store_size _ _ _).trans s0
  have s2 : (store (store X 368 lastLive) 336 mark).size = 376 := (store_size _ _ _).trans s1
  have same : ∀ j < 8, byteArrayRead (store (store (store X 368 lastLive) 336 mark) 352 slot) j = byteArrayRead X j :=
    fun j small => by
      rw [read8_out _ _ _ _ (by omega), read8_out _ _ _ _ (by omega), read8_out _ _ _ _ (by omega)]
  have head := head_write a a st (by omega)
  dsimp only at head
  rw [← hX] at head
  refine ⟨shape ▸ ⟨fun j small ne => (same j small).trans (head.1.bytes j small ne)⟩,
    shape ▸ (same 4 (by omega)).trans head.2, fun j n low out w mem => ?_, ?_, ?_, ?_⟩
  · simp only [crankWords, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · change 0 + 8 ≤ j ∨ j + n ≤ 0
      omega
    · change 368 + 8 ≤ j ∨ j + n ≤ 368
      omega
    · change 336 + 8 ≤ j ∨ j + n ≤ 336
      omega
    · change 352 + 8 ≤ j ∨ j + n ≤ 352
      omega
  · rw [shape, read64_out _ _ _ _ (by omega), read64_in _ _ _ (by omega)]
  · rw [shape, read64_in _ _ _ (by omega)]
  · rw [shape, read64_out _ _ _ _ (by omega), read64_out _ _ _ _ (by omega), read64_in _ _ _ (by omega)]

/-! ### Promise 3: what an accepted crank did (`EwmaCrankGuardAndBounds`) -/

theorem toward_bounds (mark target a : Nat) :
    min mark target ≤ toward mark target a ∧ toward mark target a ≤ max mark target ∧
    (if mark ≤ toward mark target a then toward mark target a - mark ≤ a else mark - toward mark target a ≤ a) := by
  unfold toward
  split
  · refine ⟨by omega, by omega, ?_⟩
    split
    all_goals omega
  · refine ⟨by omega, by omega, ?_⟩
    split
    all_goals omega

theorem steps_bounds {i : CrankIn} {target next : UInt64} (step : Steps i target next) :
    (i.mkt.empty = true → next = target) ∧
    (i.mkt.empty = false → min i.mkt.mark.toNat target.toNat ≤ next.toNat ∧
      next.toNat ≤ max i.mkt.mark.toNat target.toNat ∧
      (if i.mkt.mark.toNat ≤ next.toNat then next.toNat - i.mkt.mark.toNat ≤ allowedNat i
       else i.mkt.mark.toNat - next.toNat ≤ allowedNat i)) := by
  unfold Steps at step
  refine ⟨fun is => UInt64.toNat_inj.mp ?_, fun is => ?_⟩
  · rwa [is, ite_eq_left rfl] at step
  · rw [is, ite_eq_right (by decide)] at step
    rw [step]
    exact toward_bounds _ _ _

/-- The market's words and the largest step of one crank, as the old text computed it. -/
def isEmpty (m : ByteArray) : Bool :=
  byteArrayReadU64 m MktOff.oiLong.toNat == 0 && byteArrayReadU64 m MktOff.oiShort.toNat == 0 &&
  byteArrayReadU64 m MktOff.rawBasisLong.toNat == 0 && byteArrayReadU64 m MktOff.rawBasisShort.toNat == 0

def maxAllowed (slot : UInt64) (m : ByteArray) : Nat :=
  let curMark := byteArrayReadU64 m MktOff.markPrice.toNat
  let lastSlot := byteArrayReadU64 m MktOff.lastOracleSlot.toNat
  let rawMaxMove := byteArrayReadU64 m MktOff.maxMoveBps.toNat
  let effMaxMove := if slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
  curMark.toNat * effMaxMove.toNat / BPS_DEN.toNat

theorem maxAllowed_eq (state : UInt8) (cfg : CrankCfg) (m : ByteArray) (slot : UInt64) (q : Percolator.EwmaOracle.Quote)
    (two : 2 ≤ byteArrayReadU64 m MktOff.maxMoveBps.toNat) :
    maxAllowed slot m = allowedNat ⟨state, cfg, mktOf m, slot, q⟩ := by
  have bps : BPS_DEN.toNat = 10000 := by decide
  have big : byteArrayReadU64 m MktOff.maxMoveBps.toNat > 1 := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]
    exact UInt64.le_iff_toNat_le.mp two
  unfold maxAllowed allowedNat mktOf
  dsimp only
  rw [bps]
  by_cases next : slot = byteArrayReadU64 m MktOff.lastOracleSlot.toNat + 1
  · rw [ite_eq_left next, ite_eq_left (by
      rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨next, big⟩),
      UInt64.toNat_shiftRight]
    congr 2
  · rw [ite_eq_right next, ite_eq_right (by
      rw [Bool.and_eq_true, beq_iff_eq]
      exact fun h => next h.1)]

/-- The quote that one crank decided on, and what the reader accepted. -/
structure Read (x : Query.Inputs (Fin 5)) (slot ts : UInt64) (state : UInt8) (q : Percolator.EwmaOracle.Quote) :
    Prop where
  live : state = STATE_LIVE → ∃ kind, kind.toNat ≤ 3 ∧ Pinned x kind ∧ (q.fresh = true → q.price ≤ MAX_PRICE) ∧
    (kind = FEED_CUSTOM → CustomRead (x.acct 2).data slot (byteArrayReadU64 (x.acct 0).data 272) q) ∧
    (kind = FEED_PYTH_V2 → PythRead (x.acct 2).data
      ((byteArrayRead (x.acct 0).data 8 &&& FLAG_PIN_LIVE_FID) != 0)
      (byteArrayReadPubkey (x.acct 0).data 144) slot ts (byteArrayReadU64 (x.acct 0).data 272) q)

theorem crank_run (G : CrankProgram) {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling Percolator.EwmaOracle.dispatch c ms sg ix pid c' calls) (op : byteArrayRead ix 0 = 1) :
    ∃ state, (state = STATE_LIVE ∨ state = STATE_SETTLING) ∧
      ∃ quoted, Cranked state quoted c c' ms sg ix pid calls ∧
        ∀ x now q, quoted x now (cfgOf (x.acct 0).data) q →
          (state = STATE_SETTLING → q = ⟨false, 0, 0⟩) ∧ Read x now.slot now.unixTime state q := by
  have no : STATE_LIVE ≠ STATE_SETTLING := by decide
  have other : STATE_SETTLING ≠ STATE_LIVE := by decide
  obtain ⟨-, kind⟩ := G.onlyKinds c c' ms sg ix pid calls bounds ran op
  rcases kind with k | k | k | k | k
  · refine ⟨_, .inl rfl, _, G.custom c c' ms sg ix pid calls bounds ran op k, fun x now q h => ?_⟩
    obtain ⟨_, seen, quoted⟩ := h.2
    have read := custom_read (l := 2) seen quoted
    exact ⟨fun s => absurd s no, ⟨fun _ => ⟨FEED_CUSTOM, by decide, h.1, fun is => (read.range is).2,
      fun _ => read, fun same => absurd same (by decide)⟩⟩⟩
  · refine ⟨_, .inl rfl, _, G.pyth c c' ms sg ix pid calls bounds ran op k, fun x now q h => ?_⟩
    obtain ⟨_, seen, quoted⟩ := h.2
    have read := pyth_read seen quoted
    exact ⟨fun s => absurd s no, ⟨fun _ => ⟨FEED_PYTH_V2, by decide, h.1, fun is => (quoted.2.2.1 is).2,
      fun same => absurd same (by decide), fun _ => read⟩⟩⟩
  · refine ⟨_, .inl rfl, _, G.chainlink c c' ms sg ix pid calls bounds ran op k, fun x now q h => ?_⟩
    obtain ⟨_, _, quoted⟩ := h.2
    exact ⟨fun s => absurd s no, ⟨fun _ => ⟨FEED_CHAINLINK, by decide, h.1, fun is => (quoted.2.2.1 is).2,
      fun same => absurd same (by decide), fun same => absurd same (by decide)⟩⟩⟩
  · refine ⟨_, .inl rfl, _, G.switchboard c c' ms sg ix pid calls bounds ran op k, fun x now q h => ?_⟩
    obtain ⟨_, _, quoted⟩ := h.2
    exact ⟨fun s => absurd s no, ⟨fun _ => ⟨FEED_SWITCHBOARD, by decide, h.1, fun is => (quoted.2.2.1 is).2,
      fun same => absurd same (by decide), fun same => absurd same (by decide)⟩⟩⟩
  · exact ⟨_, .inr rfl, _, G.settling c c' ms sg ix pid calls bounds ran op k, fun x now q h =>
      ⟨fun _ => h, ⟨fun s => absurd s other⟩⟩⟩

theorem size_of_bounds {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (bounds : AgaveTxBounds c ms sg ix) {m : TxAccMeta} (mem : m ∈ ms) {k : UInt64}
    (h : UInt64.ofNat (c.acctOrEmpty m.key).data.size = k) : (c.acctOrEmpty m.key).data.size = k.toNat := by
  have small := bounds.2.1 m mem
  rw [← h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- The first metas are the accounts that the program saw. -/
theorem five {x : Query.Inputs (Fin 5)} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (saw : Saw x c ms sg ix pid) :
    ∃ a b d e f rest, ms = a :: b :: d :: e :: f :: rest ∧ x.key 0 = a.key ∧ x.key 1 = b.key ∧ x.key 2 = d.key ∧
      x.key 3 = e.key ∧ x.key 4 = f.key := by
  have keys := saw.keys
  match ms, keys with
  | a :: b :: d :: e :: f :: rest, keys =>
    simp [List.ofFn_succ] at keys
    exact ⟨a, b, d, e, f, rest, rfl, keys.1.symm, keys.2.1.symm, keys.2.2.1.symm, keys.2.2.2.1.symm,
      keys.2.2.2.2.symm⟩
  | [], keys => simp [List.ofFn_succ] at keys
  | [_], keys => simp [List.ofFn_succ] at keys
  | [_, _], keys => simp [List.ofFn_succ] at keys
  | [_, _, _], keys => simp [List.ofFn_succ] at keys
  | [_, _, _, _], keys => simp [List.ofFn_succ] at keys

/-- What the old text said about the price of one crank, `P`. -/
def SettlingPrice (e0 : EwmaView) (m : ByteArray) (slot P : UInt64) : Prop :=
  let curMark := byteArrayReadU64 m MktOff.markPrice.toNat
  (isEmpty m = true → P = e0.settledPrice) ∧
  (isEmpty m = false →
    min curMark.toNat e0.settledPrice.toNat ≤ P.toNat ∧ P.toNat ≤ max curMark.toNat e0.settledPrice.toNat ∧
    (if curMark ≤ e0.settledPrice then P.toNat - curMark.toNat ≤ maxAllowed slot m
     else curMark.toNat - P.toNat ≤ maxAllowed slot m))

/-- The same with the feed: either a usable quote, or the premium moves the price inside the band. -/
def LivePrice (e0 : EwmaView) (m l : ByteArray) (slot ts P : UInt64) : Prop :=
  let curMark := byteArrayReadU64 m MktOff.markPrice.toNat
  let premium := byteArrayReadU64 m MktOff.premiumEwma.toNat
  let rawMaxMove := byteArrayReadU64 m MktOff.maxMoveBps.toNat
  let half := e0.lastLivePrice.toNat * e0.ahBandBps.toNat / 10000
  (e0.feedKind ≤ FEED_SWITCHBOARD ∧
    (isEmpty m = true → BPS_DEN ≤ P ∧ P ≤ MAX_PRICE) ∧
    (isEmpty m = false →
      (if curMark ≤ P then P.toNat - curMark.toNat ≤ maxAllowed slot m
       else curMark.toNat - P.toNat ≤ maxAllowed slot m)) ∧
    (e0.feedKind = FEED_CUSTOM →
      ∃ feedP feedC, customValidQuote l slot e0.maxFeedAge e0.maxConfBps feedP feedC ∧
        ewmaLiveStepBound curMark.toNat (maxAllowed slot m) feedP P (isEmpty m)) ∧
    (e0.feedKind = FEED_PYTH_V2 →
      ∃ feedP feedC, pythValidQuote l slot ts e0.maxFeedAge e0.maxConfBps feedP feedC ∧
        ewmaLiveStepBound curMark.toNat (maxAllowed slot m) feedP P (isEmpty m))) ∨
  ((e0.feedKind = FEED_CUSTOM →
      ¬ ∃ feedP feedC, customValidQuote l slot e0.maxFeedAge e0.maxConfBps feedP feedC) ∧
    (e0.feedKind = FEED_PYTH_V2 →
      ¬ ∃ feedP feedC, pythValidQuote l slot ts e0.maxFeedAge e0.maxConfBps feedP feedC) ∧
    isEmpty m = false ∧ P ≠ curMark ∧ premium ≠ 0 ∧ premium ≠ PREM_ZERO ∧
    (BPS_DEN ≤ curMark → curMark ≤ MAX_PRICE → rawMaxMove ≤ BPS_DEN →
      (if curMark ≤ P then P.toNat - curMark.toNat ≤ maxAllowed slot m
       else curMark.toNat - P.toNat ≤ maxAllowed slot m)) ∧
    (e0.ahBandBps ≠ 0 → e0.lastLivePrice ≠ 0 →
      (PREM_ZERO < premium → curMark.toNat < min (e0.lastLivePrice.toNat + half) MAX_PRICE.toNat ∧
        P.toNat ≤ min (e0.lastLivePrice.toNat + half) MAX_PRICE.toNat) ∧
      (premium < PREM_ZERO → max (e0.lastLivePrice.toNat - half) BPS_DEN.toNat < curMark.toNat ∧
        max (e0.lastLivePrice.toNat - half) BPS_DEN.toNat ≤ P.toNat)))

theorem settling_price (P : CrankPromises) (cfg m : ByteArray) (slot : UInt64) (q : Percolator.EwmaOracle.Quote)
    (o : CrankOut) (plan : (crankPlan ⟨STATE_SETTLING, cfgOf cfg, mktOf m, slot, q⟩).eval = .ok o) :
    SettlingPrice (readEwma cfg) m slot o.mark := by
  have rules := P.refusals _ _ plan
  have step := (P.settling _ _ rfl plan).1
  have two := rules.2.2.1
  have bound := steps_bounds step
  have same := maxAllowed_eq STATE_SETTLING (cfgOf cfg) m slot q two
  refine ⟨fun empty => bound.1 empty, fun used => ?_⟩
  have three := bound.2 used
  rw [same]
  unfold allowedNat at three ⊢
  dsimp only [mktOf, cfgOf] at three ⊢
  dsimp only [readEwma]
  simp only [show EwoOff.settledPrice.toNat = 344 from rfl] at three
  obtain ⟨between, under, dir⟩ := three
  refine ⟨between, under, ?_⟩
  simp only [UInt64.le_iff_toNat_le]
  by_cases target : (byteArrayReadU64 m MktOff.markPrice.toNat).toNat ≤
      (byteArrayReadU64 cfg 344).toNat
  all_goals
    by_cases went : (byteArrayReadU64 m MktOff.markPrice.toNat).toNat ≤ o.mark.toNat
    all_goals
      first | rw [ite_eq_left target] | rw [ite_eq_right target]
      simp only [went, ↓reduceIte] at dir
      omega

theorem live_price (P : CrankPromises) (cfg m l : ByteArray) (slot ts : UInt64) (q : Percolator.EwmaOracle.Quote)
    (o : CrankOut) (plan : (crankPlan ⟨STATE_LIVE, cfgOf cfg, mktOf m, slot, q⟩).eval = .ok o) (kind : UInt8)
    (small : kind.toNat ≤ 3) (kindIs : byteArrayRead cfg 6 = kind) (range : q.fresh = true → q.price ≤ MAX_PRICE)
    (custom : kind = FEED_CUSTOM → CustomRead l slot (byteArrayReadU64 cfg 272) q)
    (pyth : kind = FEED_PYTH_V2 → PythRead l ((byteArrayRead cfg 8 &&& FLAG_PIN_LIVE_FID) != 0)
      (byteArrayReadPubkey cfg 144) slot ts (byteArrayReadU64 cfg 272) q)
    (cap : kind = FEED_PYTH_V2 → byteArrayReadU64 cfg 280 ≤ BPS_DEN) :
    LivePrice (readEwma cfg) m l slot ts o.mark := by
  have rules := P.refusals _ _ plan
  have two := rules.2.2.1
  have same := maxAllowed_eq STATE_LIVE (cfgOf cfg) m slot q two
  have bps : BPS_DEN.toNat = 10000 := by decide
  by_cases usable : Usable ⟨STATE_LIVE, cfgOf cfg, mktOf m,
      slot, q⟩
  · have steps := P.usable _ _ rfl usable plan
    obtain ⟨last, -, -, step⟩ := steps
    have bound := steps_bounds step
    have fresh : q.fresh = true := usable.1
    have positive : 0 < q.price := usable.2.1
    have conf : q.conf.toNat ≤ q.price.toNat * (byteArrayReadU64 cfg 280).toNat /
        BPS_DEN.toNat := by
      rw [bps]
      exact usable.2.2
    have top := range fresh
    have floored : (if q.price < BPS_DEN then BPS_DEN else q.price) = o.lastLive := by
      rw [last]
      change _ = max q.price BPS_DEN
      apply UInt64.toNat_inj.mp
      change _ = (if q.price ≤ BPS_DEN then BPS_DEN else q.price).toNat
      split
      all_goals
        split
        all_goals
          simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at *
          try omega
    have stepBound : ewmaLiveStepBound (byteArrayReadU64 m MktOff.markPrice.toNat).toNat
        (maxAllowed slot m) q.price o.mark (isEmpty m) := by
      unfold ewmaLiveStepBound
      rw [floored, same]
      exact bound
    refine .inl ⟨?_, fun empty => ?_, fun used => ?_, fun isCustom => ?_, fun isPyth => ?_⟩
    · change byteArrayRead cfg 6 ≤ FEED_SWITCHBOARD
      rw [kindIs, UInt8.le_iff_toNat_le]
      exact small
    · rw [bound.1 empty, ← floored]
      have floor : BPS_DEN ≤ MAX_PRICE := by decide
      split
      · exact ⟨UInt64.le_refl _, floor⟩
      · next low => exact ⟨UInt64.not_lt.mp low, top⟩
    · have three := (bound.2 used).2.2
      rw [← same] at three
      simp only [UInt64.le_iff_toNat_le]
      exact three
    · have facts := custom (kindIs.symm.trans isCustom)
      have age := facts.fresh.mp fresh
      refine ⟨q.price, q.conf, ⟨facts.size, facts.magic, age.1, age.2, ?_, ?_, ?_, facts.price, facts.conf⟩,
        stepBound⟩
      · rw [← facts.price]
        exact positive
      · rw [← facts.price]
        exact top
      · rw [← facts.price, ← facts.conf]
        exact conf
    · have facts := pyth (kindIs.symm.trans isPyth)
      have under := Percolator.Oracles.Proofs.AdapterRead.narrow_le
        (UInt64.le_iff_toNat_le.mp (cap (kindIs.symm.trans isPyth))) (bps ▸ conf)
      exact ⟨q.price, q.conf, ⟨facts.size, facts.disc, facts.ver, facts.price.1, facts.price.2,
        facts.fresh.mp fresh, facts.scaled fresh (facts.narrow fresh (UInt64.le_iff_toNat_le.mpr under)), conf⟩,
        stepBound⟩
  · have down : FeedDown ⟨STATE_LIVE, cfgOf cfg, mktOf m,
        slot, q⟩ := ⟨rfl, usable⟩
    obtain ⟨used, -, moved, -, -, -⟩ := P.noRepeat _ _ down plan
    obtain ⟨nonzero, nonmid, up, lower⟩ := P.drift _ _ down plan
    have nudged : nudge ⟨STATE_LIVE, cfgOf cfg, mktOf m,
        slot, q⟩ ≤ maxAllowed slot m := by
      rw [same]
      exact Nat.min_le_left _ _
    refine .inr ⟨fun isCustom ⟨feedP, feedC, valid⟩ => usable ?_, fun isPyth ⟨feedP, feedC, valid⟩ => usable ?_,
      used, fun same_ => moved (same_ ▸ rfl), nonzero, nonmid, fun _ _ _ => ?_, fun _ _ => ⟨fun above => ?_,
        fun below => ?_⟩⟩
    · have facts := custom (kindIs.symm.trans isCustom)
      obtain ⟨-, -, early, young, positive, -, conf, -, -⟩ := valid
      refine ⟨facts.fresh.mpr ⟨early, young⟩, ?_, ?_⟩
      · change 0 < q.price
        rw [facts.price]
        exact positive
      · change q.conf.toNat ≤ q.price.toNat * (byteArrayReadU64 cfg 280).toNat / 10000
        rw [facts.price, facts.conf, ← bps]
        exact conf
    · have facts := pyth (kindIs.symm.trans isPyth)
      obtain ⟨-, -, -, -, -, young, scaled, conf⟩ := valid
      have fresh := facts.fresh.mpr young
      have exact_ := (scale_iff _ _ _ _ _ facts.expo).mp scaled
      have under := Percolator.Oracles.Proofs.AdapterRead.narrow_le
        (UInt64.le_iff_toNat_le.mp (cap (kindIs.symm.trans isPyth))) (bps ▸ conf)
      rw [exact_.1, exact_.2.1] at under
      obtain ⟨rfl, rfl⟩ := scale_unique scaled (facts.scaled fresh under)
      refine ⟨fresh, ?_, ?_⟩
      · unfold pythScaleOk at scaled
        split at scaled
        · exact scaled.2.2.1
        · exact scaled.2.2.2.2.1
      · change q.conf.toNat ≤ q.price.toNat * (byteArrayReadU64 cfg 280).toNat / 10000
        rw [← bps]
        exact conf
    · have side : PREM_ZERO < byteArrayReadU64 m MktOff.premiumEwma.toNat ∨
          byteArrayReadU64 m MktOff.premiumEwma.toNat < PREM_ZERO := by
        have differ : (byteArrayReadU64 m MktOff.premiumEwma.toNat).toNat ≠
            PREM_ZERO.toNat := fun h => nonmid (UInt64.toNat_inj.mp h)
        simp only [UInt64.lt_iff_toNat_lt]
        omega
      simp only [UInt64.le_iff_toNat_le]
      rcases side with above | below
      · have h := up above
        change o.mark.toNat = max (byteArrayReadU64 m MktOff.markPrice.toNat).toNat
          (min ((byteArrayReadU64 m MktOff.markPrice.toNat).toNat + _) _) at h
        split
        all_goals omega
      · have h := lower below
        change o.mark.toNat = min (byteArrayReadU64 m MktOff.markPrice.toNat).toNat
          (max ((byteArrayReadU64 m MktOff.markPrice.toNat).toNat - _) _) at h
        split
        all_goals omega
    · have h := up above
      have moved' : o.mark.toNat ≠ (byteArrayReadU64 m MktOff.markPrice.toNat).toNat :=
        fun e => moved (UInt64.toNat_inj.mp e)
      change o.mark.toNat = max (byteArrayReadU64 m MktOff.markPrice.toNat).toNat
        (min ((byteArrayReadU64 m MktOff.markPrice.toNat).toNat + _)
          (min ((byteArrayReadU64 cfg 368).toNat +
            (byteArrayReadU64 cfg 368).toNat *
              (byteArrayReadU16 cfg 10).toNat / 10000) MAX_PRICE.toNat)) at h
      change (byteArrayReadU64 m MktOff.markPrice.toNat).toNat <
        min ((byteArrayReadU64 cfg 368).toNat +
            (byteArrayReadU64 cfg 368).toNat *
              (byteArrayReadU16 cfg 10).toNat / 10000) MAX_PRICE.toNat ∧
        o.mark.toNat ≤ min ((byteArrayReadU64 cfg 368).toNat +
            (byteArrayReadU64 cfg 368).toNat *
              (byteArrayReadU16 cfg 10).toNat / 10000) MAX_PRICE.toNat
      omega
    · have h := lower below
      have moved' : o.mark.toNat ≠ (byteArrayReadU64 m MktOff.markPrice.toNat).toNat :=
        fun e => moved (UInt64.toNat_inj.mp e)
      change o.mark.toNat = min (byteArrayReadU64 m MktOff.markPrice.toNat).toNat
        (max ((byteArrayReadU64 m MktOff.markPrice.toNat).toNat - _)
          (max ((byteArrayReadU64 cfg 368).toNat -
            (byteArrayReadU64 cfg 368).toNat *
              (byteArrayReadU16 cfg 10).toNat / 10000) BPS_DEN.toNat)) at h
      change max ((byteArrayReadU64 cfg 368).toNat -
            (byteArrayReadU64 cfg 368).toNat *
              (byteArrayReadU16 cfg 10).toNat / 10000) BPS_DEN.toNat <
          (byteArrayReadU64 m MktOff.markPrice.toNat).toNat ∧
        max ((byteArrayReadU64 cfg 368).toNat -
            (byteArrayReadU64 cfg 368).toNat *
              (byteArrayReadU16 cfg 10).toNat / 10000) BPS_DEN.toNat ≤ o.mark.toNat
      omega

/-- The config after a crank. -/
theorem after_crank (P : CrankPromises) (cfg m : ByteArray) (slot : UInt64) (q : Quote) (o : CrankOut)
    (state : UInt8) (plan : (crankPlan ⟨state, cfgOf cfg, mktOf m, slot, q⟩).eval = .ok o) (long : cfg.size = 376) :
    let e0 := readEwma cfg
    let e1 := readEwma (DslLifecycle.applyWordsBytes cfg
      (crankWords cfg slot o.mark o.lastLive (if o.done then STATE_TERMINATED else state)))
    EwmaImmutableEq e1 e0 ∧ e1.ewmaPrice = o.mark ∧ e1.lastCrankSlot = slot ∧
    (state = STATE_SETTLING → e1.settledPrice = e0.settledPrice ∧ e1.lastLivePrice = e0.lastLivePrice ∧
      e1.state = (if o.mark == e0.settledPrice then STATE_TERMINATED else STATE_SETTLING)) ∧
    (state = STATE_LIVE → e1.state = STATE_LIVE ∧ e1.settledPrice = e0.settledPrice) := by
  intro e0 e1
  have w := afterCrank cfg slot o.mark o.lastLive
    (if o.done then STATE_TERMINATED else state) long
  have r8 : ∀ j, 8 ≤ j → j + 1 ≤ 336 → _ := fun j lo hi =>
    read8_miss cfg _ j (w.rest j 1 lo (.inl hi))
  have r64 : ∀ j, 8 ≤ j → (j + 8 ≤ 336 ∨ (344 ≤ j ∧ j + 8 ≤ 352) ∨ (360 ≤ j ∧ j + 8 ≤ 368)) → _ :=
    fun j lo hi => read64_miss cfg _ j (w.rest j 8 lo hi)
  have rk : ∀ j, 8 ≤ j → j + 32 ≤ 336 → _ := fun j lo hi =>
    readPubkey_miss cfg _ j (w.rest j 32 lo (.inl hi))
  have r16 := read16_miss cfg _ 10 (w.rest 10 2 (by omega) (.inl (by omega)))
  refine ⟨⟨w.head.magic, w.head.bytes 5 (by omega) (by omega), w.head.bytes 6 (by omega) (by omega),
    w.head.bytes 7 (by omega) (by omega), r8 8 (by omega) (by omega), r8 9 (by omega) (by omega), r16,
    rk 16 (by omega) (by omega), rk 48 (by omega) (by omega), rk 80 (by omega) (by omega),
    rk 112 (by omega) (by omega), rk 144 (by omega) (by omega), rk 176 (by omega) (by omega),
    rk 208 (by omega) (by omega), rk 240 (by omega) (by omega), r64 272 (by omega) (.inl (by omega)),
    r64 280 (by omega) (.inl (by omega)), r64 288 (by omega) (.inl (by omega)),
    r64 296 (by omega) (.inl (by omega)), r64 304 (by omega) (.inl (by omega)),
    r64 312 (by omega) (.inl (by omega)), r64 320 (by omega) (.inl (by omega)),
    r64 328 (by omega) (.inl (by omega)), r64 360 (by omega) (.inr (.inr (by omega)))⟩, w.price, w.crank,
    fun settling => ?_, fun live => ?_⟩
  · subst settling
    have steps := P.settling _ _ rfl plan
    refine ⟨r64 344 (by omega) (.inr (.inl (by omega))), w.live.trans steps.2.2.2, w.state.trans ?_⟩
    have done : o.done = (o.mark == byteArrayReadU64 cfg 344) :=
      Bool.eq_iff_iff.mpr (steps.2.1.trans beq_iff_eq.symm)
    change (if o.done = true then STATE_TERMINATED else STATE_SETTLING) =
      if (o.mark == byteArrayReadU64 cfg 344) = true then _ else _
    rw [done]
  · subst live
    have done : o.done = false := by
      by_cases usable : Usable ⟨STATE_LIVE, cfgOf cfg, mktOf m,
          slot, q⟩
      · exact (P.usable _ _ rfl usable plan).2.2.1
      · exact (P.noRepeat _ _ ⟨rfl, usable⟩ plan).2.2.2.2.2
    refine ⟨w.state.trans ?_, r64 344 (by omega) (.inr (.inl (by omega)))⟩
    rw [done]
    rfl

theorem crank_accepted (P : CrankPromises) (G : CrankProgram) {c c' : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling Percolator.EwmaOracle.dispatch c ms sg ix pid c' calls) (op : byteArrayRead ix 0 = 1) :
    ∃ cfg mkt liveFeed ewoPda percProg rest, ms = cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest ∧
      metaIsWritable ms cfg.key = true ∧ (c.acctOrEmpty cfg.key).owner = pid ∧
      (c.acctOrEmpty cfg.key).data.size = EwoOff.size.toNat ∧
      let e0 := readEwma (c.acctOrEmpty cfg.key).data
      let mData := (c.acctOrEmpty mkt.key).data
      e0.magic = MAGIC_EWMA_ORACLE ∧ (e0.state = STATE_LIVE ∨ e0.state = STATE_SETTLING) ∧
      percProg.key = e0.percProg ∧ mkt.key = e0.market ∧ (c.acctOrEmpty mkt.key).owner = percProg.key ∧
      mData.size = MktOff.size.toNat ∧ byteArrayReadU32 mData MktOff.magic.toNat = MAGIC_MARKET ∧
      ∃ (cpiNewP : UInt64) (made : CpiCall), calls = [made] ∧
        made.Is percProg.key [(mkt.key, true, false), (ewoPda.key, false, true)]
          (IxBytes.u8 IxOp.updateOracle
            (IxBytes.u64 cpiNewP (IxBytes.u8 0 (IxBytes.u64 0 IxBytes.nil)))).toBytes ∧
        (e0.state = STATE_SETTLING → SettlingPrice e0 mData c.slot cpiNewP) ∧
        (e0.state = STATE_LIVE →
          liveFeed.key = e0.liveFeed ∧ (c.acctOrEmpty liveFeed.key).owner = e0.liveFeedOwner ∧
          (e0.feedKind = FEED_PYTH_V2 → (e0.flags &&& FLAG_PIN_LIVE_FID) ≠ 0 →
            byteArrayReadPubkey (c.acctOrEmpty liveFeed.key).data PythOff.feedId.toNat = e0.liveFeedId) ∧
          ((e0.feedKind = FEED_PYTH_V2 → e0.maxConfBps ≤ BPS_DEN) →
            LivePrice e0 mData (c.acctOrEmpty liveFeed.key).data c.slot c.unixTimestamp cpiNewP)) ∧
        ∃ a', c'.accts cfg.key = some a' ∧
          let e1 := readEwma a'.data
          EwmaImmutableEq e1 e0 ∧ e1.ewmaPrice = cpiNewP ∧ e1.lastCrankSlot = c.slot ∧
          (e0.state = STATE_SETTLING →
            e1.settledPrice = e0.settledPrice ∧ e1.lastLivePrice = e0.lastLivePrice ∧
            e1.state = (if cpiNewP == e0.settledPrice then STATE_TERMINATED else STATE_SETTLING)) ∧
          (e0.state = STATE_LIVE → e1.state = STATE_LIVE ∧ e1.settledPrice = e0.settledPrice) ∧
          (∀ k, k ≠ cfg.key → k ≠ mkt.key → c'.acctOrEmpty k = c.acctOrEmpty k) := by
  obtain ⟨state, which, quoted, cranked, reads⟩ := crank_run G bounds ran op
  obtain ⟨x, saw, owner, writable, size, magic, stateIs, program, market, mktOwner, mktSize, mktMagic, q, o, made,
    quote, plan, called, call, wrote⟩ := cranked
  obtain ⟨a, b, d, e, f, rest, rfl, k0, k1, k2, k3, k4⟩ := five saw
  have acct : ∀ i, x.acct i = c.acctOrEmpty (x.key i) := saw.acct
  have cfgIs : x.acct 0 = c.acctOrEmpty a.key := by rw [acct, k0]
  have mktIs : x.acct 1 = c.acctOrEmpty b.key := by rw [acct, k1]
  have feedIs : x.acct 2 = c.acctOrEmpty d.key := by rw [acct, k2]
  have read := reads x ⟨c.slot, c.unixTimestamp⟩ q quote
  have progKey : f.key = byteArrayReadPubkey (c.acctOrEmpty a.key).data 16 := by
    rw [← k4, program]
    change byteArrayReadPubkey (x.acct 0).data 16 = _
    rw [cfgIs]
  have mktKey : b.key = byteArrayReadPubkey (c.acctOrEmpty a.key).data 48 := by
    rw [← k1, market]
    change byteArrayReadPubkey (x.acct 0).data 48 = _
    rw [cfgIs]
  have write : metaIsWritable (a :: b :: d :: e :: f :: rest) a.key = true := by
    rw [← k0, ← saw.writable]
    exact writable
  rw [cfgIs] at owner size magic stateIs
  rw [mktIs] at mktOwner mktSize mktMagic
  rw [cfgIs, mktIs] at plan
  have long : (c.acctOrEmpty a.key).data.size = 376 := size_of_bounds bounds (List.mem_cons_self ..) size
  have mktLong : (c.acctOrEmpty b.key).data.size = MktOff.size.toNat :=
    size_of_bounds bounds (List.mem_cons_of_mem _ (List.mem_cons_self ..)) mktSize
  refine ⟨a, b, d, e, f, rest, rfl, write, owner, long, magic,
    by rcases which with h | h
       · exact .inl (stateIs.trans h)
       · exact .inr (stateIs.trans h),
    progKey, mktKey, mktOwner.trans k4, mktLong, mktMagic, o.mark, made, called,
    by rw [← k4, ← k1, ← k3]
       exact call, ?_, ?_, ?_⟩
  · intro settling
    have is : state = STATE_SETTLING := stateIs.symm.trans settling
    subst is
    exact settling_price P _ _ _ q o plan
  · intro live
    have is : state = STATE_LIVE := stateIs.symm.trans live
    subst is
    obtain ⟨kind, small, pinned, range, custom, pyth⟩ := read.2.live rfl
    have feedKey : d.key = byteArrayReadPubkey (c.acctOrEmpty a.key).data 80 := by
      rw [← k2, pinned.2.1]
      change byteArrayReadPubkey (x.acct 0).data 80 = _
      rw [cfgIs]
    have feedOwner : (c.acctOrEmpty d.key).owner = byteArrayReadPubkey (c.acctOrEmpty a.key).data 112 := by
      rw [← feedIs, pinned.2.2]
      change byteArrayReadPubkey (x.acct 0).data 112 = _
      rw [cfgIs]
    have kindIs : byteArrayRead (c.acctOrEmpty a.key).data 6 = kind := by
      rw [← cfgIs]
      exact pinned.1
    rw [cfgIs, feedIs] at custom pyth
    refine ⟨feedKey, feedOwner, fun isPyth flag => ?_, ?_⟩
    · have facts := pyth (kindIs.symm.trans isPyth)
      exact facts.id (bne_iff_ne.mpr flag)
    intro cap
    exact live_price P _ _ _ _ _ q o plan kind small kindIs range custom pyth
      (fun is => cap (kindIs.trans is))
  · obtain ⟨old, found⟩ : ∃ old, c.accts a.key = some old := by
      cases h : c.accts a.key with
      | none =>
        have empty : c.acctOrEmpty a.key = emptyChainAcct a.key := by
          simp only [Chain.acctOrEmpty, h]
          rfl
        rw [empty] at long
        exact absurd (show (0 : Nat) = 376 from long) (by decide)
      | some old => exact ⟨old, rfl⟩
    have oldIs : c.acctOrEmpty a.key = old := by simp only [Chain.acctOrEmpty, found]
    have apart : a.key ≠ b.key := fun h => by
      rw [← h, long] at mktLong
      exact absurd mktLong (by decide)
    have after := wrote.written _ (List.mem_singleton.mpr rfl) (by
      rw [List.mem_singleton, k0, k1]
      exact apart) old (by
          rw [k0]
          exact found)
    rw [k0, cfgIs, afterWrites_eq, ← oldIs] at after
    refine ⟨_, after, ?_⟩
    obtain ⟨frozen, price, crank, settling, live⟩ :=
      after_crank P _ _ c.slot q o state plan long
    refine ⟨frozen, price, crank, fun is => settling (stateIs.symm.trans is), fun is => live (stateIs.symm.trans is),
      fun k na nb => ?_⟩
    exact wrote.others k (by
      rw [written, List.map_cons, List.map_nil, List.mem_singleton, k0]
      exact na) (by
      rw [List.mem_singleton, k1]
      exact nb)


/-! ### Promise 4: what a crank is refused for (`EwmaCrankRejectsTerminatedOrSpoofed`) -/

/-- What made a Custom feed unusable in the old text. -/
def BadCustom (e0 : EwmaView) (l : ByteArray) (slot : UInt64) : Prop :=
  let price := byteArrayReadU64 l FeedOff.price.toNat
  let conf := byteArrayReadU64 l FeedOff.conf.toNat
  let published := byteArrayReadU64 l FeedOff.publishSlot.toNat
  l.size < FeedOff.size.toNat ∨ byteArrayReadU32 l FeedOff.magic.toNat ≠ MAGIC_FEED ∨ slot < published ∨
  e0.maxFeedAge < slot - published ∨ price = 0 ∨ MAX_PRICE < price ∨
  price.toNat * e0.maxConfBps.toNat / BPS_DEN.toNat < conf.toNat

/-- The same for a Pyth feed. -/
def BadPyth (e0 : EwmaView) (l : ByteArray) (slot ts : UInt64) : Prop :=
  let price := byteArrayReadU64 l PythOff.price.toNat
  l.size < PythOff.minSize.toNat ∨ byteArrayReadU64 l 0 ≠ DISC_PYTH_V2 ∨
  byteArrayRead l PythOff.verLevel.toNat ≠ 1 ∨
  ((e0.flags &&& FLAG_PIN_LIVE_FID) ≠ 0 ∧ byteArrayReadPubkey l PythOff.feedId.toNat ≠ e0.liveFeedId) ∨
  price = 0 ∨ (price >>> 63) ≠ 0 ∨ ¬ pythFreshOk l slot ts e0.maxFeedAge ∨
  ∃ pE6 cE6, pythScaleOk price (byteArrayReadU64 l PythOff.conf.toNat) (byteArrayReadU32 l PythOff.expo.toNat) pE6 cE6 ∧
    pE6.toNat * e0.maxConfBps.toNat / BPS_DEN.toNat < cE6.toNat

theorem not_custom {e0 : EwmaView} {l : ByteArray} {slot p c : UInt64} (bad : BadCustom e0 l slot)
    (good : customValidQuote l slot e0.maxFeedAge e0.maxConfBps p c) : False := by
  obtain ⟨size, magic, early, young, positive, cap, conf, -, -⟩ := good
  rcases bad with h | h | h | h | h | h | h
  · omega
  · exact h magic
  · exact absurd (UInt64.lt_of_lt_of_le h early) (UInt64.lt_irrefl _)
  · exact absurd (UInt64.lt_of_lt_of_le h young) (UInt64.lt_irrefl _)
  · rw [h] at positive
    exact absurd positive (UInt64.lt_irrefl _)
  · exact absurd (UInt64.lt_of_lt_of_le h cap) (UInt64.lt_irrefl _)
  · omega

theorem not_pyth {e0 : EwmaView} {l : ByteArray} {slot ts p c : UInt64} (bad : BadPyth e0 l slot ts)
    (pin : (e0.flags &&& FLAG_PIN_LIVE_FID) ≠ 0 → byteArrayReadPubkey l PythOff.feedId.toNat = e0.liveFeedId)
    (good : pythValidQuote l slot ts e0.maxFeedAge e0.maxConfBps p c) : False := by
  obtain ⟨size, disc, ver, positive, sign, young, scaled, conf⟩ := good
  rcases bad with h | h | h | h | h | h | h | ⟨p', c', other, wide⟩
  · omega
  · exact h disc
  · exact h ver
  · exact h.2 (pin h.1)
  · rw [h] at positive
    exact absurd positive (UInt64.lt_irrefl _)
  · exact h sign
  · exact h young
  · obtain ⟨rfl, rfl⟩ := scale_unique other scaled
    omega

theorem crank_rejects (P : CrankPromises) (G : CrankProgram) (c : Chain) (pid : Pubkey)
    (cfg mkt liveFeed ewoPda percProg : TxAccMeta) (rest : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (bounds : AgaveTxBounds c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix)
    (op : byteArrayRead ix 0 = 1)
    (bad : let e0 := readEwma (c.acctOrEmpty cfg.key).data
      let m := (c.acctOrEmpty mkt.key).data
      let l := (c.acctOrEmpty liveFeed.key).data
      let premium := byteArrayReadU64 m MktOff.premiumEwma.toNat
      let noDrift := isEmpty m = true ∨ premium = 0 ∨ premium = PREM_ZERO
      (e0.state ≠ STATE_LIVE ∧ e0.state ≠ STATE_SETTLING) ∨ percProg.key ≠ e0.percProg ∨ mkt.key ≠ e0.market ∨
      (e0.state = STATE_LIVE ∧
        (liveFeed.key ≠ e0.liveFeed ∨ (c.acctOrEmpty liveFeed.key).owner ≠ e0.liveFeedOwner ∨
          (noDrift ∧ e0.feedKind = FEED_CUSTOM ∧ BadCustom e0 l c.slot) ∨
          (noDrift ∧ e0.feedKind = FEED_PYTH_V2 ∧ e0.maxConfBps ≤ BPS_DEN ∧
            BadPyth e0 l c.slot c.unixTimestamp)))) :
    ¬ ∃ c' calls, RanCalling Percolator.EwmaOracle.dispatch c
      (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid c' calls := by
  rintro ⟨c', calls, ran⟩
  obtain ⟨cfg', mkt', feed', pda', prog', rest', same, -, -, -, facts⟩ := crank_accepted P G bounds ran op
  simp only [List.cons.injEq] at same
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same
  dsimp only at facts
  obtain ⟨-, state, program, market, -, -, -, price, made, -, -, -, live, -⟩ := facts
  dsimp only at bad
  rcases bad with h | h | h | ⟨isLive, bad⟩
  · exact state.elim h.1 h.2
  · exact h program
  · exact h market
  obtain ⟨feed, owner, pin, priced⟩ := live isLive
  have usable : ∀ (cap : (readEwma (c.acctOrEmpty cfg.key).data).feedKind = FEED_PYTH_V2 →
      (readEwma (c.acctOrEmpty cfg.key).data).maxConfBps ≤ BPS_DEN)
      (noDrift : isEmpty (c.acctOrEmpty mkt.key).data = true ∨
        byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.premiumEwma.toNat = 0 ∨
        byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.premiumEwma.toNat = PREM_ZERO),
      let e0 := readEwma (c.acctOrEmpty cfg.key).data
      let l := (c.acctOrEmpty liveFeed.key).data
      (e0.feedKind = FEED_CUSTOM →
        ∃ p q, customValidQuote l c.slot e0.maxFeedAge e0.maxConfBps p q) ∧
      (e0.feedKind = FEED_PYTH_V2 →
        ∃ p q, pythValidQuote l c.slot c.unixTimestamp e0.maxFeedAge e0.maxConfBps p q) := by
    intro cap noDrift e0 l
    rcases priced cap with ⟨-, -, -, custom, pyth⟩ | ⟨-, -, used, -, nonzero, nonmid, -⟩
    · refine ⟨fun is => ?_, fun is => ?_⟩
      · obtain ⟨p, q, valid, -⟩ := custom is
        exact ⟨p, q, valid⟩
      · obtain ⟨p, q, valid, -⟩ := pyth is
        exact ⟨p, q, valid⟩
    · rcases noDrift with h | h | h
      · rw [h] at used
        cases used
      · exact absurd h nonzero
      · exact absurd h nonmid
  rcases bad with h | h | ⟨noDrift, is, h⟩ | ⟨noDrift, is, small, h⟩
  · exact h feed
  · exact h owner
  · obtain ⟨p, q, valid⟩ := (usable (fun other => absurd (is.symm.trans other) (by decide)) noDrift).1 is
    exact not_custom h valid
  · obtain ⟨p, q, valid⟩ := (usable (fun _ => small) noDrift).2 is
    exact not_pyth h (pin is) valid

/-! ### Promise 5: what an accepted settlement did (`EwmaTriggerSettleMonotonicAndFrame`) -/

/-- The first metas are the accounts that the program saw. -/
theorem four {x : Query.Inputs (Fin 4)} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (saw : Saw x c ms sg ix pid) :
    ∃ a b d e rest, ms = a :: b :: d :: e :: rest ∧ x.key 0 = a.key ∧ x.key 1 = b.key ∧ x.key 2 = d.key ∧
      x.key 3 = e.key := by
  have keys := saw.keys
  match ms, keys with
  | a :: b :: d :: e :: rest, keys =>
    simp [List.ofFn_succ] at keys
    exact ⟨a, b, d, e, rest, rfl, keys.1.symm, keys.2.1.symm, keys.2.2.1.symm, keys.2.2.2.symm⟩
  | [], keys => simp [List.ofFn_succ] at keys
  | [_], keys => simp [List.ofFn_succ] at keys
  | [_, _], keys => simp [List.ofFn_succ] at keys
  | [_, _, _], keys => simp [List.ofFn_succ] at keys

/-- The age limit of the old text. -/
def effMaxAge (e0 : EwmaView) : UInt64 :=
  if e0.settleFeedKind != e0.feedKind || e0.settleMaxAge < e0.maxFeedAge
  then e0.settleMaxAge else e0.maxFeedAge

theorem since_le (age slot expiry : UInt64) :
    sinceExpiry age slot expiry ≤ age ∧ sinceExpiry age slot expiry ≤ slot - expiry := by
  unfold sinceExpiry
  split
  · next h => exact ⟨UInt64.le_refl _, UInt64.le_of_lt h⟩
  · next h => exact ⟨UInt64.not_lt.mp h, UInt64.le_refl _⟩

/-- A quote no older than the time since expiry was published at or after expiry. -/
theorem after_expiry {slot published expiry : UInt64} (expired : expiry ≤ slot) (early : published ≤ slot)
    (young : slot - published ≤ slot - expiry) : expiry ≤ published := by
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ early, UInt64.toNat_sub_of_le _ _ expired] at young
  rw [UInt64.le_iff_toNat_le] at expired early ⊢
  omega

/-- The config after a settlement. -/
def settleWords (a : ByteArray) (price : UInt64) (st : UInt8) : Contract.Words :=
  (Writes.nil
    |>.put EwoOff.settledPrice price
    |>.put 0 (patchStateWord0 (byteArrayReadU64 a 0) st)).words

theorem after_settle (a : ByteArray) (price : UInt64) (st : UInt8) (long : a.size = 376) :
    let e0 := readEwma a
    let e1 := readEwma (DslLifecycle.applyWordsBytes a (settleWords a price st))
    EwmaImmutableEq e1 e0 ∧ e1.ewmaPrice = e0.ewmaPrice ∧ e1.lastCrankSlot = e0.lastCrankSlot ∧
    e1.lastLivePrice = e0.lastLivePrice ∧ e1.state = st ∧ e1.settledPrice = price := by
  intro e0 e1
  obtain ⟨X, hX⟩ : ∃ X, X = store a 0 (patchStateWord0 (byteArrayReadU64 a 0) st) := ⟨_, rfl⟩
  have shape : DslLifecycle.applyWordsBytes a (settleWords a price st) = store X 344 price := hX ▸ rfl
  have s0 : X.size = 376 := hX ▸ (store_size _ _ _).trans long
  have head := head_write a a st (by omega)
  dsimp only at head
  rw [← hX] at head
  have same : ∀ j < 8, byteArrayRead (store X 344 price) j = byteArrayRead X j :=
    fun j small => read8_out _ _ _ _ (by omega)
  have kept : KeepsHead a (store X 344 price) :=
    ⟨fun j small ne => (same j small).trans (head.1.bytes j small ne)⟩
  have rest : ∀ j n, 8 ≤ j → j + n ≤ 344 ∨ 352 ≤ j →
      ∀ w ∈ settleWords a price st, w.1.toNat + 8 ≤ j ∨ j + n ≤ w.1.toNat := by
    intro j n low out w mem
    simp only [settleWords, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at mem
    have price' : EwoOff.settledPrice.toNat = 344 := rfl
    have zero : (0 : UInt64).toNat = 0 := rfl
    rcases mem with rfl | rfl
    all_goals
      dsimp only
      omega
  have r8 : ∀ j, 8 ≤ j → j + 1 ≤ 344 → _ := fun j lo hi => read8_miss a _ j (rest j 1 lo (.inl hi))
  have r64 : ∀ j, 8 ≤ j → (j + 8 ≤ 344 ∨ 352 ≤ j) → _ := fun j lo hi => read64_miss a _ j (rest j 8 lo hi)
  have rk : ∀ j, 8 ≤ j → j + 32 ≤ 344 → _ := fun j lo hi => readPubkey_miss a _ j (rest j 32 lo (.inl hi))
  have r16 := read16_miss a _ 10 (rest 10 2 (by omega) (.inl (by omega)))
  refine ⟨⟨(congrArg (byteArrayReadU32 · 0) shape).trans kept.magic,
    (congrArg (byteArrayRead · 5) shape).trans (kept.bytes 5 (by omega) (by omega)),
    (congrArg (byteArrayRead · 6) shape).trans (kept.bytes 6 (by omega) (by omega)),
      (congrArg (byteArrayRead · 7) shape).trans (kept.bytes 7 (by omega) (by omega)),
    r8 8 (by omega) (by omega), r8 9 (by omega) (by omega), r16,
    rk 16 (by omega) (by omega), rk 48 (by omega) (by omega), rk 80 (by omega) (by omega),
    rk 112 (by omega) (by omega), rk 144 (by omega) (by omega), rk 176 (by omega) (by omega),
    rk 208 (by omega) (by omega), rk 240 (by omega) (by omega), r64 272 (by omega) (.inl (by omega)),
    r64 280 (by omega) (.inl (by omega)), r64 288 (by omega) (.inl (by omega)),
    r64 296 (by omega) (.inl (by omega)), r64 304 (by omega) (.inl (by omega)),
    r64 312 (by omega) (.inl (by omega)), r64 320 (by omega) (.inl (by omega)),
    r64 328 (by omega) (.inl (by omega)), r64 360 (by omega) (.inr (by omega))⟩,
    r64 336 (by omega) (.inl (by omega)), r64 352 (by omega) (.inr (by omega)),
    r64 368 (by omega) (.inr (by omega)),
      (congrArg (byteArrayRead · 4) shape).trans ((same 4 (by omega)).trans head.2), ?_⟩
  change byteArrayReadU64 (DslLifecycle.applyWordsBytes a _) 344 = price
  rw [shape, read64_in _ _ _ (by omega)]

/-- The quote that one settlement took. -/
structure SettleRead (e0 : EwmaView) (l : ByteArray) (slot ts price : UInt64) : Prop where
  custom : e0.settleFeedKind = FEED_CUSTOM →
    let published := byteArrayReadU64 l FeedOff.publishSlot.toNat
    price = byteArrayReadU64 l FeedOff.price.toNat ∧ e0.expirySlot ≤ published ∧
    customValidQuote l slot (effMaxAge e0) e0.settleMaxConfBps price (byteArrayReadU64 l FeedOff.conf.toNat)
  pyth : e0.settleFeedKind = FEED_PYTH_V2 →
    let published := byteArrayReadU64 l PythOff.publishTime.toNat
    ((e0.flags &&& FLAG_PIN_SETTLE_FID) ≠ 0 → byteArrayReadPubkey l PythOff.feedId.toNat = e0.settleFeedId) ∧
    e0.expirySlot ≤ byteArrayReadU64 l PythOff.postedSlot.toNat ∧
    (ts < published ∨ ts - published ≤ (slot - e0.expirySlot) / 3) ∧
    pythFreshOk l slot ts (effMaxAge e0) ∧
    PythOff.minSize.toNat ≤ l.size ∧ byteArrayReadU64 l 0 = DISC_PYTH_V2 ∧
    byteArrayRead l PythOff.verLevel.toNat = 1 ∧
    0 < byteArrayReadU64 l PythOff.price.toNat ∧ (byteArrayReadU64 l PythOff.price.toNat >>> 63) = 0 ∧
    (e0.settleMaxConfBps ≤ BPS_DEN →
      ∃ feedC, pythValidQuote l slot ts (effMaxAge e0) e0.settleMaxConfBps price feedC)

theorem settle_accepted (S : SettlePromises) {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling Percolator.EwmaOracle.dispatch c ms sg ix pid c' calls) (op : byteArrayRead ix 0 = 2) :
    ∃ cfg mkt settleFeed percProg rest, ms = cfg :: mkt :: settleFeed :: percProg :: rest ∧
      metaIsWritable ms cfg.key = true ∧ (c.acctOrEmpty cfg.key).owner = pid ∧
      (c.acctOrEmpty cfg.key).data.size = EwoOff.size.toNat ∧
      let e0 := readEwma (c.acctOrEmpty cfg.key).data
      let sData := (c.acctOrEmpty settleFeed.key).data
      e0.magic = MAGIC_EWMA_ORACLE ∧ e0.mode = MODE_TERMINAL ∧ e0.state = STATE_LIVE ∧
      percProg.key = e0.percProg ∧ mkt.key = e0.market ∧ (c.acctOrEmpty mkt.key).owner = percProg.key ∧
      byteArrayRead (c.acctOrEmpty mkt.key).data MktOff.status.toNat = STATUS_ACTIVE ∧
      e0.expirySlot ≤ c.slot ∧ settleFeed.key = e0.settleFeed ∧
      (c.acctOrEmpty settleFeed.key).owner = e0.settleFeedOwner ∧ calls = [] ∧
      ∃ a', c'.accts cfg.key = some a' ∧
        let e1 := readEwma a'.data
        EwmaImmutableEq e1 e0 ∧ e1.ewmaPrice = e0.ewmaPrice ∧ e1.lastCrankSlot = e0.lastCrankSlot ∧
        e1.lastLivePrice = e0.lastLivePrice ∧ (e1.state = STATE_SETTLING ∨ e1.state = STATE_TERMINATED) ∧
        e0.minSettlePrice ≤ e1.settledPrice ∧ e1.settledPrice ≤ e0.maxSettlePrice ∧
        e1.state = (if byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat == e1.settledPrice
          then STATE_TERMINATED else STATE_SETTLING) ∧
        SettleRead e0 sData c.slot c.unixTimestamp e1.settledPrice ∧
        (∀ k, k ≠ cfg.key → c'.acctOrEmpty k = c.acctOrEmpty k) := by
  obtain ⟨-, kinds⟩ := S.onlyKinds c c' ms sg ix pid calls bounds ran op
  have one : ∀ kind quoted, SettleOfKind kind quoted → byteArrayRead ix 1 = kind →
      Settled quoted c c' ms sg ix pid calls := fun kind quoted promise is => promise c c' ms sg ix pid calls
        bounds ran op is
  have run : ∃ quoted, Settled quoted c c' ms sg ix pid calls ∧
      ∃ kind, ∀ x now q, quoted x now q → Pinned x kind ∧
        (q.fresh = true → cfgWord x EwoOff.expirySlot ≤ now.slot →
          q.conf.toNat ≤ q.price.toNat * (cfgWord x EwoOff.settleMaxConfBps).toNat / BPS_DEN.toNat →
          SettleRead (readEwma (x.acct 0).data) (x.acct 2).data now.slot now.unixTime q.price) := by
    have limit : ∀ (x : Query.Inputs (Fin 4)) kind,
        byteArrayRead (x.acct 0).data EwoOff.settleFeedKind.toNat = kind →
        effMaxAge (readEwma (x.acct 0).data) = ageLimit x kind := fun x kind is => by
      subst is
      rfl
    rcases kinds with is | is | is | is
    · refine ⟨_, one _ _ S.custom is, FEED_CUSTOM, fun x now q h => ⟨h.1, fun fresh expired narrow => ?_⟩⟩
      obtain ⟨_, seen, quoted⟩ := h.2
      have read := custom_read (l := 2) seen quoted
      have kind : (readEwma (x.acct 0).data).settleFeedKind = FEED_CUSTOM := h.1.1
      refine ⟨fun _ => ?_, fun other => absurd (kind.symm.trans other) (by decide)⟩
      have age := read.fresh.mp fresh
      have since := since_le (ageLimit x FEED_CUSTOM) now.slot (cfgWord x EwoOff.expirySlot)
      have range := read.range fresh
      refine ⟨read.price, after_expiry expired age.1 (UInt64.le_trans age.2 since.2),
        read.size, read.magic, age.1, ?_, read.price ▸ range.1, read.price ▸ range.2, ?_, read.price, rfl⟩
      · rw [limit x _ h.1.1]
        exact UInt64.le_trans age.2 since.1
      · rw [← read.conf, ← read.price]
        exact narrow
    · refine ⟨_, one _ _ S.pyth is, FEED_PYTH_V2, fun x now q h => ⟨h.1, fun fresh _ narrow => ?_⟩⟩
      obtain ⟨_, seen, quoted⟩ := h.2.1
      have read := pyth_read seen quoted
      have kind : (readEwma (x.acct 0).data).settleFeedKind = FEED_PYTH_V2 := h.1.1
      refine ⟨fun other => absurd (kind.symm.trans other) (by decide), fun _ => ?_⟩
      have young : pythFreshOk (x.acct 2).data now.slot now.unixTime (effMaxAge (readEwma (x.acct 0).data)) := by
        rw [limit x _ h.1.1]
        exact read.fresh.mp fresh
      refine ⟨fun flag => read.id (bne_iff_ne.mpr flag), h.2.2.1, h.2.2.2, young, read.size, read.disc, read.ver,
        read.price.1, read.price.2, fun cap => ?_⟩
      have under := Percolator.Oracles.Proofs.AdapterRead.narrow_le (UInt64.le_iff_toNat_le.mp cap) narrow
      exact ⟨q.conf, read.size, read.disc, read.ver, read.price.1, read.price.2, young,
        read.scaled fresh (read.narrow fresh (UInt64.le_iff_toNat_le.mpr under)), narrow⟩
    · refine ⟨_, one _ _ S.chainlink is, FEED_CHAINLINK, fun x now q h => ⟨h.1, fun _ _ _ => ?_⟩⟩
      have kind : (readEwma (x.acct 0).data).settleFeedKind = FEED_CHAINLINK := h.1.1
      exact ⟨fun other => absurd (kind.symm.trans other) (by decide),
        fun other => absurd (kind.symm.trans other) (by decide)⟩
    · refine ⟨_, one _ _ S.switchboard is, FEED_SWITCHBOARD, fun x now q h => ⟨h.1, fun _ _ _ => ?_⟩⟩
      have kind : (readEwma (x.acct 0).data).settleFeedKind = FEED_SWITCHBOARD := h.1.1
      exact ⟨fun other => absurd (kind.symm.trans other) (by decide),
        fun other => absurd (kind.symm.trans other) (by decide)⟩
  obtain ⟨quoted, ⟨x, q, saw, allowed, silent, wrote⟩, kind, reads⟩ := run
  obtain ⟨a, b, d, e, rest, rfl, k0, k1, k2, k3⟩ := four saw
  have acct : ∀ i, x.acct i = c.acctOrEmpty (x.key i) := saw.acct
  have cfgIs : x.acct 0 = c.acctOrEmpty a.key := by rw [acct, k0]
  have mktIs : x.acct 1 = c.acctOrEmpty b.key := by rw [acct, k1]
  have feedIs : x.acct 2 = c.acctOrEmpty d.key := by rw [acct, k2]
  have read := reads x ⟨c.slot, c.unixTimestamp⟩ q allowed.feed
  have more := read.2 allowed.fresh allowed.expired allowed.narrow
  have write : metaIsWritable (a :: b :: d :: e :: rest) a.key = true := by
    rw [← k0, ← saw.writable]
    exact allowed.writable
  have owned : (c.acctOrEmpty a.key).owner = pid := by
    rw [← cfgIs, ← saw.program]
    exact allowed.owned
  have long : (c.acctOrEmpty a.key).data.size = 376 :=
    (size_of_bounds bounds (m := a) (List.mem_cons_self ..) (k := EwoOff.size)
      (by
          rw [← cfgIs]
          exact allowed.size)).trans rfl
  have progKey : e.key = byteArrayReadPubkey (c.acctOrEmpty a.key).data 16 := by
    rw [← k3, allowed.program]
    change byteArrayReadPubkey (x.acct 0).data 16 = _
    rw [cfgIs]
  have mktKey : b.key = byteArrayReadPubkey (c.acctOrEmpty a.key).data 48 := by
    rw [← k1, allowed.market]
    change byteArrayReadPubkey (x.acct 0).data 48 = _
    rw [cfgIs]
  have feedKey : d.key = byteArrayReadPubkey (c.acctOrEmpty a.key).data 176 := by
    rw [← k2, read.1.2.1]
    change byteArrayReadPubkey (x.acct 0).data 176 = _
    rw [cfgIs]
  have feedOwner : (c.acctOrEmpty d.key).owner = byteArrayReadPubkey (c.acctOrEmpty a.key).data 208 := by
    rw [← feedIs, read.1.2.2]
    change byteArrayReadPubkey (x.acct 0).data 208 = _
    rw [cfgIs]
  have mktOwner : (c.acctOrEmpty b.key).owner = e.key := by
    rw [← mktIs, ← k3]
    exact allowed.marketOwner
  have price := allowed.low
  have top := allowed.high
  have expired := allowed.expired
  have magic := allowed.magic
  have terminal := allowed.terminal
  have live := allowed.live
  have active := allowed.marketActive
  unfold cfgWord at price top expired
  rw [cfgIs] at more magic terminal live price top expired
  rw [feedIs] at more
  rw [mktIs] at active
  obtain ⟨old, found⟩ : ∃ old, c.accts a.key = some old := by
    cases h : c.accts a.key with
    | none =>
      have empty : c.acctOrEmpty a.key = emptyChainAcct a.key := by
        simp only [Chain.acctOrEmpty, h]
        rfl
      rw [empty] at long
      exact absurd (show (0 : Nat) = 376 from long) (by decide)
    | some old => exact ⟨old, rfl⟩
  have oldIs : c.acctOrEmpty a.key = old := by simp only [Chain.acctOrEmpty, found]
  have after := wrote.written _ (List.mem_singleton.mpr rfl) old (by
      rw [k0]
      exact found)
  rw [k0, cfgIs, mktIs, afterWrites_eq, ← oldIs] at after
  obtain ⟨st, stIs⟩ : ∃ st, st =
      (if q.price == byteArrayReadU64 (c.acctOrEmpty b.key).data MktOff.markPrice.toNat then STATE_TERMINATED
       else STATE_SETTLING) := ⟨_, rfl⟩
  rw [← stIs] at after
  dsimp only at after
  have w := after_settle (c.acctOrEmpty a.key).data q.price st long
  dsimp only at w
  unfold settleWords at w
  obtain ⟨frozen, same1, same2, same3, state, settled⟩ := w
  refine ⟨a, b, d, e, rest, rfl, write, owned, long, magic, terminal, live, progKey, mktKey, mktOwner, active,
    expired, feedKey, feedOwner, silent, _, after, frozen, same1, same2, same3, ?_, ?_, ?_, ?_, ?_, fun k ne => ?_⟩
  · rw [state, stIs]
    split
    · exact .inr rfl
    · exact .inl rfl
  · rw [settled]
    exact price
  · rw [settled]
    exact top
  · rw [state, settled, stIs]
    exact ite_congr (by rw [Bool.beq_comm]) (fun _ => rfl) (fun _ => rfl)
  · rw [settled]
    exact more
  · exact wrote.others k (by
      rw [List.map_cons, List.map_nil, List.mem_singleton, k0]
      exact ne)

/-! ### Promise 6: what a settlement is refused for (`EwmaTriggerSettleRejectsAfterHoursOrPremature`) -/

/-- What stopped a Custom settlement in the old text. -/
def LateCustom (e0 : EwmaView) (l : ByteArray) : Prop :=
  byteArrayReadU64 l FeedOff.publishSlot.toNat < e0.expirySlot ∨
  byteArrayReadU64 l FeedOff.price.toNat < e0.minSettlePrice ∨
  e0.maxSettlePrice < byteArrayReadU64 l FeedOff.price.toNat

/-- The same for Pyth. -/
def LatePyth (e0 : EwmaView) (l : ByteArray) (slot ts : UInt64) : Prop :=
  let price := byteArrayReadU64 l PythOff.price.toNat
  let published := byteArrayReadU64 l PythOff.publishTime.toNat
  l.size < PythOff.minSize.toNat ∨ byteArrayReadU64 l 0 ≠ DISC_PYTH_V2 ∨
  byteArrayRead l PythOff.verLevel.toNat ≠ 1 ∨
  ((e0.flags &&& FLAG_PIN_SETTLE_FID) ≠ 0 ∧ byteArrayReadPubkey l PythOff.feedId.toNat ≠ e0.settleFeedId) ∨
  price = 0 ∨ (price >>> 63) ≠ 0 ∨ ¬ pythFreshOk l slot ts (effMaxAge e0) ∨
  byteArrayReadU64 l PythOff.postedSlot.toNat < e0.expirySlot ∨
  (published ≤ ts ∧ (slot - e0.expirySlot) / 3 < ts - published) ∨
  (e0.settleMaxConfBps ≤ BPS_DEN ∧ ∃ pE6 cE6, pythScaleOk price (byteArrayReadU64 l PythOff.conf.toNat)
    (byteArrayReadU32 l PythOff.expo.toNat) pE6 cE6 ∧ (pE6 < e0.minSettlePrice ∨ e0.maxSettlePrice < pE6))

theorem not_below {a b : UInt64} (below : a < b) (above : b ≤ a) : False :=
  absurd (UInt64.lt_of_lt_of_le below above) (UInt64.lt_irrefl _)

theorem settle_rejects (S : SettlePromises) (c : Chain) (pid : Pubkey)
    (cfg mkt settleFeed percProg : TxAccMeta) (rest : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (bounds : AgaveTxBounds c (cfg :: mkt :: settleFeed :: percProg :: rest) sg ix) (op : byteArrayRead ix 0 = 2)
    (bad : let e0 := readEwma (c.acctOrEmpty cfg.key).data
      let l := (c.acctOrEmpty settleFeed.key).data
      e0.mode ≠ MODE_TERMINAL ∨ e0.state ≠ STATE_LIVE ∨ c.slot < e0.expirySlot ∨
      (e0.settleFeedKind = FEED_CUSTOM ∧ LateCustom e0 l) ∨
      (e0.settleFeedKind = FEED_PYTH_V2 ∧ LatePyth e0 l c.slot c.unixTimestamp)) :
    ¬ ∃ c' calls, RanCalling Percolator.EwmaOracle.dispatch c
      (cfg :: mkt :: settleFeed :: percProg :: rest) sg ix pid c' calls := by
  rintro ⟨c', calls, ran⟩
  obtain ⟨cfg', mkt', feed', prog', rest', same, -, -, -, facts⟩ := settle_accepted S bounds ran op
  simp only [List.cons.injEq] at same
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same
  dsimp only at facts bad
  obtain ⟨-, mode, live, -, -, -, -, expired, -, -, -, a', -, -, -, -, -, -, low, high, -, read, -⟩ := facts
  rcases bad with h | h | h | ⟨kind, h⟩ | ⟨kind, h⟩
  · exact h mode
  · exact h live
  · exact not_below h expired
  · obtain ⟨price, published, -⟩ := read.custom kind
    rw [price] at low high
    rcases h with h | h | h
    · exact not_below h published
    · exact not_below h low
    · exact not_below h high
  · obtain ⟨pin, posted, young, fresh, size, disc, ver, positive, sign, quote⟩ := read.pyth kind
    rcases h with h | h | h | h | h | h | h | h | h | ⟨small, p, c', other, outside⟩
    · omega
    · exact h disc
    · exact h ver
    · exact h.2 (pin h.1)
    · rw [h] at positive
      exact absurd positive (UInt64.lt_irrefl _)
    · exact h sign
    · exact h fresh
    · exact not_below h posted
    · rcases young with future | within
      · exact not_below future h.1
      · exact not_below h.2 within
    · obtain ⟨feedC, -, -, -, -, -, -, scaled, -⟩ := quote small
      obtain ⟨rfl, rfl⟩ := scale_unique other scaled
      rcases outside with outside | outside
      · exact not_below outside low
      · exact not_below outside high

/-- `ewmaOracle_triggerSettle_requires_active_and_fresh_pyth`: a settlement of an oracle whose settle feed is Pyth
was of an active market, and of a publication that was fresh. -/
theorem triggerSettle_requires_active_and_fresh_pyth (S : SettlePromises) {c c' : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling Percolator.EwmaOracle.dispatch c ms sg ix pid c' calls) (op : byteArrayRead ix 0 = 2) :
    ∃ cfg mkt settleFeed percProg rest, ms = cfg :: mkt :: settleFeed :: percProg :: rest ∧
      byteArrayRead (c.acctOrEmpty mkt.key).data MktOff.status.toNat = STATUS_ACTIVE ∧
      ((readEwma (c.acctOrEmpty cfg.key).data).settleFeedKind = FEED_PYTH_V2 →
        pythFreshOk (c.acctOrEmpty settleFeed.key).data c.slot c.unixTimestamp
          (effMaxAge (readEwma (c.acctOrEmpty cfg.key).data))) := by
  obtain ⟨cfg, mkt, feed, prog, rest, same, -, -, -, facts⟩ := settle_accepted S bounds ran op
  dsimp only at facts
  obtain ⟨-, -, -, -, -, -, active, -, -, -, -, a', -, -, -, -, -, -, -, -, -, read, -⟩ := facts
  exact ⟨cfg, mkt, feed, prog, rest, same, active, fun pyth => (read.pyth pyth).2.2.2.1⟩

#print axioms crank_accepted
#print axioms triggerSettle_requires_active_and_fresh_pyth
#print axioms crank_rejects
#print axioms settle_accepted
#print axioms settle_rejects

end OldEwma
