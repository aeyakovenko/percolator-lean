import Percolator.Layout
import Percolator.Core.Kernels
import LeanSVM.Svm.Decl

/-!
# The words of the Core promises

Definitions that only the statements under `Core/Audit` use. The program does not run them.
-/
namespace Percolator.Core.Impl

open LeanSVM LeanSVM.Verify LeanSVM.Svm.Decl
open Percolator

/-! ### Accounts and data of a transaction -/

/-- Canonical 9-byte instruction data `[op, amount:u64 LE]`. -/
def amountIx (op : UInt8) (amount : UInt64) : ByteArray :=
  ⟨#[ op
    , (amount &&& 0xFF).toUInt8, ((amount >>> 8) &&& 0xFF).toUInt8
    , ((amount >>> 16) &&& 0xFF).toUInt8, ((amount >>> 24) &&& 0xFF).toUInt8
    , ((amount >>> 32) &&& 0xFF).toUInt8, ((amount >>> 40) &&& 0xFF).toUInt8
    , ((amount >>> 48) &&& 0xFF).toUInt8, ((amount >>> 56) &&& 0xFF).toUInt8 ]⟩

/-- Canonical account list for Op 7 (`IxOp.withdrawCollateral`), with optional trailing markets. -/
def withdrawMetas (dex pfl owner destTok mint vault : Pubkey)
    (tokProg : Pubkey := splTokenProgId) (trail : List Pubkey := []) : List TxAccMeta :=
  [ ⟨dex, true⟩, ⟨pfl, true⟩, ⟨owner, false⟩, ⟨destTok, true⟩
  , ⟨mint, false⟩, ⟨vault, true⟩, ⟨tokProg, false⟩ ] ++
    trail.map fun k => ⟨k, false⟩

/-- Canonical 9-byte instruction data for Op 7 (`IxOp.withdrawCollateral`). -/
def withdrawIx (amount : UInt64) : ByteArray :=
  amountIx IxOp.withdrawCollateral amount

/-- Canonical 7-account list for Op 6 (`IxOp.depositCollateral`). -/
def depositCollateralMetas (dex pfl owner srcTok mint vault : Pubkey)
    (tokProg : Pubkey := splTokenProgId) : List TxAccMeta :=
  [ ⟨dex, true⟩, ⟨pfl, true⟩, ⟨owner, false⟩, ⟨srcTok, true⟩
  , ⟨mint, false⟩, ⟨vault, true⟩, ⟨tokProg, false⟩ ]

/-- Canonical 9-byte instruction data for Op 6 (`IxOp.depositCollateral`). -/
def depositCollateralIx (amount : UInt64) : ByteArray :=
  amountIx IxOp.depositCollateral amount

/-- Canonical 7-account list for Op 8 (`IxOp.depositInsurance`). -/
def depositInsuranceMetas (dex mkt depositor srcTok mint vault : Pubkey)
    (tokProg : Pubkey := splTokenProgId) : List TxAccMeta :=
  [ ⟨dex, true⟩, ⟨mkt, true⟩, ⟨depositor, false⟩, ⟨srcTok, true⟩
  , ⟨mint, false⟩, ⟨vault, true⟩, ⟨tokProg, false⟩ ]

/-- Canonical 9-byte instruction data for Op 8 (`IxOp.depositInsurance`). -/
def depositInsuranceIx (amount : UInt64) : ByteArray :=
  amountIx IxOp.depositInsurance amount

/-- Canonical account list for Op 14 (`IxOp.startWindDown`, permissionless). -/
def windDownMetas (mktKey : Pubkey) : List TxAccMeta :=
  [⟨mktKey, true⟩]

/-- Canonical account list for Op 22 (`IxOp.setPortfolioMatcher`, bind mode). -/
def bindMatcherMetas (pflKey ownerKey matcherKey : Pubkey) : List TxAccMeta :=
  [⟨pflKey, true⟩, ⟨ownerKey, false⟩, ⟨matcherKey, false⟩]

/-- Canonical account list for Op 12 (`IxOp.liquidate`) in Mode 0 or Mode 1. -/
def liquidateMetas (dex mkt pfl liqTok mint vault : Pubkey)
    (tokProg : Pubkey := splTokenProgId)
    (mode1 : Option (Pubkey × Pubkey) := none)
    (trail : List Pubkey := []) : List TxAccMeta :=
  let base :=
    [ ⟨dex, true⟩, ⟨mkt, true⟩, ⟨pfl, true⟩, ⟨liqTok, true⟩
    , ⟨mint, false⟩, ⟨vault, true⟩, ⟨tokProg, false⟩ ]
  let extra := match mode1 with
    | some (liqPfl, liqOwner) => [⟨liqPfl, true⟩, ⟨liqOwner, false⟩]
    | none => []
  base ++ extra ++ trail.map fun k => ⟨k, false⟩

/-- Canonical 10-byte instruction data `[12, mode:u8, reqQty:u64 LE]`. -/
def liquidateIx (mode : UInt8) (reqQty : UInt64 := 0) : ByteArray :=
  ⟨⟨[IxOp.liquidate, mode] ++ u64ToLeBytes reqQty⟩⟩

/-- Canonical account metadata list for Op 23 (`TradeWithMatcher`) over `mkts`. -/
def tradeWithMatcherMetas (dex takerPfl takerOwner lpPfl matcherProg matcherCtx : Pubkey)
    (mkts : List Pubkey) : List TxAccMeta :=
  [⟨dex, true⟩, ⟨takerPfl, true⟩, ⟨takerOwner, false⟩,
   ⟨lpPfl, true⟩, ⟨matcherProg, false⟩, ⟨matcherCtx, true⟩] ++
    mkts.map fun m => ⟨m, true⟩

/-! ### Legs, and the money of a DEX -/

/-- Read leg slot `j` (`0 ≤ j < MAX_LEGS`) from raw portfolio account bytes. -/
def legAt (d : ByteArray) (j : Nat) : Leg :=
  portfolioLayout.readSlotBytes d j

/-- Whether leg `l` is active and non-flat. -/
def isOpenLeg (l : Leg) : Bool :=
  l.active != 0 && l.side != SIDE_FLAT

/-- 5-bucket DEX solvency (`C + I + R + F + B ≤ V`, hence `C + I + R + B ≤ V`). -/
def dexSolvent (d : Dex) : Prop :=
  d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat ≤ d.vaultBalance.toNat

/-- `DslLedger.LedgerSpec` tracking a DEX's 5-bucket liabilities (`C + I + R + F + B`). -/
def dexLiabilityLedger (dexKey : Pubkey) : LedgerSpec where
  keys := [dexKey]
  nodup := by simp
  contrib := fun _ oa => match oa with
    | some a =>
      let d := Dex.readBytes a.data
      d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
        d.totalRewards.toNat + d.totalBuffer.toNat
    | none => 0

/-- Canonical Op 23 DEX 5-bucket ledger view (`DslLedger.LedgerSpec`) over `[dexKey]`. -/
def dexBucketLedger (dexKey : Pubkey) : DslLedger.LedgerSpec where
  keys := [dexKey]
  nodup := by simp
  contrib := fun _ o => match o with
    | none => 0
    | some a =>
      let d := Dex.readBytes a.data
      d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
        d.totalRewards.toNat + d.totalBuffer.toNat

/-! ### Margin -/

/-- Exact ceiling division `⌈a / d⌉` matching `mulDiv64Ceil` (0 when `a = 0` or `d = 0`). -/
def ceilDiv (a d : Nat) : Nat :=
  if a = 0 ∨ d = 0 then 0 else (a + d - 1) / d

/-- Active open-interest word for `l.side` on `m`. -/
def legOi (l : Leg) (m : Market) : UInt64 :=
  if l.side == SIDE_LONG then m.oiLong else m.oiShort

/-- Active raw-basis denominator word for `l.side` on `m`. -/
def legRaw (l : Leg) (m : Market) : UInt64 :=
  if l.side == SIDE_LONG then m.rawBasisLong else m.rawBasisShort

/-- Exact ADL-adjusted effective quantity `effQtyCeil` for leg `l` against market `m`. -/
def legEffQtyNat (l : Leg) (m : Market) : Nat :=
  let oi := legOi l m
  let raw := legRaw l m
  if raw == 0 then 0
  else if oi >= raw then l.rawBasis.toNat
  else ceilDiv (l.rawBasis.toNat * oi.toNat) raw.toNat

/-- Exact post-ADL rounding cushion `adlDustMargin` for `eff` against `(oi, raw)`. -/
def legAdlDustNat (eff : Nat) (oi raw : UInt64) : Nat :=
  (Percolator.Core.Kernels.adlDustMargin (UInt64.ofNat eff) oi raw).toNat

/-- Exact margin requirement (`computeMarginWithAdlFloor` + `minMm` floor) at `bps` and `m.markPrice`. -/
def legMarginNat (l : Leg) (m : Market) (bps : UInt64) : Nat :=
  let eff := legEffQtyNat l m
  let raw0 :=
    if eff = 0 then 0
    else ceilDiv (ceilDiv (eff * m.markPrice.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat +
      legAdlDustNat eff (legOi l m) (legRaw l m)
  let exp0 := if eff = 0 then 0 else if raw0 < m.minMm.toNat then m.minMm.toNat else raw0
  if 0 < l.rawBasis.toNat ∧ exp0 < m.minMm.toNat then m.minMm.toNat else exp0

/-- Expected initial margin (`expM`) of leg `l` at current mark `m.markPrice` and `m.imBps`. -/
def legExpIm (l : Leg) (m : Market) : Nat := legMarginNat l m m.imBps

/-- Sum of live expected initial margins (`legExpIm`) across all active non-flat legs against `c`. -/
def sumOpenExpIm (c : Chain) (d : ByteArray) : Nat :=
  (List.range MAX_LEGS.toNat).foldl
    (fun acc j =>
      let l := legAt d j
      if isOpenLeg l then acc + legExpIm l (Market.readBytes (c.acctOrEmpty l.market).data) else acc) 0

/-! ### What a matcher may answer -/

/-- Pure return-header validity predicate for an external matcher CPI response. -/
def matcherHeaderValid (hdr : MatcherRetHeader) (reqSeq : UInt64) : Prop :=
  hdr.magic = MAGIC_MRET ∧ hdr.status = 0 ∧ hdr.seq = reqSeq

/-- Pure per-leg adversarial quote validity predicate enforcing price/fill bounds and
    economic buy/sell `limitPrice` protection inside core `percolator`. -/
def matcherQuoteValid (maxQty limitPrice : UInt64) (takerIsBuying : UInt8) (q : MatcherQuote) : Prop :=
  0 < q.price.toNat ∧ q.price.toNat ≤ MAX_PRICE.toNat ∧
  0 < q.size.toNat ∧ q.size.toNat ≤ maxQty.toNat ∧
  (limitPrice ≠ 0 →
    if takerIsBuying ≠ 0 then q.price.toNat ≤ limitPrice.toNat
    else limitPrice.toNat ≤ q.price.toNat)

/-- Named `CounterpartySpec` documenting the untrusted external matcher trust boundary for Op 23. -/
def externalMatcherSpec (maxQty limitPrice : UInt64) (takerIsBuying : UInt8) :
    CounterpartySpec MatcherQuote where
  label := "ExternalPropAmmMatcher"
  quoteRel := fun _ _ q => matcherQuoteValid maxQty limitPrice takerIsBuying q

/-- Decode offer `j` `(mode, takerIsLong, maxQty, limitPrice)` from Op 23 instruction bytes. -/
def matcherOfferAt (ix : ByteArray) (j : Nat) : UInt8 × UInt8 × UInt64 × UInt64 :=
  let off := 2 + 18 * j
  (byteArrayRead ix off, byteArrayRead ix (off + 1),
   byteArrayReadU64 ix (off + 2), byteArrayReadU64 ix (off + 10))

/-- Decode post-CPI leg `j` `MatcherQuote` `(execPrice, fillQty)` from `matcherCtx` bytes. -/
def matcherLegQuoteAt (mcData : ByteArray) (j : Nat) : MatcherQuote :=
  ⟨byteArrayReadU64 mcData (16 + 16 * j), byteArrayReadU64 mcData (24 + 16 * j)⟩

/-- Economic buy/sell direction flag for taker on an Op 23 offer `(mode, takerIsLong)`. -/
def takerIsBuyingOf (mode takerIsLong : UInt8) : UInt8 :=
  if (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0) then 1 else 0

/-- Per-leg quote validity bound against the named `CounterpartySpec` (`externalMatcherSpec`). -/
def matcherQuoteBound (ix mcData : ByteArray) (j : Nat) : Prop :=
  let (mode, takerIsLong, maxQty, limitPrice) := matcherOfferAt ix j
  (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧ 0 < maxQty.toNat ∧
  (externalMatcherSpec maxQty limitPrice (takerIsBuyingOf mode takerIsLong)).quoteRel
    (fun _ => 0) (fun _ => 0) (matcherLegQuoteAt mcData j)

end Percolator.Core.Impl
