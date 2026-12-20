import Percolator.Core.Impl.Core
import Percolator.Core.Kernels

/-!
# Percolator.Core.Impl.Withdraw

Declarative `LeanSVM.Verify.VerifiedCpiHandler2` specification for REAL compiled
`Percolator.Core.dispatch` Op 7 (`IxOp.withdrawCollateral`, `VaultOps.handleWithdrawCollateral`)
plus pure margin-at-current-marks and 5-bucket solvency definitions built exclusively from
`Percolator.Layout` constants.
-/
namespace Percolator.Core.Impl

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler
open Percolator

/-- Shared `AccountSpec` for a writable program-owned `Dex` account. -/
def dexSpec {ι : Type} : AccountSpec ι :=
  { writable := true
    owner    := .program
    minSize  := Dex.size
    tag      := some (Dex.magicOff, MAGIC_DEX)
    errTag   := PErr.invalidMagic }

/-- Decoded inputs read by Op 7 (`IxOp.withdrawCollateral`) before debits and CPI. -/
structure WithdrawRead where
  amount   : UInt64
  freeCap  : UInt64
  lockedMm : UInt64
  totalIm  : UInt64
  totCap   : UInt64
  vaultBal : UInt64
  decimals : UInt8
  bump     : UInt8

/-- Op 7 (`IxOp.withdrawCollateral`): owner-signed collateral withdrawal updating
    `PortfolioHeader.capital`, `Dex.totalCapital`, and `Dex.vaultBalance`, followed by the
    PDA-signed SPL `TransferChecked` CPI from `vaultPda` (slot 5) to `destTok` (slot 3).
    Accounts: `0: dex (W), 1: pfl (W), 2: owner (S), 3: destTok (W), 4: mint, 5: vaultPda (W),
    6: tokProg` (plus optional trailing market accounts for open legs in `Core.dispatch`). -/
def withdrawCollateralHandler :
    VerifiedCpiHandler2 (Fin 7) 9 WithdrawRead (UInt64 × UInt64 × UInt64) where
  first    := 1
  second   := 0
  specs    := [(0, dexSpec), (1, portfolioSpec), (2, signerSpec)]
  distinct := [(0, 1), (3, 5)]
  errAlias := PErr.aliasedAccounts
  read     := do
    let dSz ← Query.size 0
    Query.check (dSz == Dex.size) Err.invalidAccountData
    let pSz ← Query.size 1
    Query.check (pSz == PflOff.size) Err.invalidAccountData
    let dexOk ← Query.same (.field 1 PortfolioHeader.dexOff) (.account 0)
    Query.check dexOk PErr.dexMismatch
    let ownOk ← Query.same (.field 1 PortfolioHeader.ownerOff) (.account 2)
    Query.check ownOk PErr.ownerMismatch
    let mintOk ← Query.same (.field 0 Dex.quoteMintOff) (.account 4)
    Query.check mintOk PErr.mintMismatch
    let vaultOk ← Query.same (.field 0 Dex.vaultPdaOff) (.account 5)
    Query.check vaultOk PErr.vaultMismatch
    let amount ← Query.arg 1
    let freeCap ← Query.word 1 PortfolioHeader.capitalOff
    let lockedMm ← Query.word 1 PortfolioHeader.totalLockedMmOff
    let totalIm ← Query.word 1 PortfolioHeader.totalImOff
    let totCap ← Query.word 0 Dex.totalCapitalOff
    let vaultBal ← Query.word 0 Dex.vaultBalanceOff
    let decimals ← Query.byte 0 Dex.decimalsOff
    let bump ← Query.byte 0 Dex.vaultBumpOff
    return ⟨amount, freeCap, lockedMm, totalIm, totCap, vaultBal, decimals, bump⟩
  compute  := fun r _ => do
    Scalar.require (r.amount > 0) PErr.invalidParams
    Scalar.require (r.amount <= r.freeCap) PErr.insufficientFunds
    let remFree ← Scalar.sub r.freeCap r.amount
    let effCap ← Scalar.add remFree r.lockedMm
    Scalar.require (effCap >= r.totalIm) PErr.insufficientMargin
    let newTotCap ← Scalar.sub r.totCap r.amount
    let newVBal ← Scalar.sub r.vaultBal r.amount
    return (remFree, newTotCap, newVBal)
  fields₁  := fun _ _ res =>
    LeanSVM.Writes.nil.put PortfolioHeader.capitalOff res.1
  fields₂  := fun _ _ res =>
    LeanSVM.Writes.nil
      |>.put Dex.vaultBalanceOff res.2.2
      |>.put Dex.totalCapitalOff res.2.1
  after    := fun r _ _ p =>
    tokenTransferCheckedSigned (p.slot 6) (p.slot 5) (p.slot 4) (p.slot 3) (p.slot 5)
      r.amount r.decimals TAG_DEX_VAULT (AccountView.keyPtr (p.slot 0)) r.bump

/-- Canonical account list for Op 7 (`IxOp.withdrawCollateral`), with optional trailing markets. -/
def withdrawMetas (dex pfl owner destTok mint vault : Pubkey)
    (tokProg : Pubkey := splTokenProgId) (trail : List Pubkey := []) : List TxAccMeta :=
  [ ⟨dex, true⟩, ⟨pfl, true⟩, ⟨owner, false⟩, ⟨destTok, true⟩
  , ⟨mint, false⟩, ⟨vault, true⟩, ⟨tokProg, false⟩ ] ++
    trail.map fun k => ⟨k, false⟩

/-- Canonical 9-byte instruction data `[op, amount:u64 LE]`. -/
def amountIx (op : UInt8) (amount : UInt64) : ByteArray :=
  ⟨#[ op
    , (amount &&& 0xFF).toUInt8, ((amount >>> 8) &&& 0xFF).toUInt8
    , ((amount >>> 16) &&& 0xFF).toUInt8, ((amount >>> 24) &&& 0xFF).toUInt8
    , ((amount >>> 32) &&& 0xFF).toUInt8, ((amount >>> 40) &&& 0xFF).toUInt8
    , ((amount >>> 48) &&& 0xFF).toUInt8, ((amount >>> 56) &&& 0xFF).toUInt8 ]⟩

/-- Canonical 9-byte instruction data for Op 7 (`IxOp.withdrawCollateral`). -/
def withdrawIx (amount : UInt64) : ByteArray :=
  amountIx IxOp.withdrawCollateral amount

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

/-- Read leg slot `j` (`0 ≤ j < MAX_LEGS`) from raw portfolio account bytes. -/
def legAt (d : ByteArray) (j : Nat) : Leg :=
  portfolioLayout.readSlotBytes d j

/-- Whether leg `l` is active and non-flat. -/
def isOpenLeg (l : Leg) : Bool :=
  l.active != 0 && l.side != SIDE_FLAT

/-- Sum of `cachedIm` across all active non-flat legs in raw portfolio bytes `d`. -/
def sumOpenCachedIm (d : ByteArray) : Nat :=
  (List.range MAX_LEGS.toNat).foldl
    (fun acc j =>
      let l := legAt d j
      if isOpenLeg l then acc + l.cachedIm.toNat else acc) 0

/-- Sum of live expected initial margins (`legExpIm`) across all active non-flat legs against `c`. -/
def sumOpenExpIm (c : Chain) (d : ByteArray) : Nat :=
  (List.range MAX_LEGS.toNat).foldl
    (fun acc j =>
      let l := legAt d j
      if isOpenLeg l then acc + legExpIm l (Market.readBytes (c.acctOrEmpty l.market).data) else acc) 0

/-- 5-bucket DEX solvency (`C + I + R + F + B ≤ V`, hence `C + I + R + B ≤ V`). -/
def dexSolvent (d : Dex) : Prop :=
  d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat ≤ d.vaultBalance.toNat

end Percolator.Core.Impl
