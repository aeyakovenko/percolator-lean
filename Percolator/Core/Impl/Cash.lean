import Percolator.Core.Impl.Withdraw

/-!
# Percolator.Core.Impl.Cash

Declarative `LeanSVM.Verify.VerifiedCpiHandler2` specifications for REAL compiled
`Percolator.Core.dispatch` cash-deposit handlers built exclusively from `Percolator.Layout`:
- `depositCollateralHandler` (Op 6 `IxOp.depositCollateral`, `VaultOps.handleDepositCollateral`)
- `depositInsuranceHandler` (Op 8 `IxOp.depositInsurance`, `VaultOps.handleDepositInsurance`)
-/
namespace Percolator.Core.Impl

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler
open Percolator

/-- Shared `AccountSpec` for a required writable account (any owner/size). -/
def writableSpec {ι : Type} : AccountSpec ι :=
  { writable := true }

/-- Shared custody guard matching `Kernels.checkDexVaultAndMint`: canonical SPL Token or
    Token-2022 program, `dex.quoteMint = mint`, `dex.vaultPda = vault`, and `mint`/`vault`
    owned by `tokProg`. -/
@[inline] def checkDexVaultAndMintQuery {l : Nat} : Query (Fin 7) l Unit := do
  let tokKey ← readKey 6
  Query.check (tokKey == splTokenProgId || tokKey == splToken2022ProgId) PErr.invalidTokenProg
  let mintOk ← Query.same (.field 0 Dex.quoteMintOff) (.account 4)
  Query.check mintOk PErr.mintMismatch
  let vaultOk ← Query.same (.field 0 Dex.vaultPdaOff) (.account 5)
  Query.check vaultOk PErr.vaultMismatch
  let mintOwnOk ← Query.same (.owner 4) (.account 6)
  Query.check mintOwnOk PErr.invalidTokenProg
  let vaultOwnOk ← Query.same (.owner 5) (.account 6)
  Query.check vaultOwnOk PErr.invalidTokenProg

/-- Decoded inputs read by Op 6 (`IxOp.depositCollateral`). -/
structure DepositCollateralRead where
  amount   : UInt64
  vaultBal : UInt64
  totCap   : UInt64
  freeCap  : UInt64
  decimals : UInt8

/-- Op 6 (`IxOp.depositCollateral`): depositor-signed collateral top-up invoking user-signed SPL
    `TransferChecked` from `srcTok` (slot 3) to `vaultPda` (slot 5) and crediting
    `Dex.vaultBalance`, `Dex.totalCapital`, and `PortfolioHeader.capital`.
    Accounts: `0: dex (W), 1: pfl (W), 2: owner (S), 3: srcTok (W), 4: mint, 5: vaultPda (W),
    6: tokProg`. -/
def depositCollateralHandler :
    VerifiedCpiHandler2 (Fin 7) 9 DepositCollateralRead (UInt64 × UInt64 × UInt64) where
  first    := 0
  second   := 1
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
    checkDexVaultAndMintQuery
    let amount ← Query.arg 1
    let vaultBal ← Query.word 0 Dex.vaultBalanceOff
    let totCap ← Query.word 0 Dex.totalCapitalOff
    let freeCap ← Query.word 1 PortfolioHeader.capitalOff
    let decimals ← Query.byte 0 Dex.decimalsOff
    return ⟨amount, vaultBal, totCap, freeCap, decimals⟩
  compute  := fun r _ => do
    Scalar.require (r.amount > 0) PErr.invalidParams
    let newVBal ← Scalar.add r.vaultBal r.amount
    let newTotCap ← Scalar.add r.totCap r.amount
    let newCap ← Scalar.add r.freeCap r.amount
    return (newVBal, newTotCap, newCap)
  fields₁  := fun _ _ res =>
    LeanSVM.Writes.nil
      |>.put Dex.totalCapitalOff res.2.1
      |>.put Dex.vaultBalanceOff res.1
  fields₂  := fun _ _ res =>
    LeanSVM.Writes.nil.put PortfolioHeader.capitalOff res.2.2
  after    := fun r _ _ p =>
    tokenTransferChecked (p.slot 6) (p.slot 3) (p.slot 4) (p.slot 5) (p.slot 2)
      r.amount r.decimals

/-- Decoded inputs read by Op 8 (`IxOp.depositInsurance`). -/
structure DepositInsuranceRead where
  amount   : UInt64
  mktIns   : UInt64
  totIns   : UInt64
  vaultBal : UInt64
  decimals : UInt8

/-- Op 8 (`IxOp.depositInsurance`): permissionless depositor-signed insurance top-up on an active
    or wind-down market, invoking user-signed SPL `TransferChecked` from `srcTok` (slot 3) to
    `vaultPda` (slot 5) and crediting `Market.insurance`, `Dex.totalInsurance`, and
    `Dex.vaultBalance`.
    Accounts: `0: dex (W), 1: mkt (W), 2: depositor (S), 3: srcTok (W), 4: mint, 5: vaultPda (W),
    6: tokProg`. -/
def depositInsuranceHandler :
    VerifiedCpiHandler2 (Fin 7) 9 DepositInsuranceRead (UInt64 × UInt64 × UInt64) where
  first    := 1
  second   := 0
  specs    := [(0, dexSpec), (1, marketSpec), (2, signerSpec), (3, writableSpec), (5, writableSpec)]
  distinct := [(0, 1), (3, 5)]
  errAlias := PErr.aliasedAccounts
  read     := do
    let dSz ← Query.size 0
    Query.check (dSz == Dex.size) Err.invalidAccountData
    let mSz ← Query.size 1
    Query.check (mSz == Market.size) Err.invalidAccountData
    let dexOk ← Query.same (.field 1 Market.dexOff) (.account 0)
    Query.check dexOk PErr.dexMismatch
    checkDexVaultAndMintQuery
    let st ← Query.byte 1 Market.statusOff
    Query.check (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
    let amount ← Query.arg 1
    let mktIns ← Query.word 1 Market.insuranceOff
    let totIns ← Query.word 0 Dex.totalInsuranceOff
    let vaultBal ← Query.word 0 Dex.vaultBalanceOff
    let decimals ← Query.byte 0 Dex.decimalsOff
    return ⟨amount, mktIns, totIns, vaultBal, decimals⟩
  compute  := fun r _ => do
    Scalar.require (r.amount > 0) PErr.invalidParams
    let newMktIns ← Scalar.add r.mktIns r.amount
    let newTotIns ← Scalar.add r.totIns r.amount
    let newVBal ← Scalar.add r.vaultBal r.amount
    return (newMktIns, newTotIns, newVBal)
  fields₁  := fun _ _ res =>
    LeanSVM.Writes.nil.put Market.insuranceOff res.1
  fields₂  := fun _ _ res =>
    LeanSVM.Writes.nil
      |>.put Dex.vaultBalanceOff res.2.2
      |>.put Dex.totalInsuranceOff res.2.1
  after    := fun r _ _ p =>
    tokenTransferChecked (p.slot 6) (p.slot 3) (p.slot 4) (p.slot 5) (p.slot 2)
      r.amount r.decimals

/-- Canonical 9-byte instruction data `[op, amount:u64 LE]`. -/
def cashAmountIx (op : UInt8) (amount : UInt64) : ByteArray :=
  ⟨#[ op
    , (amount &&& 0xFF).toUInt8, ((amount >>> 8) &&& 0xFF).toUInt8
    , ((amount >>> 16) &&& 0xFF).toUInt8, ((amount >>> 24) &&& 0xFF).toUInt8
    , ((amount >>> 32) &&& 0xFF).toUInt8, ((amount >>> 40) &&& 0xFF).toUInt8
    , ((amount >>> 48) &&& 0xFF).toUInt8, ((amount >>> 56) &&& 0xFF).toUInt8 ]⟩

/-- Canonical 7-account list for Op 6 (`IxOp.depositCollateral`). -/
def depositCollateralMetas (dex pfl owner srcTok mint vault : Pubkey)
    (tokProg : Pubkey := splTokenProgId) : List TxAccMeta :=
  [ ⟨dex, true⟩, ⟨pfl, true⟩, ⟨owner, false⟩, ⟨srcTok, true⟩
  , ⟨mint, false⟩, ⟨vault, true⟩, ⟨tokProg, false⟩ ]

/-- Canonical 9-byte instruction data for Op 6 (`IxOp.depositCollateral`). -/
def depositCollateralIx (amount : UInt64) : ByteArray :=
  cashAmountIx IxOp.depositCollateral amount

/-- Canonical 7-account list for Op 8 (`IxOp.depositInsurance`). -/
def depositInsuranceMetas (dex mkt depositor srcTok mint vault : Pubkey)
    (tokProg : Pubkey := splTokenProgId) : List TxAccMeta :=
  [ ⟨dex, true⟩, ⟨mkt, true⟩, ⟨depositor, false⟩, ⟨srcTok, true⟩
  , ⟨mint, false⟩, ⟨vault, true⟩, ⟨tokProg, false⟩ ]

/-- Canonical 9-byte instruction data for Op 8 (`IxOp.depositInsurance`). -/
def depositInsuranceIx (amount : UInt64) : ByteArray :=
  cashAmountIx IxOp.depositInsurance amount

end Percolator.Core.Impl
