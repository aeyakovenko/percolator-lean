import Percolator.Core.Impl.Core
import Percolator.Core.Impl.Withdraw
import Percolator.Core.Dispatch
import Percolator.Layout

/-!
# Percolator.Core.Abi.Core

Executable `#guard` ABI cases directly exercising REAL compiled
`Percolator.Core.entrypoint` (and `serializeTx` / `commitTx`) on serialized
Solana transactions:
- Op 14 (`IxOp.startWindDown`): stale active → `0` + `STATUS_WINDDOWN`,
  fresh active → `PErr.oracleNotStale`, already wind-down → `PErr.invalidStatus`.
- Op 22 (`IxOp.setPortfolioMatcher`): owner-signed bind → `0` + updated `matcherCtx`,
  owner-signed clear → `0` + `Pubkey.zero`, unsigned → `Err.missingRequiredSignature`,
  wrong owner → `PErr.ownerMismatch`.
-/
namespace Percolator.Core.Abi

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl

private def abiPid : Pubkey := ⟨1, 2, 3, 4⟩
private def abiMktKey : Pubkey := ⟨5, 6, 7, 8⟩
private def abiPflKey : Pubkey := ⟨9, 10, 11, 12⟩
private def abiOwnerKey : Pubkey := ⟨13, 14, 15, 16⟩
private def abiOtherKey : Pubkey := ⟨21, 22, 23, 24⟩
private def abiMatcherKey : Pubkey := ⟨17, 18, 19, 20⟩

private def u64Bytes (v : UInt64) : Array UInt8 :=
  #[ (v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8
   , ((v >>> 16) &&& 0xFF).toUInt8, ((v >>> 24) &&& 0xFF).toUInt8
   , ((v >>> 32) &&& 0xFF).toUInt8, ((v >>> 40) &&& 0xFF).toUInt8
   , ((v >>> 48) &&& 0xFF).toUInt8, ((v >>> 56) &&& 0xFF).toUInt8 ]

private def pubkeyBytes (k : Pubkey) : Array UInt8 :=
  u64Bytes k.w0 ++ u64Bytes k.w1 ++ u64Bytes k.w2 ++ u64Bytes k.w3

private def mkMarketAcct (status : UInt8) (lastSlot maxStale : UInt64) : ChainAcct :=
  let bytes : Array UInt8 :=
    #[0x4D, 0x4B, 0x54, 0x50, status] ++ Array.replicate 83 0 ++
    u64Bytes lastSlot ++ Array.replicate 16 0 ++ u64Bytes maxStale ++ Array.replicate 344 0
  ⟨abiMktKey, abiPid, 1, ⟨bytes⟩, false⟩

private def mkPortfolioAcct (owner matcher : Pubkey) : ChainAcct :=
  let bytes : Array UInt8 :=
    #[0x50, 0x46, 0x4C, 0x4F] ++ Array.replicate 52 0 ++
    pubkeyBytes owner ++ Array.replicate 24 0 ++
    pubkeyBytes matcher ++ Array.replicate 832 0
  ⟨abiPflKey, abiPid, 1, ⟨bytes⟩, false⟩

private def mkAbiChain (slot : UInt64) (accts : List ChainAcct) : Chain :=
  { slot := slot
    accts := fun k => accts.find? (fun a => a.key == k)
    keysConsistent := fun _ _ h => beq_iff_eq.mp (List.find?_some (p := fun a : ChainAcct => a.key == _) h) }

private def runEntry (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (op : UInt8) : UInt64 × Chain :=
  let (rc, post) := Percolator.Core.entrypoint ACC_MEM_LO (serializeTx c ms sg ⟨#[op]⟩ abiPid)
  (rc, if rc == 0 then commitTx c ms sg post else c)

/-! ### Op 14 (`IxOp.startWindDown`) Real Entrypoint `#guard`s -/

private def mktActive : ChainAcct := mkMarketAcct STATUS_ACTIVE 100 10
private def mktWindDown : ChainAcct := mkMarketAcct STATUS_WINDDOWN 100 10

#guard
  let c := mkAbiChain 111 [mktActive]
  let (rc, c') := runEntry c (windDownMetas abiMktKey) [] IxOp.startWindDown
  match c'.accts abiMktKey with
  | some a => rc == 0 && (Market.readBytes a.data).status == STATUS_WINDDOWN
  | none => false

#guard
  let c := mkAbiChain 110 [mktActive]
  let (rc, _) := runEntry c (windDownMetas abiMktKey) [] IxOp.startWindDown
  rc == PErr.oracleNotStale

#guard
  let c := mkAbiChain 200 [mktWindDown]
  let (rc, _) := runEntry c (windDownMetas abiMktKey) [] IxOp.startWindDown
  rc == PErr.invalidStatus

/-! ### Op 22 (`IxOp.setPortfolioMatcher`) Real Entrypoint `#guard`s -/

private def pflBase : ChainAcct := mkPortfolioAcct abiOwnerKey Pubkey.zero
private def pflBound : ChainAcct := mkPortfolioAcct abiOwnerKey abiMatcherKey

#guard
  let c := mkAbiChain 1 [pflBase]
  let ms := bindMatcherMetas abiPflKey abiOwnerKey abiMatcherKey
  let (rc, c') := runEntry c ms [abiOwnerKey] IxOp.setPortfolioMatcher
  match c'.accts abiPflKey with
  | some a => rc == 0 && (PortfolioHeader.readBytes a.data).matcherCtx == abiMatcherKey
  | none => false

#guard
  let c := mkAbiChain 1 [pflBound]
  let ms := clearMatcherMetas abiPflKey abiOwnerKey
  let (rc, c') := runEntry c ms [abiOwnerKey] IxOp.setPortfolioMatcher
  match c'.accts abiPflKey with
  | some a => rc == 0 && (PortfolioHeader.readBytes a.data).matcherCtx == Pubkey.zero
  | none => false

#guard
  let c := mkAbiChain 1 [pflBase]
  let ms := bindMatcherMetas abiPflKey abiOwnerKey abiMatcherKey
  let (rc, _) := runEntry c ms [] IxOp.setPortfolioMatcher
  rc == Err.missingRequiredSignature

#guard
  let c := mkAbiChain 1 [pflBase]
  let ms := bindMatcherMetas abiPflKey abiOtherKey abiMatcherKey
  let (rc, _) := runEntry c ms [abiOtherKey] IxOp.setPortfolioMatcher
  rc == PErr.ownerMismatch

/-! ### Op 7 (`IxOp.withdrawCollateral`) Real Entrypoint `#guard`s -/

private def abiVaultPid : Pubkey :=
  ⟨0xb55f5e3b772a42c8, 0x5d82d5f182e146ac, 0x25340da87efba508, 0x8841710d49c28c81⟩
private def abiDexKey : Pubkey :=
  ⟨0x0823a4f28e304056, 0x1bf61654845aaecf, 0x429f5d344de7e108, 0xc1cccc89e4875975⟩
private def abiVaultKey : Pubkey :=
  ⟨0x183fed3ae2bf6450, 0x641fb5f7dbfe1023, 0x09593df0d4f04807, 0x5b4ab1d17608477e⟩
private def abiWPflKey : Pubkey := ⟨9, 9, 9, 9⟩
private def abiWOwnerKey : Pubkey := ⟨7, 7, 7, 7⟩
private def abiWDestKey : Pubkey := ⟨8, 8, 8, 8⟩
private def abiWMintKey : Pubkey := ⟨6, 6, 6, 6⟩
private def abiWMktKey : Pubkey := ⟨10, 10, 10, 10⟩

private def mkDexAcct (vBal totCap : UInt64) : ChainAcct :=
  let bytes : Array UInt8 :=
    #[0x50, 0x44, 0x45, 0x58, 0, 255, 6, 0] ++
    pubkeyBytes abiWMintKey ++ pubkeyBytes abiVaultKey ++
    Array.replicate 16 0 ++ u64Bytes vBal ++ u64Bytes totCap ++ Array.replicate 32 0
  ⟨abiDexKey, abiVaultPid, 1, ⟨bytes⟩, false⟩

private def mkFlatPflAcct (cap lockedMm totalIm : UInt64) : ChainAcct :=
  let bytes : Array UInt8 :=
    #[0x50, 0x46, 0x4C, 0x4F, 0, 0, 0, 0] ++ Array.replicate 8 0 ++ u64Bytes lockedMm ++
    pubkeyBytes abiDexKey ++ pubkeyBytes abiWOwnerKey ++ u64Bytes cap ++
    u64Bytes lockedMm ++ u64Bytes totalIm ++ Array.replicate 864 0
  ⟨abiWPflKey, abiVaultPid, 1, ⟨bytes⟩, false⟩

private def mkOpenPflAcct (cap lockedMm totalIm legSlot cachedIm : UInt64) : ChainAcct :=
  let hdr : Array UInt8 :=
    #[0x50, 0x46, 0x4C, 0x4F, 1, 0, 0, 0] ++ Array.replicate 8 0 ++ u64Bytes lockedMm ++
    pubkeyBytes abiDexKey ++ pubkeyBytes abiWOwnerKey ++ u64Bytes cap ++
    u64Bytes lockedMm ++ u64Bytes totalIm ++ Array.replicate 32 0
  let leg0 : Array UInt8 :=
    #[1, 1, 0, 1, 0, 0, 0, 0] ++ Array.replicate 8 0 ++ pubkeyBytes abiWMktKey ++
    u64Bytes 1_000_000 ++ u64Bytes 1_000_000 ++ u64Bytes 0 ++
    u64Bytes 280_000 ++ u64Bytes cachedIm ++ u64Bytes legSlot ++ u64Bytes 280_000
  ⟨abiWPflKey, abiVaultPid, 1, ⟨hdr ++ leg0 ++ Array.replicate 728 0⟩, false⟩

private def mkOpenMktAcct : ChainAcct :=
  let bytes : Array UInt8 :=
    #[0x4D, 0x4B, 0x54, 0x50, 0] ++ Array.replicate 75 0 ++
    u64Bytes 1_000_000 ++ u64Bytes 1 ++ Array.replicate 32 0 ++
    u64Bytes 5000 ++ u64Bytes 2800 ++ Array.replicate 64 0 ++
    u64Bytes 1_000_000 ++ Array.replicate 8 0 ++ u64Bytes 1_000_000 ++ Array.replicate 24 0 ++
    u64Bytes 1_000_000 ++ Array.replicate 32 0 ++ u64Bytes 100 ++ Array.replicate 160 0
  ⟨abiWMktKey, abiVaultPid, 1, ⟨bytes⟩, false⟩

private def mkTokAcct (key owner : Pubkey) (amt : UInt64) : ChainAcct :=
  let bytes : Array UInt8 :=
    pubkeyBytes abiWMintKey ++ pubkeyBytes owner ++ u64Bytes amt ++
    Array.replicate 36 0 ++ #[1] ++ Array.replicate 56 0
  ⟨key, splTokenProgId, 1, ⟨bytes⟩, false⟩

private def abiMintAcct : ChainAcct :=
  ⟨abiWMintKey, splTokenProgId, 1, ⟨Array.replicate 44 0 ++ #[6, 1] ++ Array.replicate 36 0⟩, false⟩

private def runWithdraw (c : Chain) (sg : List Pubkey) (amt : UInt64)
    (trail : List Pubkey := []) : UInt64 × Chain :=
  let ms := withdrawMetas abiDexKey abiWPflKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey
    splTokenProgId trail
  let (rc, post) := Percolator.Core.entrypoint ACC_MEM_LO (serializeTx c ms sg (withdrawIx amt) abiVaultPid)
  (rc, if rc == 0 then commitTx c ms sg post else c)

-- Unsigned Op 7 rejected with `Err.missingRequiredSignature`
#guard
  let c := mkAbiChain 1
    [mkDexAcct 1_000_000 1_000_000, mkFlatPflAcct 300_000 0 0,
     mkTokAcct abiVaultKey abiVaultKey 1_000_000, mkTokAcct abiWDestKey abiWOwnerKey 0, abiMintAcct]
  (runWithdraw c [] 40_000).1 == Err.missingRequiredSignature

-- Over-capital Op 7 rejected with `PErr.insufficientFunds`
#guard
  let c := mkAbiChain 1
    [mkDexAcct 1_000_000 1_000_000, mkFlatPflAcct 300_000 0 0,
     mkTokAcct abiVaultKey abiVaultKey 1_000_000, mkTokAcct abiWDestKey abiWOwnerKey 0, abiMintAcct]
  (runWithdraw c [abiWOwnerKey] 300_001).1 == PErr.insufficientFunds

-- Margin-short Op 7 rejected with `PErr.insufficientMargin`
#guard
  let c := mkAbiChain 1
    [mkDexAcct 1_000_000 1_000_000, mkOpenPflAcct 300_000 280_000 500_000 1 500_000,
     mkTokAcct abiVaultKey abiVaultKey 1_000_000, mkTokAcct abiWDestKey abiWOwnerKey 0,
     abiMintAcct, mkOpenMktAcct]
  (runWithdraw c [abiWOwnerKey] 80_001 [abiWMktKey]).1 == PErr.insufficientMargin

-- Stale open-leg Op 7 rejected with `PErr.stalePortfolioLeg`
#guard
  let c := mkAbiChain 2
    [mkDexAcct 1_000_000 1_000_000, mkOpenPflAcct 300_000 280_000 500_000 1 500_000,
     mkTokAcct abiVaultKey abiVaultKey 1_000_000, mkTokAcct abiWDestKey abiWOwnerKey 0,
     abiMintAcct, mkOpenMktAcct]
  (runWithdraw c [abiWOwnerKey] 40_000 [abiWMktKey]).1 == PErr.stalePortfolioLeg

-- Happy flat Op 7 withdrawal succeeds with exact `vaultBalance`/`totalCapital`/`capital` debits
#guard
  let c := mkAbiChain 1
    [mkDexAcct 1_000_000 1_000_000, mkFlatPflAcct 300_000 0 0,
     mkTokAcct abiVaultKey abiVaultKey 1_000_000, mkTokAcct abiWDestKey abiWOwnerKey 0, abiMintAcct]
  let (rc, c') := runWithdraw c [abiWOwnerKey] 40_000
  match c'.accts abiDexKey, c'.accts abiWPflKey with
  | some d, some p =>
    rc == 0 && (Dex.readBytes d.data).vaultBalance == 960_000 &&
      (Dex.readBytes d.data).totalCapital == 960_000 &&
      (PortfolioHeader.readBytes p.data).capital == 260_000
  | _, _ => false

-- Happy active 1-leg Op 7 withdrawal (`mmBps = 2800`) succeeds with exact debits
#guard
  let c := mkAbiChain 1
    [mkDexAcct 1_000_000 1_000_000, mkOpenPflAcct 300_000 280_000 500_000 1 500_000,
     mkTokAcct abiVaultKey abiVaultKey 1_000_000, mkTokAcct abiWDestKey abiWOwnerKey 0,
     abiMintAcct, mkOpenMktAcct]
  let (rc, c') := runWithdraw c [abiWOwnerKey] 40_000 [abiWMktKey]
  match c'.accts abiDexKey, c'.accts abiWPflKey with
  | some d, some p =>
    rc == 0 && (Dex.readBytes d.data).vaultBalance == 960_000 &&
      (Dex.readBytes d.data).totalCapital == 960_000 &&
      (PortfolioHeader.readBytes p.data).capital == 260_000
  | _, _ => false

end Percolator.Core.Abi
