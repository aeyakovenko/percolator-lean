import Percolator.Core.Impl.Core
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

end Percolator.Core.Abi
