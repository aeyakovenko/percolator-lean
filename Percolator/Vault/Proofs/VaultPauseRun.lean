import Percolator.Vault.Impl.VaultPause
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.World

/-!
# Percolator.Vault.Proofs.VaultPauseRun

Op 7 Pause and Op 8 Reopen compile, and run on concrete accounts: what each writes, the call it asks of the AMM, and
when it refuses.
-/
namespace Percolator.PercolatorVault.Queue.PauseRun

open LeanSVM LeanSVM.Verify
open Percolator Percolator.PercolatorVault Percolator.PercolatorVault.Queue Percolator.OracleAmmMatcher

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``pauseEntry with
  | .ok r => Lean.logInfo m!"[STRICT-CERT OK] pauseEntry: insns={r.insnCount}"
  | .error e => throwError "pauseEntry does not certify: {e}"
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``reopenEntry with
  | .ok r => Lean.logInfo m!"[STRICT-CERT OK] reopenEntry: insns={r.insnCount}"
  | .error e => throwError "reopenEntry does not certify: {e}"

private def prog : Pubkey := ⟨1, 0, 0, 0⟩
private def core : Pubkey := ⟨2, 0, 0, 0⟩
private def vault : Pubkey := ⟨3, 0, 0, 0⟩
private def pfl : Pubkey := ⟨6, 0, 0, 0⟩
private def amm : Pubkey := ⟨7, 0, 0, 0⟩
private def ctx : Pubkey := ⟨8, 0, 0, 0⟩
private def stranger : Pubkey := ⟨9, 0, 0, 0⟩
private def market : Pubkey := ⟨10, 0, 0, 0⟩
private def bump : UInt8 := 255
private def authority : Pubkey :=
  byteArrayReadPubkey ⟨(pdaDerive (pda3SeedsBytes TAG_PV_AUTH vault bump) (pubkeyToBytes prog)).toArray⟩ 0

private def bytes (size : UInt64) (fields : List (UInt64 × List UInt8)) : ByteArray :=
  fields.foldl (fun b f => (f.2.zipIdx).foldl (fun b v => b.set! (f.1.toNat + v.2) v.1) b)
    ⟨Array.replicate size.toNat 0⟩

private def u64 (v : UInt64) : List UInt8 := u64ToLeBytes v
private def u32 (v : UInt32) : List UInt8 := (u64ToLeBytes v.toUInt64).take 4
private def key (k : Pubkey) : List UInt8 := u64 k.w0 ++ u64 k.w1 ++ u64 k.w2 ++ u64 k.w3

/-- One open long position, booked at index 7, refreshed in slot `slot`. -/
private def position (slot : UInt64) : List (UInt64 × List UInt8) :=
  let leg := PflOff.headerSize
  [(leg + LegOff.active, [1]), (leg + LegOff.side, [SIDE_LONG]), (leg + LegOff.market, key market),
    (leg + LegOff.entryK, u64 7), (leg + LegOff.lastRefreshSlot, u64 slot), (leg + LegOff.postOracle, [1])]

/-- 5000 of 10000 shares are queued; the vault is worth 10000, of which `free` is cash. With `held`, its portfolio has
    a position in `market`, whose index is `index`. The vault was paused in slot `since` (0: not paused), requests are
    due after `delay` slots, and the AMM's exit was asked in slot `exit` (0: none pending). The position was refreshed
    in slot `now`; the market has this slot's price unless `cranked` is false. -/
private def chain (free : UInt64 := 1000) (liquidation : Bool := false) (pending : UInt64 := 5000)
    (held : Bool := false) (index : UInt64 := 7) (status : UInt8 := STATUS_ACTIVE) (owner : Pubkey := core)
    (since : UInt64 := 0) (now : UInt64 := 100) (delay : UInt64 := 0) (exit : UInt64 := 0)
    (total : UInt64 := 10000) (cranked : Bool := true) : Chain :=
  let acct (k o : Pubkey) (data : ByteArray) : ChainAcct := { key := k, lamports := 1, owner := o, data }
  let accounts : List ChainAcct :=
    [acct vault prog (bytes PvOff.fullSize [(PvOff.magic, u32 MAGIC_PVAULT), (PvOff.pdaBump, [bump]),
      (PvOff.percProg, key core), (PvOff.vaultPortfolio, key pfl), (PvOff.totalShares, u64 total),
      (PvOff.ammExitEpoch, u64 since), (PvOff.withdrawDelaySlots, u64 delay),
      (PvOff.allowedMatcherProg, key amm), (PvOff.totalPendingShares, u64 pending)]),
    acct pfl core (bytes PflOff.size ([(PflOff.magic, u32 MAGIC_PORTFOLIO), (PflOff.owner, key authority),
      (PflOff.matcherCtx, key ctx), (PflOff.capital, u64 free), (PflOff.totalLockedMm, u64 (10000 - free))] ++
      if held then position now else [])),
    acct market owner (bytes Market.size [(MktOff.magic, u32 MAGIC_MARKET), (MktOff.status, [status]),
      (MktOff.kLong, u64 index), (MktOff.lastOracleSlot, u64 (if cranked then now else now - 1))]),
    acct ctx amm (bytes AmmOff.size [(AmmOff.magic, u32 MAGIC_MRET), (AmmOff.lpPfl, key pfl),
      (AmmOff.percolatorProg, key core), (AmmOff.paused, [if liquidation then 1 else 0]),
      (AmmOff.exitRequestSlot, u64 exit)])]
  { accts := fun k => accounts.find? (·.key == k)
    keysConsistent := fun k a found => by simpa using List.find?_some found
    slot := now }

private def accounts : List TxAccMeta :=
  [⟨vault, true⟩, ⟨pfl, false⟩, ⟨authority, false⟩, ⟨amm, false⟩, ⟨ctx, true⟩]
private def withMarket : List TxAccMeta := accounts ++ [⟨market, false⟩]

/-- The called program is replaced by one that accepts every call and does nothing: these runs check what the vault
    asks for. Running the real AMM inside the interpreter is too slow. -/
private def run (c : Chain) (ms : List TxAccMeta := accounts) : SvmStep Unit :=
  pauseEntry ACC_MEM_LO { serializeTx c ms [] ⟨#[7]⟩ prog with cpiHandler := fun mem _ => (0, mem) }

private def error (c : Chain) (ms : List TxAccMeta := accounts) : Option UInt64 :=
  match run c ms with
  | .ok _ _ => none
  | .err e _ => some e

private def bytesOf (k : Pubkey) : List UInt8 := pubkeyToBytes k

/-- The slot in the vault and the calls made: program, data, and each account with its writable and signer flags. -/
private def result (c : Chain) : Option (UInt64 × List (List UInt8 × List UInt8 × List (List UInt8 × Bool × Bool))) :=
  match run c with
  | .ok _ post =>
    let after := commitTx c accounts [] post
    some (byteArrayReadU64 (after.acctOrEmpty vault).data PvOff.ammExitEpoch.toNat,
      post.cpiCalls.map fun call => (call.program, call.data, call.accounts))
  | .err _ _ => none

/-! The vault is short: it is paused in slot 100 and its AMM gets Op 3, signed by the vault's authority. -/
#guard result chain == some (100, [(bytesOf amm, [3],
  [(bytesOf ctx, true, false), (bytesOf pfl, false, false), (bytesOf authority, false, true)])])

/-! A matcher that never quotes is not called. -/
#guard result (chain (liquidation := true)) == some (100, [])

/-! Refusals: enough cash, nobody waiting, a stranger as matcher program or as authority. -/
#guard error (chain 9000) = some PErr.insufficientFunds
#guard error (chain (pending := 0)) = some PErr.insufficientFunds
#guard error chain (accounts.map fun m => if m.key == amm then ⟨stranger, false⟩ else m) = some Err.illegalOwner
#guard error chain (accounts.map fun m => if m.key == authority then ⟨stranger, false⟩ else m) =
  some VErr.pflMismatch

/-! With an open position. A loss that is not booked does not stop a pause, a gain does, unless the market is resolved.
    The market must be passed and be of the vault's Core. -/
#guard error (chain (held := true)) withMarket = none
#guard error (chain (held := true) (index := 5)) withMarket = none
#guard error (chain (held := true) (index := 9)) withMarket = some PErr.stalePortfolioLeg
#guard error (chain (held := true) (index := 9) (status := STATUS_RESOLVED)) withMarket = none
#guard error (chain (held := true)) accounts = some PErr.stalePortfolioLeg
#guard error (chain (held := true) (owner := stranger)) withMarket = some VErr.progMismatch

/-! ### Reopen -/

private def reopenRun (c : Chain) (ms : List TxAccMeta := accounts) : SvmStep Unit :=
  reopenEntry ACC_MEM_LO { serializeTx c ms [] ⟨#[8]⟩ prog with cpiHandler := fun mem _ => (0, mem) }

private def refusal (c : Chain) (ms : List TxAccMeta := accounts) : Option UInt64 :=
  match reopenRun c ms with
  | .ok _ _ => none
  | .err e _ => some e

private def reopened (c : Chain) : Option (UInt64 × List (List UInt8 × List UInt8)) :=
  match reopenRun c with
  | .ok _ post =>
    let after := commitTx c accounts [] post
    some (byteArrayReadU64 (after.acctOrEmpty vault).data PvOff.ammExitEpoch.toNat,
      post.cpiCalls.map fun call => (call.program, call.data))
  | .err _ _ => none

/-! Paused in slot 100. 750 slots later a vault that can pay reopens, and its AMM gets Op 4. -/
#guard reopened (chain 9000 (since := 100) (now := 850) (exit := 100)) == some (0, [(bytesOf amm, [4])])
#guard refusal (chain 9000 (since := 100) (now := 849) (exit := 100)) = some PErr.insufficientFunds
#guard refusal (chain (since := 100) (now := 850) (exit := 100)) = some PErr.insufficientFunds
/-! An AMM with no exit pending is not called. -/
#guard reopened (chain 9000 (since := 100) (now := 850)) == some (0, [])
/-! Nobody waits, or the day is over: whatever the numbers and positions say, with the five accounts alone. -/
#guard refusal (chain (pending := 0) (since := 100) (now := 101)) = none
#guard refusal (chain (since := 100) (now := 216100)) = none
#guard refusal (chain (since := 100) (now := 216099)) = some PErr.insufficientFunds
#guard refusal (chain (held := true) (index := 5) (status := STATUS_RESOLVED) (since := 100) (now := 216100)) = none
#guard refusal (chain (since := 100) (now := 216100) (total := 0)) = none
/-! A wait too long for any slot never ends, and does not wrap around. -/
#guard refusal (chain 9000 (since := 100) (now := 216100) (delay := 0xFFFFFFFFFFFFFFFF)) =
  some PErr.insufficientFunds
/-! A vault that is not paused is not reopened. -/
#guard refusal (chain 9000) = some VErr.capExceeded
/-! With an open position, before the day is over: the portfolio must be up to date. An unbooked loss or gain holds
    the vault closed, and so does a market without this slot's price, whose loss may not be in its index yet. -/
#guard refusal (chain 9000 (held := true) (since := 100) (now := 850)) withMarket = none
#guard refusal (chain 9000 (held := true) (index := 5) (since := 100) (now := 850)) withMarket =
  some PErr.stalePortfolioLeg
#guard refusal (chain 9000 (held := true) (index := 9) (since := 100) (now := 850)) withMarket =
  some PErr.stalePortfolioLeg
#guard refusal (chain 9000 (held := true) (since := 100) (now := 850) (cranked := false)) withMarket =
  some PErr.oracleStale
#guard refusal (chain 9000 (held := true) (since := 100) (now := 216100) (cranked := false)) withMarket = none
#guard refusal (chain 9000 (held := true) (since := 100) (now := 850)) = some PErr.stalePortfolioLeg

end Percolator.PercolatorVault.Queue.PauseRun
