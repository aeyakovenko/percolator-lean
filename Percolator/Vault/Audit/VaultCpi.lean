import Percolator.Vault.Audit.Vault
import Percolator.Core.Dispatch

/-!
# Percolator.Vault.Audit.VaultCpi

User-facing audit promises stated directly over the REAL compiled
`Percolator.PercolatorVault.dispatch` (and REAL `Percolator.Core.dispatch` for the
`#248` open-leg `RefreshLeg` crank) for the Half 2 CPI opcodes (`Op 2 DepositVault`,
`Op 3 WithdrawVault`, `Op 9 SettleMaturedWithdrawVault`, plus `#248` full-burn / pay=0 /
matured queued / open-leg delayed exit closure), paired 1-to-1 with concrete
outer-existential (`∃`) non-vacuity witnesses.

ZERO imports from `Verify/`, `Proofs/`, `CPI`, or `QueryByte`.

## Named Trust Assumptions
- **`ClockSysvar`:** The Solana runtime Clock sysvar supplies the transaction slot `c.slot`.
- **`CoreAndSplCpi`:** Ops 2, 3, 9 invoke Core (`Percolator.Core.dispatch`) and SPL Token
  via Agave CPI. Backward pre-CPI isolation/rejection promises quantify over ANY
  `cpiH : VerifyCpiHandler`, while forward `#248` settlement witnesses instantiate the concrete
  linked `Percolator.Core.dispatch` + classic SPL Token (`defaultCpiHandler`) CPI handler
  (`coreSplCpiHandler`).
-/
namespace Percolator.Vault.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.PercolatorVault

/-! ### Direct Execution Wrappers (REAL `PercolatorVault.dispatch` & `Core.dispatch`) -/

/-- Execute REAL `Percolator.PercolatorVault.dispatch` with an explicit CPI handler
    and linked-callee allowlist (used for real Core + SPL Token CPI settlement). -/
abbrev vaultDispatchFull (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (cpiH : VerifyCpiHandler)
    (linked : List (List UInt8)) : SvmStep Unit :=
  Percolator.PercolatorVault.dispatch ACC_MEM_LO
    { serializeTx c ms sg ix pid with cpiHandler := cpiH, linkedCalleeProgs := linked }

/-- Post-transaction `Chain` under REAL `Percolator.PercolatorVault.dispatch` with an
    explicit CPI handler and linked-callee allowlist. -/
abbrev runVaultFull (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (cpiH : VerifyCpiHandler)
    (linked : List (List UInt8)) : Chain :=
  executeChainTxn c pid
    (fun ptr s => Percolator.PercolatorVault.dispatch ptr
      { s with cpiHandler := cpiH, linkedCalleeProgs := linked })
    ms sg ix

/-- Whether REAL `Percolator.PercolatorVault.dispatch` succeeded under `(cpiH, linked)`. -/
abbrev vaultFullOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (cpiH : VerifyCpiHandler)
    (linked : List (List UInt8)) : Bool :=
  Contract.succeeded (vaultDispatchFull c pid ms sg ix cpiH linked)

/-- Concrete Agave multi-program CPI handler linking `corePid` directly to the REAL compiled
    `Percolator.Core.dispatch` (depth budget 2: Vault -> Core -> SPL Token) with
    `defaultCpiHandler` for classic SPL Token v1 & System Program CPIs and caller `pid` on
    the Agave instruction stack. -/
abbrev coreSplCpiHandler (corePid pid : Pubkey) : VerifyCpiHandler :=
  CalleeLinkDepth.depthCpiHandler
    (fun k => if k == corePid then some Percolator.Core.dispatch else none)
    2 defaultCpiHandler [pid] [pubkeyToBytes corePid]

/-- Post-transaction `Chain` under REAL `Percolator.PercolatorVault.dispatch` linked directly
    to REAL `Percolator.Core.dispatch` + classic SPL Token (`defaultCpiHandler`). -/
abbrev runVaultCoreSpl (c : Chain) (pid corePid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Chain :=
  runVaultFull c pid ms sg ix (coreSplCpiHandler corePid pid) [pubkeyToBytes corePid]

/-- Whether REAL `Percolator.PercolatorVault.dispatch` succeeded when linked directly to REAL
    `Percolator.Core.dispatch` + classic SPL Token (`defaultCpiHandler`). -/
abbrev vaultCoreSplOk (c : Chain) (pid corePid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Bool :=
  vaultFullOk c pid ms sg ix (coreSplCpiHandler corePid pid) [pubkeyToBytes corePid]

/-- Execute REAL `Percolator.Core.dispatch` on a serialized Solana transaction. -/
abbrev runCore (c : Chain) (corePid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Chain :=
  executeChainTxn c corePid Percolator.Core.dispatch ms sg ix

/-- Whether REAL `Percolator.Core.dispatch` succeeded on a serialized Solana transaction. -/
abbrev coreOk (c : Chain) (corePid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Bool :=
  Contract.succeeded (Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix corePid))

/-! ### Additional Byte-Decoded Views (`Vault` config, `SPL Token`, `Leg`) -/

def readVaultDex (b : ByteArray) : Pubkey := byteArrayReadPubkey b PvOff.dex.toNat
def readVaultLockup (b : ByteArray) : UInt64 := byteArrayReadU64 b PvOff.lockupSlots.toNat
def readVaultDepositCap (b : ByteArray) : UInt64 := byteArrayReadU64 b PvOff.depositCap.toNat
def readVaultMinDeposit (b : ByteArray) : UInt64 := byteArrayReadU64 b PvOff.minDeposit.toNat
def readVaultFeeTok (b : ByteArray) : Pubkey := byteArrayReadPubkey b PvOff.vaultFeeTok.toNat

def readSplMint (b : ByteArray) : Pubkey := byteArrayReadPubkey b 0
def readSplOwner (b : ByteArray) : Pubkey := byteArrayReadPubkey b 32
def readSplAmount (b : ByteArray) : UInt64 := byteArrayReadU64 b 64
def readSplState (b : ByteArray) : UInt8 := byteArrayRead b 108

def readLegAt (b : ByteArray) (idx : Nat) : Leg :=
  Leg.readBytes (sliceBytes b (PflOff.headerSize.toNat + idx * PflOff.legStride.toNat) Leg.size.toNat)

/-! ### Instruction Builders & Account-Meta Helpers -/

def depositVaultIx (amount : UInt64) : ByteArray :=
  ⟨#[2] ++ (u64ToLeBytes amount).toArray⟩

def depositVaultMinIx (amount minSharesOut : UInt64) : ByteArray :=
  ⟨#[2] ++ (u64ToLeBytes amount).toArray ++ (u64ToLeBytes minSharesOut).toArray⟩

def withdrawVaultIx (burnShares : UInt64) : ByteArray :=
  ⟨#[3] ++ (u64ToLeBytes burnShares).toArray⟩

def settleMaturedIx : ByteArray := ⟨#[9]⟩

def coreRefreshLegIx : ByteArray := ⟨#[IxOp.refreshLeg]⟩

def coreRefreshLegMetas (dex mkt pfl : Pubkey) : List TxAccMeta :=
  [⟨dex, true⟩, ⟨mkt, true⟩, ⟨pfl, true⟩]

def withdrawVaultMetas (vault receipt owner destTok dex vaultPfl vaultAuthPda mint dexVault
    tokProg percProg : Pubkey) (trail : List Pubkey := []) : List TxAccMeta :=
  [⟨vault, true⟩, ⟨receipt, true⟩, ⟨owner, true⟩, ⟨destTok, true⟩, ⟨dex, true⟩,
   ⟨vaultPfl, true⟩, ⟨vaultAuthPda, false⟩, ⟨mint, false⟩, ⟨dexVault, true⟩,
   ⟨tokProg, false⟩, ⟨percProg, false⟩] ++ trail.map (fun k => ⟨k, false⟩)

def depositVaultMetas (vault receipt depositor depTok dex vaultPfl mint dexVault
    tokProg percProg : Pubkey) (trail : List Pubkey := []) : List TxAccMeta :=
  [⟨vault, true⟩, ⟨receipt, true⟩, ⟨depositor, false⟩, ⟨depTok, true⟩, ⟨dex, true⟩,
   ⟨vaultPfl, true⟩, ⟨mint, false⟩, ⟨dexVault, true⟩, ⟨tokProg, false⟩, ⟨percProg, false⟩] ++
    trail.map (fun k => ⟨k, false⟩)

/-! ### Promise 9: `WithdrawVault` Settlement Summary (Partial, Full-Burn, Pay=0) -/

/-- Observable post-state effects of a paying `WithdrawVault` (Op 3) settlement on REAL
    `Percolator.PercolatorVault.dispatch`: vault shares debited, receipt shares debited &
    `owner` untouched on partial burn (or receipt closed & rent refunded to `owner` on full
    burn), Core DEX & portfolio capital debited by `pay`, SPL tokens transferred
    `dexVault -> destTok` by `pay`, and all third-party non-target accounts untouched. -/
def WithdrawPayEffects (c c' : Chain) (vault receipt owner destTok dex pfl dexVault : Pubkey)
    (burn pay : UInt64) (isFull : Bool) : Prop :=
  let v0 := readVault (c.acctOrEmpty vault).data
  let v1 := readVault (c'.acctOrEmpty vault).data
  let r0 := readReceipt (c.acctOrEmpty receipt).data
  let r1 := readReceipt (c'.acctOrEmpty receipt).data
  let d0 := Dex.readBytes (c.acctOrEmpty dex).data
  let d1 := Dex.readBytes (c'.acctOrEmpty dex).data
  let p0 := PortfolioHeader.readBytes (c.acctOrEmpty pfl).data
  let p1 := PortfolioHeader.readBytes (c'.acctOrEmpty pfl).data
  v1.totalShares = v0.totalShares - burn ∧
  (if isFull then
    c'.accts receipt = none ∧
    (c'.acctOrEmpty owner).lamports =
      (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports
  else
    r1.shares = r0.shares - burn ∧
    (c'.acctOrEmpty receipt).lamports = (c.acctOrEmpty receipt).lamports ∧
    c'.accts owner = c.accts owner) ∧
  d1.totalCapital = d0.totalCapital - pay ∧
  d1.vaultBalance = d0.vaultBalance - pay ∧
  p1.capital = p0.capital - pay ∧
  readSplAmount (c'.acctOrEmpty dexVault).data = readSplAmount (c.acctOrEmpty dexVault).data - pay ∧
  readSplAmount (c'.acctOrEmpty destTok).data = readSplAmount (c.acctOrEmpty destTok).data + pay ∧
  (∀ k, k ≠ vault → k ≠ receipt → k ≠ owner → k ≠ destTok →
    k ≠ dex → k ≠ pfl → k ≠ dexVault → c'.accts k = c.accts k)

/-- Observable post-state effects of a zero-payout (`pay = 0`) `WithdrawVault` (Op 3) on REAL
    `Percolator.PercolatorVault.dispatch` (ZERO CPI invoked!): vault shares debited, receipt
    either decremented with `owner` untouched (partial) or closed/reaped with lamport refund
    to `owner` (full burn), and every other account on chain bit-for-bit unchanged. -/
def WithdrawZeroEffects (c c' : Chain) (vault receipt owner : Pubkey)
    (burn : UInt64) (isFull : Bool) : Prop :=
  let v0 := readVault (c.acctOrEmpty vault).data
  let v1 := readVault (c'.acctOrEmpty vault).data
  let r0 := readReceipt (c.acctOrEmpty receipt).data
  let r1 := readReceipt (c'.acctOrEmpty receipt).data
  v1.totalShares = v0.totalShares - burn ∧
  (if isFull then
    c'.accts receipt = none ∧
    (c'.acctOrEmpty owner).lamports =
      (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports
  else
    r1.shares = r0.shares - burn ∧
    c'.accts owner = c.accts owner) ∧
  (∀ k, k ≠ vault → k ≠ receipt → k ≠ owner → c'.accts k = c.accts k)

/-- **Op 3 (`WithdrawVault`) Backward Safety & Queued-Exit Gate:**
    Under ANY CPI handler `cpiH`, any passing Op 3 on REAL `Percolator.PercolatorVault.dispatch`
    enforces:
    - `owner ∈ sg`, writable distinct `vault`/`receipt`/`owner`,
    - pinned `vault`/`receipt`/`dex`/`vaultPfl`/`percProg` and valid SPL/Token-2022 program,
    - `0 < burn ≤ receipt.shares ≤ vault.totalShares`, `vault.totalShares - burn ≥ DEAD_PV_SHARES`,
    - lockup elapsed (`c.slot ≥ lastDepositSlot + lockupSlots`),
    - queued-exit gate when `withdrawDelaySlots > 0`:
      `0 < pendingWithdrawShares ∧ burn ≤ pendingWithdrawShares ∧ withdrawUnlockSlot ≤ c.slot`,
    - and non-overflowing realized equity (`capital + totalLockedMm < 2 ^ 64`). -/
def WithdrawVaultSafetyAndExitGate : Prop :=
  ∀ c pid ms sg ix cpiH post,
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 3 →
    vaultDispatchWith c pid ms sg ix cpiH = .ok () post →
    ∃ vault receipt owner destTok dex vaultPfl vaultAuthPda mint dexVault tokProg percProg rest,
      ms = vault :: receipt :: owner :: destTok :: dex :: vaultPfl :: vaultAuthPda ::
        mint :: dexVault :: tokProg :: percProg :: rest ∧
      let burn := byteArrayReadU64 ix 1
      let v0 := readVault (c.acctOrEmpty vault.key).data
      let r0 := readReceipt (c.acctOrEmpty receipt.key).data
      let p0 := PortfolioHeader.readBytes (c.acctOrEmpty vaultPfl.key).data
      9 ≤ ix.size ∧
      owner.key ∈ sg ∧
      vault.isWritable = true ∧ receipt.isWritable = true ∧ owner.isWritable = true ∧
      vault.key ≠ receipt.key ∧ receipt.key ≠ owner.key ∧
      (c.acctOrEmpty vault.key).owner = pid ∧ v0.magic = MAGIC_PVAULT ∧
      (c.acctOrEmpty receipt.key).owner = pid ∧ r0.magic = MAGIC_PVREC ∧
      r0.vault = vault.key ∧ r0.owner = owner.key ∧
      vaultPfl.key = v0.vaultPortfolio ∧ percProg.key = v0.percProg ∧
      dex.key = readVaultDex (c.acctOrEmpty vault.key).data ∧
      (tokProg.key = splTokenProgId ∨ tokProg.key = splToken2022ProgId) ∧
      0 < burn ∧ burn ≤ r0.shares ∧ r0.shares ≤ v0.totalShares ∧
      DEAD_PV_SHARES ≤ v0.totalShares - burn ∧
      r0.lastDepositSlot.toNat + (readVaultLockup (c.acctOrEmpty vault.key).data).toNat ≤ c.slot.toNat ∧
      (v0.withdrawDelaySlots = 0 ∨
        (0 < r0.pendingWithdrawShares ∧ burn ≤ r0.pendingWithdrawShares ∧
          r0.withdrawUnlockSlot ≤ c.slot)) ∧
      p0.capital.toNat + p0.totalLockedMm.toNat < 2 ^ 64

/-- **Op 3 (`WithdrawVault`) Rejection of Unauthorized, Unmatured, or Invalid-Burn Calls:**
    Under ANY CPI handler `cpiH`, Op 3 aborts BEFORE CPI (`t.cpiTrace = []`) whenever
    `owner ∉ sg`, `burn == 0`, `burn > receipt.shares`, `vault.totalShares - burn < DEAD_PV_SHARES`,
    or (`withdrawDelaySlots > 0` and the receipt has no matured queued request covering `burn`). -/
def WithdrawVaultRejectsUnauthorizedOrUnmatured : Prop :=
  ∀ c pid vault receipt owner destTok dex vaultPfl vaultAuthPda mint dexVault tokProg percProg
      rest sg ix cpiH,
    let ms := vault :: receipt :: owner :: destTok :: dex :: vaultPfl :: vaultAuthPda ::
      mint :: dexVault :: tokProg :: percProg :: rest
    let v0 := readVault (c.acctOrEmpty vault.key).data
    let r0 := readReceipt (c.acctOrEmpty receipt.key).data
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 3 →
    (owner.key ∉ sg ∨
      (9 ≤ ix.size ∧
        (byteArrayReadU64 ix 1 = 0 ∨
          r0.shares < byteArrayReadU64 ix 1 ∨
          v0.totalShares - byteArrayReadU64 ix 1 < DEAD_PV_SHARES ∨
          (0 < v0.withdrawDelaySlots ∧
            (r0.pendingWithdrawShares = 0 ∨
              r0.pendingWithdrawShares < byteArrayReadU64 ix 1 ∨
              c.slot < r0.withdrawUnlockSlot))))) →
    (∃ e t, vaultDispatchWith c pid ms sg ix cpiH = .err e t ∧ t.cpiTrace = []) ∧
    vaultOk c pid ms sg ix = false ∧ (runVault c pid ms sg ix).accts = c.accts

/-! ### Promise 10 (`#248`): Full-Burn (pay>0 & pay=0), Partial Pay=0, Matured & Open-Leg Delayed Exits -/

/-- **Issue #248(a) & #248(b) — End-to-End Delayed Exit with Open Leg & Core `RefreshLeg` Crank:**
    On a concrete open-leg vault (`L.active = 1`, `L.side ≠ SIDE_FLAT`, `totalIm > 0`, live expo `-8`
    pinned Pyth V2 feed) with `withdrawDelaySlots > 0`:
    1. Op 5 (`RequestWithdrawVault`) succeeds at `slot0`, queuing `reqShares` with
       `unlockSlot = slot0 + delay > slot0`.
    2. After advancing the slot to `slot1 = slot0 + delay` (updating ONLY the market oracle at
       `slot1`, leaving every non-market account unchanged),
    3. REAL Core `Op 10 RefreshLeg` (`Percolator.Core.dispatch`) refreshes `L0.lastRefreshSlot := slot1`
       while preserving legs `1..7` and every account outside `{dex, mkt, pfl}`.
    4. REAL `Percolator.PercolatorVault.dispatch` Op 3 (`WithdrawVault`), linked directly to REAL
       `Percolator.Core.dispatch` + classic SPL Token (`coreSplCpiHandler`), settles the matured
       queued exit (`Or.inr` branch: `0 < pending`, `burn ≤ pending`, `unlockSlot ≤ slot1`) with
       `pay > 0`, satisfying `WithdrawPayEffects`. -/
def DelayedExitOpenLegWithRefreshNV : Prop :=
  ∃ c0 c1 c2 pid corePid vault receipt owner destTok dex pfl auth mint dexVault tokProg
      mkt ammCtx feed reqShares burn pay,
    let reqMs := requestWithdrawMetas vault receipt owner pfl corePid [mkt]
    let reqIx := requestWithdrawIx reqShares
    let refMs := coreRefreshLegMetas dex mkt pfl
    let wMs := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      tokProg corePid [mkt, ammCtx, feed]
    let wIx := withdrawVaultIx burn
    let v0 := readVault (c0.acctOrEmpty vault).data
    let L0 := readLegAt (c0.acctOrEmpty pfl).data 0
    -- Open leg & nonzero withdrawal delay
    0 < v0.withdrawDelaySlots ∧
    L0.active ≠ 0 ∧ L0.side ≠ SIDE_FLAT ∧ 0 < L0.rawBasis ∧
    0 < (PortfolioHeader.readBytes (c0.acctOrEmpty pfl).data).totalIm ∧
    -- Step 1: Op 5 RequestWithdrawVault at slot0
    vaultOk c0 pid reqMs [owner] reqIx = true ∧
    let cReq := runVault c0 pid reqMs [owner] reqIx
    (readReceipt (cReq.acctOrEmpty receipt).data).pendingWithdrawShares = reqShares ∧
    (readReceipt (cReq.acctOrEmpty receipt).data).withdrawUnlockSlot = c0.slot + v0.withdrawDelaySlots ∧
    -- Step 2: Slot advances to unlockSlot (updating only market oracle), all other accounts unchanged
    c1.slot = c0.slot + v0.withdrawDelaySlots ∧
    c0.slot < c1.slot ∧
    (∀ k, k ≠ mkt → c1.accts k = cReq.accts k) ∧
    -- Step 3: REAL Core Op 10 RefreshLeg at c1.slot refreshes L0.lastRefreshSlot := c1.slot,
    --         preserving legs 1..7 and every account outside {dex, mkt, pfl}
    coreOk c1 corePid refMs [] coreRefreshLegIx = true ∧
    c2 = runCore c1 corePid refMs [] coreRefreshLegIx ∧
    (readLegAt (c2.acctOrEmpty pfl).data 0).lastRefreshSlot = c1.slot ∧
    (∀ j, 1 ≤ j → j < MAX_LEGS.toNat →
      readLegAt (c2.acctOrEmpty pfl).data j = readLegAt (c1.acctOrEmpty pfl).data j) ∧
    (∀ k, k ≠ dex → k ≠ mkt → k ≠ pfl → c2.accts k = c1.accts k) ∧
    -- Step 4: REAL Op 3 WithdrawVault linked to REAL Core.dispatch + SPL Token settles with pay > 0
    0 < pay ∧
    vaultCoreSplOk c2 pid corePid wMs [owner] wIx = true ∧
    WithdrawPayEffects c2 (runVaultCoreSpl c2 pid corePid wMs [owner] wIx)
      vault receipt owner destTok dex pfl dexVault burn pay false

/-- **Issue #248(b) — Matured Queued Exit (`delay > 0`, `Or.inr` branch) on Flat Vault NV:**
    Instantiates Op 5 (`RequestWithdrawVault`, `delay > 0`) -> slot advance -> matured `Or.inr`
    Op 3 (`WithdrawVault`) settling `pay > 0` on REAL `PercolatorVault.dispatch` linked directly
    to REAL `Percolator.Core.dispatch` + classic SPL Token (`coreSplCpiHandler`). -/
def MaturedQueuedExitFlatNV : Prop :=
  ∃ c0 c1 pid corePid vault receipt owner destTok dex pfl auth mint dexVault tokProg
      reqShares burn pay,
    let reqMs := requestWithdrawMetas vault receipt owner pfl corePid
    let reqIx := requestWithdrawIx reqShares
    let wMs := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      tokProg corePid
    let wIx := withdrawVaultIx burn
    let v0 := readVault (c0.acctOrEmpty vault).data
    0 < v0.withdrawDelaySlots ∧
    vaultOk c0 pid reqMs [owner] reqIx = true ∧
    let cReq := runVault c0 pid reqMs [owner] reqIx
    c1 = { cReq with slot := c0.slot + v0.withdrawDelaySlots } ∧
    c0.slot < c1.slot ∧
    0 < (readReceipt (c1.acctOrEmpty receipt).data).pendingWithdrawShares ∧
    (readReceipt (c1.acctOrEmpty receipt).data).withdrawUnlockSlot ≤ c1.slot ∧
    0 < pay ∧
    vaultCoreSplOk c1 pid corePid wMs [owner] wIx = true ∧
    WithdrawPayEffects c1 (runVaultCoreSpl c1 pid corePid wMs [owner] wIx)
      vault receipt owner destTok dex pfl dexVault burn pay false

/-- **Issue #248(b) — Full-Burn Positive-Payout Settlement (`burn = shares`, `pay > 0`) NV:**
    Instantiates full-burn Op 3 (`burn = receipt.shares`, `pay > 0`) on REAL
    `PercolatorVault.dispatch` linked directly to REAL `Percolator.Core.dispatch` + classic SPL
    Token (`coreSplCpiHandler`): closes & reaps `receipt`, refunds rent to `owner`, debits
    vault/Core/dexVault, credits `destTok`, and preserves all non-target accounts. -/
def WithdrawVaultFullBurnPayPosNV : Prop :=
  ∃ c pid corePid vault receipt owner destTok dex pfl auth mint dexVault tokProg burn pay,
    let wMs := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      tokProg corePid
    let wIx := withdrawVaultIx burn
    burn = (readReceipt (c.acctOrEmpty receipt).data).shares ∧
    0 < burn ∧ 0 < pay ∧
    0 < (c.acctOrEmpty receipt).lamports ∧
    vaultCoreSplOk c pid corePid wMs [owner] wIx = true ∧
    WithdrawPayEffects c (runVaultCoreSpl c pid corePid wMs [owner] wIx)
      vault receipt owner destTok dex pfl dexVault burn pay true

/-- **Issue #248(b) — Full-Burn Zero-Payout Settlement (`burn = shares`, `pay = 0`) NV:**
    Instantiates full-burn Op 3 (`burn = receipt.shares`, `pay = 0`) directly on REAL
    `PercolatorVault.dispatch` with empty CPI trace (`post.cpiTrace = []`): closes & reaps
    `receipt`, refunds rent to `owner`, debits `vault.totalShares`, and leaves all other
    accounts untouched. -/
def WithdrawVaultFullBurnPayZeroNV : Prop :=
  ∃ c pid corePid vault receipt owner destTok dex pfl auth mint dexVault tokProg burn post,
    let wMs := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      tokProg corePid
    let wIx := withdrawVaultIx burn
    burn = (readReceipt (c.acctOrEmpty receipt).data).shares ∧
    0 < burn ∧
    0 < (c.acctOrEmpty receipt).lamports ∧
    Percolator.PercolatorVault.dispatch ACC_MEM_LO (serializeTx c wMs [owner] wIx pid) = .ok () post ∧
    post.cpiTrace = [] ∧
    vaultOk c pid wMs [owner] wIx = true ∧
    WithdrawZeroEffects c (runVault c pid wMs [owner] wIx) vault receipt owner burn true

/-- **Issue #248(b) — Partial-Burn Zero-Payout Settlement (`burn < shares`, `pay = 0`) NV:**
    Instantiates partial-burn Op 3 (`0 < burn < receipt.shares`, `pay = 0`) directly on REAL
    `PercolatorVault.dispatch` with empty CPI trace (`post.cpiTrace = []`): debits shares
    cleanly while preserving `owner` and every non-target account. -/
def WithdrawVaultPartialPayZeroNV : Prop :=
  ∃ c pid corePid vault receipt owner destTok dex pfl auth mint dexVault tokProg burn post,
    let wMs := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      tokProg corePid
    let wIx := withdrawVaultIx burn
    0 < burn ∧ burn < (readReceipt (c.acctOrEmpty receipt).data).shares ∧
    Percolator.PercolatorVault.dispatch ACC_MEM_LO (serializeTx c wMs [owner] wIx pid) = .ok () post ∧
    post.cpiTrace = [] ∧
    vaultOk c pid wMs [owner] wIx = true ∧
    WithdrawZeroEffects c (runVault c pid wMs [owner] wIx) vault receipt owner burn false

/-! ### Promise 11: `SettleMaturedWithdrawVault` Permissionless Guard & Recipient Pinning (Op 9) -/

/-- Pre-CPI isolation, maturity, and recipient-pinning invariant enforced by Op 9
    (`SettleMaturedWithdrawVault`, Issue #194):
    - NO signer required (`owner` does NOT sign — permissionless settlement crank),
    - `vault`, `receipt`, `owner` writable with `receipt ≠ owner`,
    - valid SPL/Token-2022 program and pinned `vault`/`receipt`/`dex`/`percProg`,
    - `destTok` is an initialized SPL/Token-2022 account pinned to `receipt.owner` (never
      redirected to caller!) and to `dex.quoteMint`,
    - lockup elapsed (`lastDepositSlot + lockupSlots ≤ c.slot`),
    - `0 < receipt.pendingWithdrawShares`, `receipt.withdrawUnlockSlot ≤ c.slot` (matured!),
    - `receipt.pendingWithdrawShares ≤ vault.totalPendingShares`,
    - and `vaultPfl` has exact `PflOff.size`. -/
def SettleMaturedChecks (c : Chain) (pid : Pubkey)
    (vault receipt owner destTok dex vaultPfl tokProg percProg : TxAccMeta) : Prop :=
  let vA := c.acctOrEmpty vault.key
  let rA := c.acctOrEmpty receipt.key
  let dtA := c.acctOrEmpty destTok.key
  let dA := c.acctOrEmpty dex.key
  let v := readVault vA.data
  let r := readReceipt rA.data
  let d := Dex.readBytes dA.data
  vault.isWritable = true ∧ receipt.isWritable = true ∧ owner.isWritable = true ∧
  receipt.key ≠ owner.key ∧
  vA.owner = pid ∧ UInt64.ofNat vA.data.size = PvOff.size ∧ v.magic = MAGIC_PVAULT ∧
  percProg.key = v.percProg ∧ dex.key = readVaultDex vA.data ∧
  (tokProg.key = splTokenProgId ∨ tokProg.key = splToken2022ProgId) ∧
  rA.owner = pid ∧ UInt64.ofNat rA.data.size = PvRecOff.size ∧
  r.magic = MAGIC_PVREC ∧ r.vault = vault.key ∧ r.owner = owner.key ∧
  (dtA.owner = splTokenProgId ∨ dtA.owner = splToken2022ProgId) ∧
  165 ≤ dtA.data.size ∧ readSplState dtA.data = 1 ∧
  readSplOwner dtA.data = r.owner ∧
  UInt64.ofNat dA.data.size = DexOff.size ∧
  readSplMint dtA.data = d.quoteMint ∧
  r.lastDepositSlot.toNat + (readVaultLockup vA.data).toNat ≤ c.slot.toNat ∧
  0 < r.pendingWithdrawShares ∧
  r.withdrawUnlockSlot ≤ c.slot ∧
  r.pendingWithdrawShares ≤ v.totalPendingShares ∧
  UInt64.ofNat (c.acctOrEmpty vaultPfl.key).data.size = PflOff.size

/-- Any passing Op 9 (`SettleMaturedWithdrawVault`) on REAL `Percolator.PercolatorVault.dispatch`
    under ANY CPI handler `cpiH` satisfied `SettleMaturedChecks`. -/
def SettleMaturedWithdrawGuard : Prop :=
  ∀ c pid ms sg ix cpiH post,
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 9 →
    vaultDispatchWith c pid ms sg ix cpiH = .ok () post →
    ∃ vault receipt owner destTok dex vaultPfl vaultAuthPda mint dexVault tokProg percProg rest,
      ms = vault :: receipt :: owner :: destTok :: dex :: vaultPfl :: vaultAuthPda ::
        mint :: dexVault :: tokProg :: percProg :: rest ∧
      SettleMaturedChecks c pid vault receipt owner destTok dex vaultPfl tokProg percProg

/-- Under ANY CPI handler `cpiH`, Op 9 (`SettleMaturedWithdrawVault`) rejects BEFORE CPI whenever
    there is no pending withdrawal (`pendingWithdrawShares = 0`), the withdrawal timer has not
    matured (`c.slot < withdrawUnlockSlot`), or `destTok` is not owned by `receipt.owner`. -/
def SettleMaturedWithdrawRejectsPrematureOrSpoofed : Prop :=
  ∀ c pid vault receipt owner destTok dex vaultPfl vaultAuthPda mint dexVault tokProg percProg
      rest sg ix cpiH,
    let ms := vault :: receipt :: owner :: destTok :: dex :: vaultPfl :: vaultAuthPda ::
      mint :: dexVault :: tokProg :: percProg :: rest
    let r0 := readReceipt (c.acctOrEmpty receipt.key).data
    let dt0 := (c.acctOrEmpty destTok.key).data
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 9 →
    (r0.pendingWithdrawShares = 0 ∨
      c.slot < r0.withdrawUnlockSlot ∨
      readSplOwner dt0 ≠ r0.owner) →
    (∃ e t, vaultDispatchWith c pid ms sg ix cpiH = .err e t ∧ t.cpiTrace = []) ∧
    vaultOk c pid ms sg ix = false ∧ (runVault c pid ms sg ix).accts = c.accts

/-! ### Promise 12: `DepositVault` Auth, Caps, Non-Dilutive Minting & Rejection (Op 2) -/

/-- Any passing Op 2 (`DepositVault`) on REAL `Percolator.PercolatorVault.dispatch` under ANY
    CPI handler `cpiH` enforces:
    - `(ix.size = 9 ∨ 17 ≤ ix.size)` and `0 < amount`,
    - `depositor ∈ sg`, `vault` & `receipt` writable, pinned `vault`/`dex`/`percProg`,
    - valid SPL/Token-2022 program,
    - `receipt` owned by `pid` with exact `PvRecOff.size`,
    - fresh receipt requires `receipt ∈ sg`, existing receipt is pinned to `(vault, depositor)`. -/
def DepositVaultSafetyAndAuth : Prop :=
  ∀ c pid ms sg ix cpiH post,
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 2 →
    vaultDispatchWith c pid ms sg ix cpiH = .ok () post →
    ∃ vault receipt depositor depTok dex vaultPfl mint dexVault tokProg percProg rest,
      ms = vault :: receipt :: depositor :: depTok :: dex :: vaultPfl :: mint :: dexVault ::
        tokProg :: percProg :: rest ∧
      let amount := byteArrayReadU64 ix 1
      let v0 := readVault (c.acctOrEmpty vault.key).data
      let r0 := readReceipt (c.acctOrEmpty receipt.key).data
      (ix.size = 9 ∨ 17 ≤ ix.size) ∧
      depositor.key ∈ sg ∧
      vault.isWritable = true ∧ receipt.isWritable = true ∧
      (c.acctOrEmpty vault.key).owner = pid ∧ v0.magic = MAGIC_PVAULT ∧
      percProg.key = v0.percProg ∧
      dex.key = readVaultDex (c.acctOrEmpty vault.key).data ∧
      (tokProg.key = splTokenProgId ∨ tokProg.key = splToken2022ProgId) ∧
      (c.acctOrEmpty receipt.key).owner = pid ∧
      UInt64.ofNat (c.acctOrEmpty receipt.key).data.size = PvRecOff.size ∧
      ((r0.magic = 0 ∧ receipt.key ∈ sg) ∨
        (r0.magic = MAGIC_PVREC ∧ r0.vault = vault.key ∧ r0.owner = depositor.key)) ∧
      0 < amount

/-- Under ANY CPI handler `cpiH`, Op 2 (`DepositVault`) rejects BEFORE CPI whenever
    `depositor ∉ sg`, `amount == 0`, or a fresh receipt (`magic == 0`) is unsigned. -/
def DepositVaultRejectsUnsignedOrZero : Prop :=
  ∀ c pid vault receipt depositor depTok dex vaultPfl mint dexVault tokProg percProg
      rest sg ix cpiH,
    let ms := vault :: receipt :: depositor :: depTok :: dex :: vaultPfl :: mint :: dexVault ::
      tokProg :: percProg :: rest
    let r0 := readReceipt (c.acctOrEmpty receipt.key).data
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 2 →
    (depositor.key ∉ sg ∨
      ((ix.size = 9 ∨ 17 ≤ ix.size) ∧ byteArrayReadU64 ix 1 = 0) ∨
      (r0.magic = 0 ∧ receipt.key ∉ sg)) →
    (∃ e, vaultDispatchWith c pid ms sg ix cpiH =
      .err e { serializeTx c ms sg ix pid with cpiHandler := cpiH }) ∧
    vaultOk c pid ms sg ix = false ∧ (runVault c pid ms sg ix).accts = c.accts

/-! ### Paired Concrete Outer-Existential (`∃`) Non-Vacuity Witnesses (Ops 2, 3, 9) -/

def WithdrawVaultSafetyAndExitGateNV : Prop :=
  ∃ c pid vault receipt owner destTok dex pfl auth mint dexVault tokProg corePid
      mkt ammCtx feed burn cpiH post,
    let ms := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      tokProg corePid [mkt, ammCtx, feed]
    let ix := withdrawVaultIx burn
    LocalTxSetup c ms [owner] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 3 ∧ 0 < burn ∧
    vaultDispatchWith c pid ms [owner] ix cpiH = .ok () post

def WithdrawVaultRejectsUnauthorizedOrUnmaturedNV : Prop :=
  ∃ c pid vault receipt owner destTok dex pfl auth mint dexVault tokProg corePid burn cpiH e t post,
    let ms := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      tokProg corePid
    let ix := withdrawVaultIx burn
    LocalTxSetup c ms [] ix pid ∧ LocalTxSetup c ms [owner] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 3 ∧ 0 < burn ∧
    vaultDispatchWith c pid ms [] ix cpiH = .err e t ∧ t.cpiTrace = [] ∧
    vaultOk c pid ms [] ix = false ∧ (runVault c pid ms [] ix).accts = c.accts ∧
    vaultDispatchWith c pid ms [owner] ix cpiH = .ok () post

def SettleMaturedWithdrawGuardNV : Prop :=
  ∃ c pid vault receipt owner destTok dex pfl auth mint dexVault tokProg corePid cpiH post,
    let ms := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      tokProg corePid
    let ix := settleMaturedIx
    LocalTxSetup c ms [] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 9 ∧
    0 < (readReceipt (c.acctOrEmpty receipt).data).pendingWithdrawShares ∧
    (readReceipt (c.acctOrEmpty receipt).data).withdrawUnlockSlot ≤ c.slot ∧
    readSplOwner (c.acctOrEmpty destTok).data = (readReceipt (c.acctOrEmpty receipt).data).owner ∧
    vaultDispatchWith c pid ms [] ix cpiH = .ok () post

def SettleMaturedWithdrawRejectsPrematureOrSpoofedNV : Prop :=
  ∃ cBad cGood pid vault receipt owner destTok dex pfl auth mint dexVault tokProg corePid
      cpiH e t post,
    let ms := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      tokProg corePid
    let ix := settleMaturedIx
    LocalTxSetup cBad ms [] ix pid ∧ LocalTxSetup cGood ms [] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 9 ∧
    cBad.slot < (readReceipt (cBad.acctOrEmpty receipt).data).withdrawUnlockSlot ∧
    (readReceipt (cGood.acctOrEmpty receipt).data).withdrawUnlockSlot ≤ cGood.slot ∧
    vaultDispatchWith cBad pid ms [] ix cpiH = .err e t ∧ t.cpiTrace = [] ∧
    vaultOk cBad pid ms [] ix = false ∧ (runVault cBad pid ms [] ix).accts = cBad.accts ∧
    vaultDispatchWith cGood pid ms [] ix cpiH = .ok () post

def DepositVaultSafetyAndAuthNV : Prop :=
  ∃ c pid vault receipt depositor depTok dex pfl mint dexVault tokProg corePid amount cpiH post,
    let ms := depositVaultMetas vault receipt depositor depTok dex pfl mint dexVault tokProg corePid
    let ix := depositVaultIx amount
    LocalTxSetup c ms [depositor] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧ 0 < amount ∧
    vaultDispatchWith c pid ms [depositor] ix cpiH = .ok () post

def DepositVaultRejectsUnsignedOrZeroNV : Prop :=
  ∃ c pid vault receipt depositor depTok dex pfl mint dexVault tokProg corePid amount cpiH e post,
    let ms := depositVaultMetas vault receipt depositor depTok dex pfl mint dexVault tokProg corePid
    let ix := depositVaultIx amount
    LocalTxSetup c ms [] ix pid ∧ LocalTxSetup c ms [depositor] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧ 0 < amount ∧
    vaultDispatchWith c pid ms [] ix cpiH =
      .err e { serializeTx c ms [] ix pid with cpiHandler := cpiH } ∧
    vaultOk c pid ms [] ix = false ∧ (runVault c pid ms [] ix).accts = c.accts ∧
    vaultDispatchWith c pid ms [depositor] ix cpiH = .ok () post

/-! ### Half 2a Bundle (Ops 2, 3, 9 + Complete `#248` Closure) -/

def VaultCpi2aPromises : Prop :=
  WithdrawVaultSafetyAndExitGate ∧ WithdrawVaultRejectsUnauthorizedOrUnmatured ∧
  SettleMaturedWithdrawGuard ∧ SettleMaturedWithdrawRejectsPrematureOrSpoofed ∧
  DepositVaultSafetyAndAuth ∧ DepositVaultRejectsUnsignedOrZero ∧
  WithdrawVaultSafetyAndExitGateNV ∧ WithdrawVaultRejectsUnauthorizedOrUnmaturedNV ∧
  SettleMaturedWithdrawGuardNV ∧ SettleMaturedWithdrawRejectsPrematureOrSpoofedNV ∧
  DepositVaultSafetyAndAuthNV ∧ DepositVaultRejectsUnsignedOrZeroNV ∧
  DelayedExitOpenLegWithRefreshNV ∧ MaturedQueuedExitFlatNV ∧
  WithdrawVaultFullBurnPayPosNV ∧ WithdrawVaultFullBurnPayZeroNV ∧
  WithdrawVaultPartialPayZeroNV

end Percolator.Vault.Audit
