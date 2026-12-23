import Percolator.InsuranceModule
import Percolator.Layout
import LeanSVM.Svm.Decl

/-!
# Percolator.Insurance.Audit.Insurance

User-facing audit promises directly over the REAL compiled `Percolator.InsuranceModule.dispatch`
(`executeChainTxn c pid Percolator.InsuranceModule.dispatch ms sg ix`), plus one concrete
outer-existential (`∃`) non-vacuity witness per promise.

Half 1 covers two instructions of `InsuranceModule` that do not call Core:
- Op 0 (`InitPool`): one-shot PDA creation binding an `InsPool` (insurance or buffer) to a Core
  `Market` and `Dex`.
- Op 3 (`CloseReceipt`): permanent zeroing and rent reclaim of an empty (`shares = 0`) `InsReceipt`.

## Named Trust Assumptions
- **`ClockSysvar`:** The Solana runtime Clock sysvar supplies the current chain slot `c.slot`.
- **`SystemProgram`:** `defaultCpiHandler` models Solana's built-in SystemProgram (`Transfer`,
  `Allocate`, `Assign`) and off-curve PDA signer derivation for `InitPool`.
-/
namespace Percolator.Insurance.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.InsuranceModule

/-! ### Real Deployed Dispatcher Wrappers -/

abbrev runIns (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : Chain :=
  executeChainTxn c pid Percolator.InsuranceModule.dispatch ms sg ix

abbrev insOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : Bool :=
  Contract.succeeded (Percolator.InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid))

abbrev InsLive (c : Chain) (ms : List TxAccMeta) : Prop :=
  ∀ k, metaIsWritable ms k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0

/-! ### Typed Account Views (`InsPool` 168 B, `InsReceipt` 136 B) -/

/-- Typed read/write view of `InsPool` (`InsPoolOff`, 168 bytes). -/
svm_struct InsPoolView where
  | magic : u32 @ 0
  | bump : u8 @ 4
  | kind : u8 @ 5
  | cooldown : u64 @ 8
  | totalShares : u64 @ 16
  | core : pubkey @ 24
  | dex : pubkey @ 56
  | market : pubkey @ 88
  | quoteMint : pubkey @ 120
  | delay : u64 @ 152
  | marketId : u64 @ 160

/-- Typed read/write view of `InsReceipt` (`InsRecOff`, 136 bytes). -/
svm_struct InsReceiptView where
  | magic : u32 @ 0
  | shares : u64 @ 8
  | pool : pubkey @ 16
  | owner : pubkey @ 48
  | depositSlot : u64 @ 80
  | pending : u64 @ 88
  | unlock : u64 @ 96
  | startSlot : u64 @ 104
  | requestSlot : u64 @ 112
  | exitCap : u64 @ 120
  | minShares : u64 @ 128

/-! ### Pure Canonical Layout & Pricing Helpers -/

def floorMulDivNat (a b d : Nat) : Nat :=
  if d = 0 then 0 else (a * b) / d

/-- Exact PDA seed bytes for `InsPool` (4-seed when `delay = 0`, 5-seed when `delay > 0`). -/
def insPoolSeedBytes (poolKind : UInt8) (mktKey : Pubkey) (cooldown delay : UInt64) (bump : UInt8) : List UInt8 :=
  u64ToLeBytes (poolTag poolKind) ++ pubkeyToBytes mktKey ++ u64ToLeBytes cooldown ++
    (if delay = 0 then [] else u64ToLeBytes delay) ++ [bump]

/-- Live-market check for `RequestWithdraw`: owner, size, magic, and bound `marketId` must match. -/
def insMktMatchesPool (c : Chain) (poolKey mktKey : Pubkey) : Bool :=
  let p := InsPoolView.readBytes (c.acctOrEmpty poolKey).data
  let m := Market.readBytes (c.acctOrEmpty mktKey).data
  decide ((c.acctOrEmpty mktKey).owner = p.core) &&
  decide (Market.size.toNat ≤ (c.acctOrEmpty mktKey).data.size) &&
  m.magic == MAGIC_MARKET && m.marketId == p.marketId

/-- Live NAV used to cap a queued withdrawal: saturating `I + F` for insurance (`kind = 0`),
    `B` for buffer (`kind ≠ 0`), and `0` if the market is closed or reincarnated. -/
def insPoolNav (c : Chain) (poolKey mktKey : Pubkey) : UInt64 :=
  if insMktMatchesPool c poolKey mktKey then
    let p := InsPoolView.readBytes (c.acctOrEmpty poolKey).data
    let m := Market.readBytes (c.acctOrEmpty mktKey).data
    if p.kind == 0 then InsuranceModule.satAdd64 m.insurance m.insFronted else m.buffer
  else 0

/-- Expected post-`RequestWithdraw` receipt record at slot `c.slot`. -/
def requestedReceipt (c : Chain) (poolKey mktKey : Pubkey) (reqShares : UInt64)
    (r : InsReceiptView) : InsReceiptView :=
  let p := InsPoolView.readBytes (c.acctOrEmpty poolKey).data
  let nav := insPoolNav c poolKey mktKey
  { r with
    pending := reqShares
    requestSlot := c.slot
    unlock := c.slot + p.delay
    exitCap := UInt64.ofNat (floorMulDivNat reqShares.toNat nav.toNat p.totalShares.toNat) }

/-- Expected post-`CancelWithdraw` receipt record at slot `c.slot`. -/
def cancelledReceipt (slot : UInt64) (r : InsReceiptView) : InsReceiptView :=
  { r with pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := slot }

/-! ### Canonical Account Meta & Instruction Builders -/

def initPoolMetas (pool payer mkt dex quoteMint percProg : Pubkey) : List TxAccMeta :=
  [⟨pool, true⟩, ⟨payer, true⟩, ⟨mkt, false⟩, ⟨dex, false⟩,
   ⟨quoteMint, false⟩, ⟨percProg, false⟩, ⟨Pubkey.zero, false⟩]

def initPoolIx (bump : UInt8) (cooldown rent delay : UInt64) (poolKind : UInt8 := 0) : ByteArray :=
  ⟨⟨[0, bump] ++ u64ToLeBytes cooldown ++ u64ToLeBytes rent ++ u64ToLeBytes delay ++ [poolKind]⟩⟩

def closeReceiptMetas (receipt owner : Pubkey) : List TxAccMeta :=
  [⟨receipt, true⟩, ⟨owner, true⟩]

def closeReceiptIx : ByteArray := ⟨#[3]⟩

def requestWithdrawMetas (pool receipt owner mkt : Pubkey) : List TxAccMeta :=
  [⟨pool, false⟩, ⟨receipt, true⟩, ⟨owner, false⟩, ⟨mkt, false⟩]

def requestWithdrawIx (reqShares : UInt64) : ByteArray :=
  ⟨⟨[4] ++ u64ToLeBytes reqShares⟩⟩

def cancelWithdrawMetas (receipt owner : Pubkey) : List TxAccMeta :=
  [⟨receipt, true⟩, ⟨owner, false⟩]

def cancelWithdrawIx : ByteArray := ⟨#[5]⟩

/-! ### Op 0 (`InitPool`): Positive & Negative Promises -/

/-- Any passing Op 0 (`InitPool`) on REAL `Percolator.InsuranceModule.dispatch` enforces:
    1. `payer` signed, `pool` did NOT sign, `sysProg = SystemProgram`, and `pool` was uncreated
       (`owner = SystemProgram`, `data.size = 0`).
    2. Parameter bounds: `poolKind ≤ 1`, `cooldown ≤ MAX_COOLDOWN_SLOTS`,
       `delay ≤ MAX_WITHDRAW_DELAY_SLOTS`, and `2_060_160 ≤ rent`.
    3. `mkt` is a genuine `percProg`-owned `Market` with `m0.dex = dex.key` and
       `m0.insuranceAuth = pool.key` (or `m0.bufferAuth = pool.key` for `poolKind = 1`), and
       `dex` is a genuine `percProg`-owned `Dex` with `d0.quoteMint = quoteMint.key`.
    4. `pool.key` is the exact PDA derived from `insPoolSeedBytes poolKind mkt.key cooldown delay bump`
       under `pid`.
    5. Post-state commits `pool` as `pid`-owned, 168-byte, funded (`rent ≤ p'.lamports`), initialized
       to exact `InsPoolView` fields with `totalShares = 0` and `marketId = m0.marketId`, leaving all
       other accounts (`k ≠ pool.key ∧ k ≠ payer.key`) untouched. -/
def InitPoolCreatesBoundPool : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → InsLive c ms →
    0 < ix.size → byteArrayRead ix 0 = 0 →
    insOk c pid ms sg ix = true →
    ∃ pool payer mkt dex quoteMint percProg sysProg rest p',
      ms = pool :: payer :: mkt :: dex :: quoteMint :: percProg :: sysProg :: rest ∧
      18 ≤ ix.size ∧
      let bump := byteArrayRead ix 1
      let cooldown := byteArrayReadU64 ix 2
      let rent := byteArrayReadU64 ix 10
      let delay := if 26 ≤ ix.size then byteArrayReadU64 ix 18 else 0
      let poolKind := if 27 ≤ ix.size then byteArrayRead ix 26 else 0
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      payer.key ∈ sg ∧ pool.key ∉ sg ∧ sysProg.key = Pubkey.zero ∧
      poolKind ≤ 1 ∧ cooldown ≤ MAX_COOLDOWN_SLOTS ∧
      delay ≤ MAX_WITHDRAW_DELAY_SLOTS ∧ 2_060_160 ≤ rent ∧
      (c.acctOrEmpty pool.key).owner = Pubkey.zero ∧
      (c.acctOrEmpty pool.key).data.size = 0 ∧
      (c.acctOrEmpty mkt.key).owner = percProg.key ∧
      Market.size.toNat ≤ (c.acctOrEmpty mkt.key).data.size ∧
      m0.magic = MAGIC_MARKET ∧ m0.dex = dex.key ∧
      (if poolKind = 0 then m0.insuranceAuth else m0.bufferAuth) = pool.key ∧
      (c.acctOrEmpty dex.key).owner = percProg.key ∧
      Dex.size.toNat ≤ (c.acctOrEmpty dex.key).data.size ∧
      d0.magic = MAGIC_DEX ∧ d0.quoteMint = quoteMint.key ∧
      pdaDerive (insPoolSeedBytes poolKind mkt.key cooldown delay bump) (pubkeyToBytes pid) =
        pubkeyToBytes pool.key ∧
      (runIns c pid ms sg ix).accts pool.key = some p' ∧
      p'.owner = pid ∧ p'.data.size = InsPoolOff.size.toNat ∧ rent ≤ p'.lamports ∧
      InsPoolView.readBytes p'.data =
        { magic := MAGIC_INS_POOL
          bump := bump
          kind := poolKind
          cooldown := cooldown
          totalShares := 0
          core := percProg.key
          dex := dex.key
          market := mkt.key
          quoteMint := quoteMint.key
          delay := delay
          marketId := m0.marketId } ∧
      (∀ k, k ≠ pool.key → k ≠ payer.key → (runIns c pid ms sg ix).accts k = c.accts k)

/-- Op 0 (`InitPool`) rejects and rolls back whenever `payer` did not sign, `pool` signed,
    `pool` is already initialized/non-empty, or `rent < 2_060_160` / `cooldown > MAX_COOLDOWN_SLOTS`. -/
def InitPoolRejectsBadSetup : Prop :=
  ∀ c pid pool payer mkt dex quoteMint percProg sysProg rest sg ix,
    let ms := pool :: payer :: mkt :: dex :: quoteMint :: percProg :: sysProg :: rest
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 0 →
    (payer.key ∉ sg ∨ pool.key ∈ sg ∨
      (c.acctOrEmpty pool.key).owner ≠ Pubkey.zero ∨
      (c.acctOrEmpty pool.key).data.size ≠ 0 ∨
      (18 ≤ ix.size ∧ (byteArrayReadU64 ix 10 < 2_060_160 ∨ MAX_COOLDOWN_SLOTS < byteArrayReadU64 ix 2))) →
    insOk c pid ms sg ix = false ∧ (runIns c pid ms sg ix).accts = c.accts

/-! ### Op 3 (`CloseReceipt`): Positive & Negative Promises -/

/-- Op 3 (`CloseReceipt`) on REAL `Percolator.InsuranceModule.dispatch`:
    - Forward: any owner-signed call on an empty (`shares = 0`), `pid`-owned `InsReceipt` succeeds,
      reaps `receipt` to `none`, refunds `receipt.lamports` to `owner`, and preserves all other accounts.
    - Backward: any passing Op 3 required `receipt ≠ owner`, `owner ∈ sg`, `r0.magic = MAGIC_INS_RECPT`,
      `r0.owner = owner`, `r0.shares = 0`, reaps `receipt` to `none`, credits `owner` with
      `receipt.lamports`, and preserves all other accounts. -/
def CloseReceiptReapsEmptyAndRefundsRent : Prop :=
  (∀ c pid receiptKey ownerKey ix rec,
    let ms := closeReceiptMetas receiptKey ownerKey
    LocalTxSetup c ms [ownerKey] ix pid → InsLive c ms → 0 < ix.size → byteArrayRead ix 0 = 3 →
    c.accts receiptKey = some rec → rec.owner = pid → rec.data.size = InsRecOff.size.toNat →
    (InsReceiptView.readBytes rec.data).magic = MAGIC_INS_RECPT →
    (InsReceiptView.readBytes rec.data).owner = ownerKey →
    (InsReceiptView.readBytes rec.data).shares = 0 →
    (c.acctOrEmpty ownerKey).lamports.toNat + rec.lamports.toNat < 2 ^ 64 →
    (c.acctOrEmpty ownerKey).lamports + rec.lamports ≠ 0 →
    insOk c pid ms [ownerKey] ix = true ∧
    (runIns c pid ms [ownerKey] ix).accts receiptKey = none ∧
    (runIns c pid ms [ownerKey] ix).accts ownerKey =
      some { c.acctOrEmpty ownerKey with
        lamports := (c.acctOrEmpty ownerKey).lamports + rec.lamports } ∧
    (∀ k, k ≠ receiptKey → k ≠ ownerKey → (runIns c pid ms [ownerKey] ix).accts k = c.accts k)) ∧
  (∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → InsLive c ms →
    0 < ix.size → byteArrayRead ix 0 = 3 →
    insOk c pid ms sg ix = true →
    ∃ receipt owner rest,
      ms = receipt :: owner :: rest ∧
      let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data
      receipt.key ≠ owner.key ∧ owner.key ∈ sg ∧
      (c.acctOrEmpty receipt.key).owner = pid ∧
      (c.acctOrEmpty receipt.key).data.size = InsRecOff.size.toNat ∧
      r0.magic = MAGIC_INS_RECPT ∧ r0.owner = owner.key ∧ r0.shares = 0 ∧
      (runIns c pid ms sg ix).accts receipt.key = none ∧
      ((c.acctOrEmpty owner.key).lamports + (c.acctOrEmpty receipt.key).lamports ≠ 0 →
        (runIns c pid ms sg ix).accts owner.key =
          some { c.acctOrEmpty owner.key with
            lamports := (c.acctOrEmpty owner.key).lamports + (c.acctOrEmpty receipt.key).lamports }) ∧
      (∀ k, k ≠ receipt.key → k ≠ owner.key → (runIns c pid ms sg ix).accts k = c.accts k))

/-- Op 3 (`CloseReceipt`) rejects and rolls back whenever `owner` did not sign, `r0.owner ≠ owner`,
    or `r0.shares ≠ 0`. -/
def CloseReceiptRejectsNonEmptyOrUnsigned : Prop :=
  ∀ c pid receipt owner rest sg ix,
    let ms := receipt :: owner :: rest
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 3 →
    (owner.key ∉ sg ∨ r0.owner ≠ owner.key ∨ r0.shares ≠ 0) →
    insOk c pid ms sg ix = false ∧ (runIns c pid ms sg ix).accts = c.accts

/-! ### Concrete Outer-Existential Non-Vacuity Witnesses (1 per promise) -/

def InitPoolCreatesBoundPoolNV : Prop :=
  ∃ c pid pool payer mkt dex quoteMint percProg bump cooldown rent delay poolKind p',
    let ms := initPoolMetas pool payer mkt dex quoteMint percProg
    let ix := initPoolIx bump cooldown rent delay poolKind
    LocalTxSetup c ms [payer] ix pid ∧ InsLive c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 0 ∧
    (c.acctOrEmpty pool).owner = Pubkey.zero ∧ (c.acctOrEmpty pool).data.size = 0 ∧
    insOk c pid ms [payer] ix = true ∧
    (runIns c pid ms [payer] ix).accts pool = some p' ∧
    p'.owner = pid ∧ p'.data.size = InsPoolOff.size.toNat ∧
    (InsPoolView.readBytes p'.data).magic = MAGIC_INS_POOL ∧
    (InsPoolView.readBytes p'.data).market = mkt ∧
    (InsPoolView.readBytes p'.data).totalShares = 0

def InitPoolRejectsBadSetupNV : Prop :=
  ∃ c pid pool payer mkt dex quoteMint percProg bump cooldown rent delay poolKind,
    let ms := initPoolMetas pool payer mkt dex quoteMint percProg
    let ix := initPoolIx bump cooldown rent delay poolKind
    LocalTxSetup c ms [] ix pid ∧ LocalTxSetup c ms [payer] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 0 ∧
    insOk c pid ms [] ix = false ∧ (runIns c pid ms [] ix).accts = c.accts ∧
    insOk c pid ms [payer] ix = true

def CloseReceiptReapsEmptyAndRefundsRentNV : Prop :=
  ∃ c pid receipt owner rec o',
    let ms := closeReceiptMetas receipt owner
    let ix := closeReceiptIx
    LocalTxSetup c ms [owner] ix pid ∧ InsLive c ms ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 3 ∧
    c.accts receipt = some rec ∧ 0 < rec.lamports ∧
    (InsReceiptView.readBytes rec.data).shares = 0 ∧
    insOk c pid ms [owner] ix = true ∧
    (runIns c pid ms [owner] ix).accts receipt = none ∧
    (runIns c pid ms [owner] ix).accts owner = some o' ∧
    o'.lamports = (c.acctOrEmpty owner).lamports + rec.lamports

def CloseReceiptRejectsNonEmptyOrUnsignedNV : Prop :=
  ∃ c pid receipt owner rec,
    let ms := closeReceiptMetas receipt owner
    let ix := closeReceiptIx
    LocalTxSetup c ms [] ix pid ∧ LocalTxSetup c ms [owner] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 3 ∧
    c.accts receipt = some rec ∧ (InsReceiptView.readBytes rec.data).shares = 0 ∧
    insOk c pid ms [] ix = false ∧ (runIns c pid ms [] ix).accts = c.accts ∧
    insOk c pid ms [owner] ix = true

/-! ### Master Audit Bundle (Half 1: Ops 0 and 3) -/

def InsurancePromises : Prop :=
  InitPoolCreatesBoundPool ∧ InitPoolRejectsBadSetup ∧
  CloseReceiptReapsEmptyAndRefundsRent ∧ CloseReceiptRejectsNonEmptyOrUnsigned ∧
  InitPoolCreatesBoundPoolNV ∧ InitPoolRejectsBadSetupNV ∧
  CloseReceiptReapsEmptyAndRefundsRentNV ∧ CloseReceiptRejectsNonEmptyOrUnsignedNV

end Percolator.Insurance.Audit
