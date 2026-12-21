import Percolator.Insurance.Audit.Insurance

/-!
# Percolator.Insurance.Audit.InsuranceCpi

Half 2 user-facing audit promises directly over REAL compiled `Percolator.InsuranceModule.dispatch`
(`executeChainTxnWithCpi c pid Percolator.InsuranceModule.dispatch ms sg ix cpi`), plus one
concrete outer-existential (`∃`) non-vacuity witness per promise.
Zero cross-program `Core.dispatch` import in `Percolator/Insurance/Audit/` (cross-program
`InsuranceModule -> Core.dispatch -> SPL Token v1` settlement witnesses live in `Proofs/`).

Covers all remaining live and unknown opcodes of `Percolator.InsuranceModule`:
- Op 1 (`Deposit`): permissionless insurance/buffer LP deposit, including the **Issue `#252`**
  zero-dilution guarantee (`mkt.insFronted > 0` unconditionally rejected for insurance pools so
  `nav = mkt.insurance` and immediate cash-out loses at most 1-share floor rounding dust).
- Op 2 (`Withdraw`): permissionless cash-only LP share burn (`payout ≤ I`), working even while
  `mkt.insFronted > 0` (zero lock-in), preserving staying LPs' cash-per-share ratio, enforcing
  cooldown / queued-exit delay / `minPayout`, and handling closed/reincarnated markets (`payout = 0`).
- Unknown opcodes (`ix.size = 0 ∨ 6 ≤ op`): unconditional rejection and atomic rollback.

## Named Trust Assumptions
- **`ClockSysvar`:** The Solana runtime Clock sysvar supplies the current chain slot `c.slot`.
- **`SplTokenV1`:** `defaultCpiHandler` models classic SPL Token v1 transfers (`TransferChecked`)
  at nested depth 1 underneath `Percolator.Core.dispatch`. Token-2022 mint extensions are outside
  classic SPL v1 scope (see `AUDIT.md`).
-/
namespace Percolator.Insurance.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.InsuranceModule

/-! ### Real Deployed Dispatcher & Core-Decoupled CPI Contract -/

abbrev runInsCpi (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (cpi : VerifyCpiHandler) : Chain :=
  executeChainTxnWithCpi c pid Percolator.InsuranceModule.dispatch ms sg ix cpi

abbrev insCpiOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (cpi : VerifyCpiHandler) : Bool :=
  Contract.succeeded
    (Percolator.InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi))

/-- Core-deposit CPI verifier: succeeds ONLY if `InsuranceModule` invokes `corePid` with the exact
    9-byte Core `Op 8 DepositInsurance(amount)` packet (`[8, amount:u64]`). -/
def depositCoreCheckCpi (corePid : Pubkey) (amount : UInt64) : VerifyCpiHandler :=
  fun mem inv =>
    if memReadPubkey mem inv.progKeyPtr == corePid &&
        inv.dataLen == 9 && mem inv.dataPtr == IxOp.depositInsurance &&
        memReadU64 mem (inv.dataPtr + 1) == amount
    then (0, mem) else (1, mem)

/-- Core-withdraw CPI verifier: succeeds ONLY if `InsuranceModule` invokes `corePid` with the
    exact 7-account, 9-byte Core payout packet (`[op, payout:u64]`, Op 9 or Op 25). -/
def withdrawCoreCheckCpi (corePid : Pubkey) (op : UInt8) (payout : UInt64) : VerifyCpiHandler :=
  fun mem inv =>
    if memReadPubkey mem inv.progKeyPtr == corePid &&
        inv.dataLen == 9 && mem inv.dataPtr == op &&
        memReadU64 mem (inv.dataPtr + 1) == payout &&
        inv.infos.length == 7 && inv.metasLen == 7
    then (0, mem) else (1, mem)

/-- Named Core payout CPI premise (`CoreAccepts`): `cpi` accepts the exact 7-account, 9-byte Core
    payout packet (`[op, payout:u64]`, where `op = poolWithdrawOp kind` is Op 9 or Op 25) targeting
    `corePid` without invalidating or overflowing Agave account data lengths.
    Keeps `Percolator.Core` completely out of `Percolator/Insurance/Audit/`. -/
def CoreAccepts (corePid : Pubkey) (op : UInt8) (payout : UInt64) (cpi : VerifyCpiHandler) : Prop :=
  ∀ mem inv,
    memReadPubkey mem inv.progKeyPtr = corePid →
    inv.dataLen = 9 → mem inv.dataPtr = op → memReadU64 mem (inv.dataPtr + 1) = payout →
    inv.infos.length = 7 → inv.metasLen = 7 → cpiPrivilegesValid mem inv = true →
    cpiDataLensValid mem mem inv (cpiActiveInfos mem inv) = true →
    (∀ info ∈ inv.infos, memReadU64 mem (info.infoPtr + 16) = info.dataLen) →
    let res := cpi mem inv
    res.1 = 0 ∧
    cpiDataLensValid mem res.2 inv (cpiActiveInfos mem inv) = true ∧
    cpiCommittedWritebackOk mem res.2 inv = true ∧
    cpiTotalDataIncrease mem res.2 inv (cpiActiveInfos mem inv) ≤ MAX_TX_DATA_ALLOC

/-- Compact pool/receipt validity abbrevs shared across `Withdraw*` and `DelayedExitLive`. -/
abbrev PoolBound (c : Chain) (pid pool core dex mkt mint : Pubkey) : Prop :=
  let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
  (c.acctOrEmpty pool).owner = pid ∧ InsPoolOff.size.toNat ≤ (c.acctOrEmpty pool).data.size ∧
  p0.magic = MAGIC_INS_POOL ∧ p0.core = core ∧ p0.dex = dex ∧ p0.market = mkt ∧ p0.quoteMint = mint

abbrev RecBound (c : Chain) (pid receipt pool owner : Pubkey) : Prop :=
  let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
  (c.acctOrEmpty receipt).owner = pid ∧ (c.acctOrEmpty receipt).data.size = InsRecOff.size.toNat ∧
  r0.magic = MAGIC_INS_RECPT ∧ r0.pool = pool ∧ r0.owner = owner

abbrev NonExec4 (c : Chain) (a b d e : Pubkey) : Prop :=
  (c.acctOrEmpty a).executable = false ∧ (c.acctOrEmpty b).executable = false ∧
  (c.acctOrEmpty d).executable = false ∧ (c.acctOrEmpty e).executable = false

def coreDepositMetas (dex mkt owner srcTok mint vault tok : Pubkey) : List TxAccMeta :=
  [⟨dex, true⟩, ⟨mkt, true⟩, ⟨owner, false⟩, ⟨srcTok, true⟩, ⟨mint, false⟩,
   ⟨vault, true⟩, ⟨tok, false⟩]

def coreDepositIx (amount : UInt64) : ByteArray :=
  ⟨#[IxOp.depositInsurance] ++ (u64ToLeBytes amount).toArray⟩

/-! ### Pure Pricing & Cash-Only Withdrawal Helpers -/

/-- Live unencumbered cash available for `Op 2 Withdraw`: `mkt.insurance` (`I`) for insurance pools
    (`kind = 0`), `mkt.buffer` (`B`) for buffer pools (`kind ≠ 0`), or `0` if closed/reincarnated. -/
def insWithdrawCash (c : Chain) (poolKey mktKey : Pubkey) : UInt64 :=
  if insMktMatchesPool c poolKey mktKey then
    let p := InsPoolView.readBytes (c.acctOrEmpty poolKey).data
    let m := Market.readBytes (c.acctOrEmpty mktKey).data
    if p.kind == 0 then m.insurance else m.buffer
  else 0

/-- Exact cash-only withdrawal payout (`min(livePayout, capLimit)`) computed by `Op 2 Withdraw`. -/
def insWithdrawPayout (c : Chain) (poolKey receiptKey mktKey : Pubkey) (burn : UInt64) : UInt64 :=
  let p := InsPoolView.readBytes (c.acctOrEmpty poolKey).data
  let r := InsReceiptView.readBytes (c.acctOrEmpty receiptKey).data
  let cash := insWithdrawCash c poolKey mktKey
  let live := UInt64.ofNat (floorMulDivNat burn.toNat cash.toNat p.totalShares.toNat)
  let cap :=
    if p.delay > 0 then UInt64.ofNat (floorMulDivNat burn.toNat r.exitCap.toNat r.pending.toNat)
    else 0xFFFFFFFFFFFFFFFF
  if live <= cap then live else cap

/-- Exact post-`Withdraw` pool view (only `totalShares` decrements by `burn`). -/
def withdrawnPool (burn : UInt64) (p : InsPoolView) : InsPoolView :=
  { p with totalShares := p.totalShares - burn }

/-- Exact post-`Withdraw` receipt view (burns `burn` shares, updates `minShares` and queue fields). -/
def withdrawnReceipt (p : InsPoolView) (burn : UInt64) (r : InsReceiptView) : InsReceiptView :=
  let newSh := r.shares - burn
  let newMin := if newSh == 0 then 0 else if r.minShares <= newSh then r.minShares else newSh
  let newPend := if p.delay > 0 then r.pending - burn else r.pending
  let newReq := if p.delay > 0 && newPend == 0 then 0 else r.requestSlot
  let newUnl := if p.delay > 0 && newPend == 0 then 0 else r.unlock
  let capLim := UInt64.ofNat (floorMulDivNat burn.toNat r.exitCap.toNat r.pending.toNat)
  let newCap := if p.delay > 0 then (if newPend == 0 then 0 else r.exitCap - capLim) else r.exitCap
  { r with
    shares := newSh
    minShares := newMin
    pending := newPend
    requestSlot := newReq
    unlock := newUnl
    exitCap := newCap }

/-! ### Canonical Account Meta & Instruction Builders (Ops 1 & 2) -/

def depositMetas (pool receipt owner dex mkt srcTok mint vault tok core : Pubkey) : List TxAccMeta :=
  [⟨pool, true⟩, ⟨receipt, true⟩, ⟨owner, false⟩, ⟨dex, true⟩, ⟨mkt, true⟩,
   ⟨srcTok, true⟩, ⟨mint, false⟩, ⟨vault, true⟩, ⟨tok, false⟩, ⟨core, false⟩]

def depositIx (amount : UInt64) : ByteArray :=
  ⟨⟨[1] ++ u64ToLeBytes amount⟩⟩

def depositIxMin (amount minShares : UInt64) : ByteArray :=
  ⟨⟨[1] ++ u64ToLeBytes amount ++ u64ToLeBytes minShares⟩⟩

def withdrawMetas (pool receipt owner dex mkt dest mint vault tok core : Pubkey) : List TxAccMeta :=
  [⟨pool, true⟩, ⟨receipt, true⟩, ⟨owner, false⟩, ⟨dex, true⟩, ⟨mkt, true⟩,
   ⟨dest, true⟩, ⟨mint, false⟩, ⟨vault, true⟩, ⟨tok, false⟩, ⟨core, false⟩]

def withdrawIx (burn : UInt64) : ByteArray :=
  ⟨⟨[2] ++ u64ToLeBytes burn⟩⟩

def withdrawIxMin (burn minPayout : UInt64) : ByteArray :=
  ⟨⟨[2] ++ u64ToLeBytes burn ++ u64ToLeBytes minPayout⟩⟩

/-! ### Op 1 (`Deposit`): `#252` Zero-Dilution & Pricing Promises -/

/-- Any passing Op 1 (`Deposit`) on REAL `Percolator.InsuranceModule.dispatch` (under ANY `cpi`)
    enforces:
    1. Exact 10-account binding (`pool`, `receipt`, `owner`, `dex`, `mkt`, `srcTok`, `mint`,
       `vault`, `tok`, `core`), `owner ∈ sg`, `0 < amount`, `ix.size = 9 ∨ 17 ≤ ix.size`.
    2. `pool` is a valid `pid`-owned `InsPool` bound to `core`, `dex`, `mkt`, `mint`, and `tok` is
       classic SPL Token or Token-2022.
    3. `mkt` is a valid `core`-owned `STATUS_ACTIVE` `Market` matching `pool.marketId`.
    4. **Issue `#252` Zero-Dilution Gate:** for an insurance pool (`p0.kind = 0`), `m0.insFronted = 0`
       MUST hold, so deposit NAV is pure unencumbered cash `I = m0.insurance`.
    5. `receipt` is a `pid`-owned `136`-byte account (if fresh `r0.magic = 0`, `receipt ∈ sg`, else
       `r0.magic = MAGIC_INS_RECPT ∧ r0.pool = pool ∧ r0.owner = owner`).
    6. Exact non-dilutive share minting (`minted`, `newTotSh`) respecting `minShares` (if 17+ B):
       - First deposit (`p0.totalShares = 0`): `DEAD_INS_SHARES < amount`,
         `minted = amount - DEAD_INS_SHARES`, `newTotSh = nav + amount`.
       - Subsequent deposit (`0 < p0.totalShares`): `0 < nav`, `0 < minted`,
         `minted = floor(amount * S / nav)`, `newTotSh = S + minted`, zero incumbent dilution
         (`minted * nav ≤ amount * S`), AND **Issue `#252` immediate cash-out bound** for
         insurance pools (`cashOut = floor(minted * (I + amount) / (S + minted))`):
         `cashOut ≤ amount` (no arbitrage) and
         `amount * (S + minted) < (cashOut + 1) * (S + minted) + I` (zero `insFronted` haircut,
         yielding `amount ≤ cashOut + 1` whenever `I ≤ S + minted`).
      5. Committed post-state books on `runInsCpi` (for ANY `cpi`, since `pool` and `receipt` are
         outside the 7 accounts passed to Core CPI): `pool'.totalShares = newTotSh` and
         `rec'.shares = (if r0.magic = 0 then 0 else r0.shares) + minted`. -/
def DepositZeroDilutionAndBooks : Prop :=
  ∀ c pid ms sg ix cpi,
    LocalTxSetup c ms sg ix pid → InsLive c ms →
    0 < ix.size → byteArrayRead ix 0 = 1 →
    insCpiOk c pid ms sg ix cpi = true →
    ∃ pool receipt owner dex mkt srcTok mint vault tok core rest minted newTotSh p' r',
      ms = pool :: receipt :: owner :: dex :: mkt :: srcTok :: mint :: vault :: tok :: core :: rest ∧
      (ix.size = 9 ∨ 17 ≤ ix.size) ∧
      let amount := byteArrayReadU64 ix 1
      let p0 := InsPoolView.readBytes (c.acctOrEmpty pool.key).data
      let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let nav := if p0.kind = 0 then m0.insurance else m0.buffer
      0 < amount ∧ owner.key ∈ sg ∧
      (c.acctOrEmpty pool.key).owner = pid ∧
      InsPoolOff.size.toNat ≤ (c.acctOrEmpty pool.key).data.size ∧
      p0.magic = MAGIC_INS_POOL ∧ p0.core = core.key ∧ p0.dex = dex.key ∧
      p0.market = mkt.key ∧ p0.quoteMint = mint.key ∧
      (tok.key = splTokenProgId ∨ tok.key = splToken2022ProgId) ∧
      (c.acctOrEmpty mkt.key).owner = core.key ∧
      Market.size.toNat ≤ (c.acctOrEmpty mkt.key).data.size ∧
      m0.magic = MAGIC_MARKET ∧ m0.marketId = p0.marketId ∧ m0.status = STATUS_ACTIVE ∧
      (p0.kind = 0 → m0.insFronted = 0) ∧
      (c.acctOrEmpty receipt.key).owner = pid ∧
      (c.acctOrEmpty receipt.key).data.size = InsRecOff.size.toNat ∧
      (r0.magic = 0 → receipt.key ∈ sg) ∧
      (r0.magic ≠ 0 → r0.magic = MAGIC_INS_RECPT ∧ r0.pool = pool.key ∧ r0.owner = owner.key) ∧
      (17 ≤ ix.size → byteArrayReadU64 ix 9 ≤ minted) ∧
      ((p0.totalShares = 0 ∧ DEAD_INS_SHARES < amount ∧
          minted = amount - DEAD_INS_SHARES ∧
          nav.toNat + amount.toNat < 2 ^ 64 ∧ newTotSh = nav + amount) ∨
        (0 < p0.totalShares ∧ 0 < nav ∧ 0 < minted ∧
          minted.toNat = floorMulDivNat amount.toNat p0.totalShares.toNat nav.toNat ∧
          p0.totalShares.toNat + minted.toNat < 2 ^ 64 ∧ newTotSh = p0.totalShares + minted ∧
          minted.toNat * nav.toNat ≤ amount.toNat * p0.totalShares.toNat ∧
          (p0.kind = 0 →
            let cashOut := floorMulDivNat minted.toNat (m0.insurance.toNat + amount.toNat) newTotSh.toNat
            cashOut ≤ amount.toNat ∧
            amount.toNat * newTotSh.toNat < (cashOut + 1) * newTotSh.toNat + m0.insurance.toNat ∧
            (m0.insurance.toNat ≤ newTotSh.toNat → amount.toNat ≤ cashOut + 1)))) ∧
      (runInsCpi c pid ms sg ix cpi).accts pool.key = some p' ∧
      (runInsCpi c pid ms sg ix cpi).accts receipt.key = some r' ∧
      (InsPoolView.readBytes p'.data).totalShares = newTotSh ∧
      (InsReceiptView.readBytes r'.data).shares =
        (if r0.magic = 0 then 0 else r0.shares) + minted

/-- Op 1 (`Deposit`) unconditionally rejects and rolls back (for ANY `cpi`) whenever:
    - `owner` did not sign, OR
    - `amount = 0`, OR
    - **Issue `#252`:** insurance pool (`p0.kind = 0`) and `m0.insFronted ≠ 0`, OR
    - market is not `STATUS_ACTIVE` (`m0.status ≠ STATUS_ACTIVE`), OR
    - fresh receipt (`r0.magic = 0`) did not sign. -/
def DepositRejectsFrontedOrBadAuth : Prop :=
  ∀ c pid pool receipt owner dex mkt srcTok mint vault tok core rest sg ix cpi,
    let ms := pool :: receipt :: owner :: dex :: mkt :: srcTok :: mint :: vault :: tok :: core :: rest
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool.key).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data
    let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 1 →
    (owner.key ∉ sg ∨
      (9 ≤ ix.size ∧ byteArrayReadU64 ix 1 = 0) ∨
      (p0.kind = 0 ∧ m0.insFronted ≠ 0) ∨
      m0.status ≠ STATUS_ACTIVE ∨
      (r0.magic = 0 ∧ receipt.key ∉ sg)) →
    insCpiOk c pid ms sg ix cpi = false ∧ (runInsCpi c pid ms sg ix cpi).accts = c.accts

/-! ### Op 2 (`Withdraw`): Cash-Only Exit, Non-Decreasing Floor & Reincarnation Burn -/

/-- Any passing Op 2 (`Withdraw`) on REAL `Percolator.InsuranceModule.dispatch` (under ANY `cpi`)
    enforces:
    1. Exact 10-account binding, `9 ≤ ix.size`, `owner ∈ sg`, valid `InsPool` & `InsReceipt`,
       `0 < burn ≤ r0.shares ≤ p0.totalShares`.
    2. Cooldown (`0 < p0.cooldown → r0.depositSlot + p0.cooldown ≤ c.slot`) and delayed-exit queue
       (`0 < p0.delay → 0 < r0.pending ∧ burn ≤ r0.pending ∧ r0.unlock ≤ c.slot`) enforced.
    3. Cash-only payout `payout = insWithdrawPayout c pool receipt mkt burn` against unencumbered
       `cash = insWithdrawCash c pool mkt` (`0` if closed/reincarnated) NEVER exceeds `cash`
       (working even while `m0.insFronted > 0`), respects `minPayout` when `ix.size = 17`, equals
       exact `floor(burn * cash / S)` when `delay = 0`, and keeps staying LPs' cash-per-share ratio
       monotonically non-decreasing: `cash * (S - burn) ≤ (cash - payout) * S`.
    4. Committed post-state books on `runInsCpi` for **ANY** `cpi` (BOTH `payout = 0` AND
       `payout > 0`, because `receipt` is absent from Core CPI and `pool` is passed read-only
       `isWritable = 0` so Agave's `cpiMetaAllowsWrite` write-protection preserves both):
       commits exact `withdrawnPool burn p0` (hence `pool'.totalShares = p0.totalShares - burn`)
       and `withdrawnReceipt p0 burn r0` (hence `rec'.shares = r0.shares - burn`).
    5. When `payout = 0` (no Core CPI, e.g., closed/reincarnated or drained market), preserves
       every other account (`k ≠ pool.key ∧ k ≠ receipt.key`). -/
def WithdrawCashOnlyAndBounds : Prop :=
  ∀ c pid ms sg ix cpi,
    LocalTxSetup c ms sg ix pid → InsLive c ms →
    0 < ix.size → byteArrayRead ix 0 = 2 →
    insCpiOk c pid ms sg ix cpi = true →
    ∃ pool receipt owner dex mkt dest mint vault tok core rest p' r',
      ms = pool :: receipt :: owner :: dex :: mkt :: dest :: mint :: vault :: tok :: core :: rest ∧
      9 ≤ ix.size ∧
      let burn := byteArrayReadU64 ix 1
      let p0 := InsPoolView.readBytes (c.acctOrEmpty pool.key).data
      let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data
      let cash := insWithdrawCash c pool.key mkt.key
      let payout := insWithdrawPayout c pool.key receipt.key mkt.key burn
      owner.key ∈ sg ∧
      PoolBound c pid pool.key core.key dex.key mkt.key mint.key ∧
      RecBound c pid receipt.key pool.key owner.key ∧
      0 < burn ∧ burn ≤ r0.shares ∧ r0.shares ≤ p0.totalShares ∧
      (0 < p0.cooldown → r0.depositSlot.toNat + p0.cooldown.toNat ≤ c.slot.toNat) ∧
      (0 < p0.delay → 0 < r0.pending ∧ burn ≤ r0.pending ∧ r0.unlock ≤ c.slot) ∧
      payout.toNat ≤ floorMulDivNat burn.toNat cash.toNat p0.totalShares.toNat ∧
      payout ≤ cash ∧
      (p0.delay = 0 → payout.toNat = floorMulDivNat burn.toNat cash.toNat p0.totalShares.toNat) ∧
      (ix.size = 17 → byteArrayReadU64 ix 9 ≤ payout) ∧
      cash.toNat * (p0.totalShares.toNat - burn.toNat) ≤
        (cash.toNat - payout.toNat) * p0.totalShares.toNat ∧
      (runInsCpi c pid ms sg ix cpi).accts pool.key = some p' ∧
      (runInsCpi c pid ms sg ix cpi).accts receipt.key = some r' ∧
      InsPoolView.readBytes p'.data = withdrawnPool burn p0 ∧
      InsReceiptView.readBytes r'.data = withdrawnReceipt p0 burn r0 ∧
      (payout = 0 →
        ∀ k, k ≠ pool.key → k ≠ receipt.key → (runInsCpi c pid ms sg ix cpi).accts k = c.accts k)

/-- **`WdLive` (`WithdrawLive`):** Paying (and zero-payout) LP exit liveness on REAL
    `Percolator.InsuranceModule.dispatch`, covering BOTH instant (`delay = 0`) and matured delayed
    (`delay > 0`) pools, insurance (`kind = 0`) and buffer (`kind = 1`), EVEN while
    `mkt.insFronted > 0`. Whenever `CoreAccepts` accepts the exact Core Op 9 / Op 25 payout packet
    (when `payout > 0`), Op 2 (`Withdraw`) succeeds (`insCpiOk = true`) and commits exact
    `withdrawnPool burn p0` and `withdrawnReceipt p0 burn r0`. -/
def WithdrawLive : Prop :=
  ∀ c pid pool receipt owner dex mkt dest mint vault tok core burn cpi,
    let ms := withdrawMetas pool receipt owner dex mkt dest mint vault tok core
    let ix := withdrawIx burn
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
    let payout := insWithdrawPayout c pool receipt mkt burn
    LocalTxSetup c ms [owner] ix pid → InsLive c ms →
    PoolBound c pid pool core dex mkt mint → RecBound c pid receipt pool owner →
    0 < burn → burn ≤ r0.shares → r0.shares ≤ p0.totalShares →
    (0 < p0.cooldown → r0.depositSlot.toNat + p0.cooldown.toNat ≤ c.slot.toNat) →
    (0 < p0.delay → 0 < r0.pending ∧ burn ≤ r0.pending ∧ r0.unlock ≤ c.slot) →
    (0 < payout →
      (tok = splTokenProgId ∨ tok = splToken2022ProgId) ∧
      NonExec4 c dex mkt dest vault ∧
      pdaDerive (insPoolSeedBytes p0.kind mkt p0.cooldown p0.delay p0.bump) (pubkeyToBytes pid) =
        pubkeyToBytes pool ∧
      ConcreteIsOffCurvePda pool ∧
      CoreAccepts core (poolWithdrawOp p0.kind) payout cpi) →
    insCpiOk c pid ms [owner] ix cpi = true ∧
    ∃ p' r',
      (runInsCpi c pid ms [owner] ix cpi).accts pool = some p' ∧
      (runInsCpi c pid ms [owner] ix cpi).accts receipt = some r' ∧
      InsPoolView.readBytes p'.data = withdrawnPool burn p0 ∧
      InsReceiptView.readBytes r'.data = withdrawnReceipt p0 burn r0

/-- **`Exit` (`DelayedExitLive`):** End-to-end queued LP exit liveness (`Op 4 RequestWithdraw` →
    slot progression to `slot2 ≥ c.slot + delay` → `Op 2 Withdraw`) on REAL
    `Percolator.InsuranceModule.dispatch`. Under `CoreAccepts` (when `payout > 0`), any valid LP
    on a delayed pool (`0 < delay`) with `r0.pending = 0` can queue `reqShares`, wait out `delay`,
    and burn `reqShares` with exact pool/receipt share accounting. -/
def DelayedExitLive : Prop :=
  ∀ c pid pool receipt owner dex mkt dest mint vault tok core reqShares slot2 cpi,
    let reqMs := requestWithdrawMetas pool receipt owner mkt
    let reqIx := requestWithdrawIx reqShares
    let wdMs := withdrawMetas pool receipt owner dex mkt dest mint vault tok core
    let wdIx := withdrawIx reqShares
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
    LocalTxSetup c reqMs [owner] reqIx pid → InsLive c reqMs →
    LocalTxSetup c wdMs [owner] wdIx pid → InsLive c wdMs →
    PoolBound c pid pool core dex mkt mint → RecBound c pid receipt pool owner →
    0 < p0.delay → r0.pending = 0 →
    0 < reqShares → reqShares ≤ r0.shares → r0.shares ≤ p0.totalShares →
    floorMulDivNat reqShares.toNat (insPoolNav c pool mkt).toNat p0.totalShares.toNat < 2 ^ 64 →
    c.slot.toNat + p0.delay.toNat < 2 ^ 64 →
    c.slot + p0.delay ≤ slot2 →
    (0 < p0.cooldown → r0.depositSlot.toNat + p0.cooldown.toNat ≤ slot2.toNat) →
    let c1 := runIns c pid reqMs [owner] reqIx
    let c2 := { c1 with slot := slot2 }
    let payout := insWithdrawPayout c2 pool receipt mkt reqShares
    (0 < payout →
      (tok = splTokenProgId ∨ tok = splToken2022ProgId) ∧
      NonExec4 c dex mkt dest vault ∧
      pdaDerive (insPoolSeedBytes p0.kind mkt p0.cooldown p0.delay p0.bump) (pubkeyToBytes pid) =
        pubkeyToBytes pool ∧
      ConcreteIsOffCurvePda pool ∧
      CoreAccepts core (poolWithdrawOp p0.kind) payout cpi) →
    insOk c pid reqMs [owner] reqIx = true ∧
    insCpiOk c2 pid wdMs [owner] wdIx cpi = true ∧
    ∃ p' r',
      (runInsCpi c2 pid wdMs [owner] wdIx cpi).accts pool = some p' ∧
      (runInsCpi c2 pid wdMs [owner] wdIx cpi).accts receipt = some r' ∧
      InsPoolView.readBytes p'.data = withdrawnPool reqShares p0 ∧
      InsReceiptView.readBytes r'.data =
        withdrawnReceipt p0 reqShares (requestedReceipt c pool mkt reqShares r0)

/-- Op 2 (`Withdraw`) unconditionally rejects and rolls back (for ANY `cpi`) whenever:
    - `owner` did not sign or `r0.owner ≠ owner`, OR
    - `burn = 0`, `r0.shares < burn`, or `p0.totalShares < r0.shares`, OR
    - anti-JIT cooldown is still active, OR
    - delayed pool (`p0.delay > 0`) lacks a matured queued request covering `burn`. -/
def WithdrawRejectsInvalidCall : Prop :=
  ∀ c pid pool receipt owner dex mkt dest mint vault tok core rest sg ix cpi,
    let ms := pool :: receipt :: owner :: dex :: mkt :: dest :: mint :: vault :: tok :: core :: rest
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool.key).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 2 →
    (owner.key ∉ sg ∨ r0.owner ≠ owner.key ∨ p0.totalShares < r0.shares ∨
      (9 ≤ ix.size ∧ (byteArrayReadU64 ix 1 = 0 ∨ r0.shares < byteArrayReadU64 ix 1)) ∨
      (0 < p0.cooldown ∧ c.slot.toNat < r0.depositSlot.toNat + p0.cooldown.toNat) ∨
      (0 < p0.delay ∧ (r0.pending = 0 ∨
        (9 ≤ ix.size ∧ r0.pending < byteArrayReadU64 ix 1) ∨ c.slot < r0.unlock))) →
    insCpiOk c pid ms sg ix cpi = false ∧ (runInsCpi c pid ms sg ix cpi).accts = c.accts

/-! ### Unknown / Short Opcodes (`ix.size = 0 ∨ 6 ≤ op`) -/

/-- `Percolator.InsuranceModule.dispatch` has exactly 6 live opcodes (`0..5`): empty instructions
    and any opcode `≥ 6` unconditionally reject and roll back all chain state (for ANY `cpi`). -/
def DispatchRejectsUnknownOpcode : Prop :=
  ∀ c pid ms sg ix cpi,
    LocalTxSetup c ms sg ix pid →
    (ix.size = 0 ∨ 6 ≤ byteArrayRead ix 0) →
    insCpiOk c pid ms sg ix cpi = false ∧ (runInsCpi c pid ms sg ix cpi).accts = c.accts

/-! ### Share-Sum Ledger (`Genesis` + All-Op Preservation) & Cross-Op Owner-Only Frame -/

/-- True iff `k` is a live `pid`-owned `InsReceipt` bound to `poolKey`. -/
def isInsReceipt (c : Chain) (pid poolKey k : Pubkey) : Bool :=
  match c.accts k with
  | none => false
  | some a =>
    a.owner == pid && a.data.size == InsRecOff.size.toNat &&
    (InsReceiptView.readBytes a.data).magic == MAGIC_INS_RECPT &&
    (InsReceiptView.readBytes a.data).pool == poolKey

/-- Live share balance of receipt `k` for `poolKey` (`0` if `k` is not a live receipt for it). -/
def receiptSharesOf (c : Chain) (pid poolKey k : Pubkey) : Nat :=
  if isInsReceipt c pid poolKey k then
    (InsReceiptView.readBytes (c.acctOrEmpty k).data).shares.toNat
  else 0

/-- Sum of live receipt shares across a nodup key list `keys`. -/
def liveReceiptSum (c : Chain) (pid poolKey : Pubkey) (keys : List Pubkey) : Nat :=
  keys.foldl (fun acc k => acc + receiptSharesOf c pid poolKey k) 0

/-- Global share-accounting invariant: every live `pid`-owned receipt for `poolKey` is tracked in
    `keys` and the sum of all live receipt shares never exceeds `pool.totalShares`. -/
def ShareLedgerInv (c : Chain) (pid poolKey : Pubkey) (keys : List Pubkey) : Prop :=
  keys.Nodup ∧ (∀ k, isInsReceipt c pid poolKey k = true → k ∈ keys) ∧
  liveReceiptSum c pid poolKey keys ≤ (InsPoolView.readBytes (c.acctOrEmpty poolKey).data).totalShares.toNat

/-- Every `pid`-owned `InsPool` on `c` targets a `core` program distinct from `pid`. -/
def CoreDistinctFromPid (c : Chain) (pid : Pubkey) : Prop :=
  ∀ k a, c.accts k = some a → a.owner = pid → InsPoolOff.size.toNat ≤ a.data.size →
    (InsPoolView.readBytes a.data).magic = MAGIC_INS_POOL →
    (InsPoolView.readBytes a.data).core ≠ pid

/-- Ownership-respecting CPI callee premise: the callee never assigns a non-`pid` account's owner
    to `pid` (satisfied by `Percolator.Core`, SPL Token, `defaultCpiHandler` transfers, and check CPIs). -/
def CpiNoForgePid (pid : Pubkey) (cpi : VerifyCpiHandler) : Prop :=
  ∀ mem inv info, info ∈ cpiActiveInfos mem inv →
    memReadPubkey mem info.ownerPtr ≠ pid → memReadPubkey (cpi mem inv).2 info.ownerPtr ≠ pid

/-- **Share-Sum Ledger (`Genesis` + All-Op Preservation):**
    1. *Genesis (`Op 0 InitPool`)*: initializing a fresh pool establishes `ShareLedgerInv c' pid pool []`
       with `totalShares = 0` from any pre-state with no receipts for `pool`.
    2. *Preservation (ALL `InsuranceModule` ops `0..5` + unknown `≥ 6`)*: any step `runInsCpi`
       (using `defaultCpiHandler` on `Op 0` and any `CpiNoForgePid` callee on `Op ≥ 1`) preserves
       `∃ keys', ShareLedgerInv c' pid targetPool keys'`. -/
def ShareLedgerGenesis : Prop :=
  (∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → InsLive c ms → pid ≠ Pubkey.zero →
    0 < ix.size → byteArrayRead ix 0 = 0 → insOk c pid ms sg ix = true →
    ∃ pool rest, ms = pool :: rest ∧
      ((∀ k, isInsReceipt c pid pool.key k = false) →
        ShareLedgerInv (runIns c pid ms sg ix) pid pool.key [])) ∧
  (∀ c pid targetPool keys ms sg ix cpi,
    LocalTxSetup c ms sg ix pid → InsLive c ms →
    pid ≠ Pubkey.zero → CoreDistinctFromPid c pid →
    (0 < ix.size → byteArrayRead ix 0 ≠ 0 → CpiNoForgePid pid cpi) →
    (0 < ix.size → byteArrayRead ix 0 = 0 → cpi = defaultCpiHandler) →
    (∃ p, c.accts targetPool = some p ∧ p.owner = pid ∧ InsPoolOff.size.toNat ≤ p.data.size ∧
      (InsPoolView.readBytes p.data).magic = MAGIC_INS_POOL) →
    ShareLedgerInv c pid targetPool keys →
    ∃ keys', ShareLedgerInv (runInsCpi c pid ms sg ix cpi) pid targetPool keys')

/-- **Cross-Op Owner-Only Receipt Frame:** across ALL `InsuranceModule` ops (`0..5` and unknown
    `≥ 6`, using `defaultCpiHandler` on `Op 0` and ANY `cpi` on `Op ≥ 1`), any live `pid`-owned
    `InsReceipt` whose `owner` did not sign keeps its `pid` ownership and exact byte array. -/
def OwnerOnlyReceiptFrame : Prop :=
  ∀ c pid rKey rec ms sg ix cpi,
    LocalTxSetup c ms sg ix pid → InsLive c ms →
    pid ≠ Pubkey.zero → CoreDistinctFromPid c pid →
    (0 < ix.size → byteArrayRead ix 0 = 0 → cpi = defaultCpiHandler) →
    c.accts rKey = some rec → rec.owner = pid → rec.data.size = InsRecOff.size.toNat →
    (InsReceiptView.readBytes rec.data).magic = MAGIC_INS_RECPT →
    rec.lamports ≠ 0 → (InsReceiptView.readBytes rec.data).owner ∉ sg →
    ∃ rec', (runInsCpi c pid ms sg ix cpi).accts rKey = some rec' ∧
      rec'.owner = pid ∧ rec'.data = rec.data

/-! ### Concrete Outer-Existential Non-Vacuity Witnesses (Real 2-Level Core + SPL CPI!) -/

/-- Positive `*NV` witness for `DepositZeroDilutionAndBooks`: part 1 of the two-part Core-decoupled
    Deposit composition. Executes real `Percolator.InsuranceModule.dispatch` Op 1 (`Deposit`) with
    `insFronted = 0`, verifying the exact `[core, Op 8, amount]` CPI packet via `depositCoreCheckCpi`
    and committing exact share accounting across `pool` and `receipt`. Part 2
    (`Percolator.Insurance.Proofs.depCore_settled` in `Proofs/InsuranceCpiNVCore.lean`) executes real
    `Percolator.Core.dispatch` Op 8 + `defaultCpiHandler` SPL Token v1 on the exact same
    `cpiDepositZeroChain` fixture, settling `mkt.insurance`, `dex.totalInsurance`, `dex.vaultBalance`,
    `srcTok.splAmount`, and `vault.splAmount`. -/
def DepositZeroDilutionAndBooksNV : Prop :=
  ∃ c pid pool receipt owner dex mkt srcTok mint vault core amount p' r',
    let ms := depositMetas pool receipt owner dex mkt srcTok mint vault splTokenProgId core
    let ix := depositIx amount
    let cpi := depositCoreCheckCpi core amount
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
    let m0 := Market.readBytes (c.acctOrEmpty mkt).data
    LocalTxSetup c ms [owner] ix pid ∧ InsLive c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 1 ∧ 0 < amount ∧
    p0.kind = 0 ∧ m0.insFronted = 0 ∧ 0 < p0.totalShares ∧
    insCpiOk c pid ms [owner] ix cpi = true ∧
    (runInsCpi c pid ms [owner] ix cpi).accts pool = some p' ∧
    (runInsCpi c pid ms [owner] ix cpi).accts receipt = some r' ∧
    0 < (InsPoolView.readBytes p'.data).totalShares - p0.totalShares ∧
    (InsReceiptView.readBytes r'.data).shares =
      r0.shares + ((InsPoolView.readBytes p'.data).totalShares - p0.totalShares)

/-- Concrete **Issue `#252` `F > 0` witness** for `DepositRejectsFrontedOrBadAuth`:
    on the EXACT same valid fixture + `depositCoreCheckCpi`, setting `mkt.insFronted > 0` flips
    `Op 1 Deposit` from PASS (`insCpiOk = true` when `F = 0`) to REJECT + ROLLBACK
    (`insCpiOk = false ∧ accts = cFronted.accts` when `F > 0`). -/
def DepositRejectsFrontedOrBadAuthNV : Prop :=
  ∃ cFronted cZero pid pool receipt owner dex mkt srcTok mint vault core amount,
    let ms := depositMetas pool receipt owner dex mkt srcTok mint vault splTokenProgId core
    let ix := depositIx amount
    let cpi := depositCoreCheckCpi core amount
    LocalTxSetup cFronted ms [owner] ix pid ∧ LocalTxSetup cZero ms [owner] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 1 ∧ 0 < amount ∧
    (InsPoolView.readBytes (cFronted.acctOrEmpty pool).data).kind = 0 ∧
    0 < (Market.readBytes (cFronted.acctOrEmpty mkt).data).insFronted ∧
    (Market.readBytes (cZero.acctOrEmpty mkt).data).insFronted = 0 ∧
    insCpiOk cFronted pid ms [owner] ix cpi = false ∧
    (runInsCpi cFronted pid ms [owner] ix cpi).accts = cFronted.accts ∧
    insCpiOk cZero pid ms [owner] ix cpi = true

/-- Positive `*NV` witness for `WithdrawCashOnlyAndBounds`: directly inhabits the exact same
    `insCpiOk` / `runInsCpi` + `withdrawCoreCheckCpi` premise while `mkt.insFronted > 0` and
    `payout > 0`. Full 2-level linked `InsuranceModule -> Core Op 9 -> SPL v1` settlement on the
    exact same fixture is proved separately in `Proofs/InsuranceCpiNVWdr.lean` (keeping Core out
    of `Audit/`). -/
def WithdrawCashOnlyAndBoundsNV : Prop :=
  ∃ c pid pool receipt owner dex mkt dest mint vault core burn p' r',
    let ms := withdrawMetas pool receipt owner dex mkt dest mint vault splTokenProgId core
    let ix := withdrawIx burn
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
    let m0 := Market.readBytes (c.acctOrEmpty mkt).data
    let pay := insWithdrawPayout c pool receipt mkt burn
    let cpi := withdrawCoreCheckCpi core (poolWithdrawOp p0.kind) pay
    LocalTxSetup c ms [owner] ix pid ∧ InsLive c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧ 0 < burn ∧ 0 < pay ∧ 0 < m0.insFronted ∧
    insCpiOk c pid ms [owner] ix cpi = true ∧
    (runInsCpi c pid ms [owner] ix cpi).accts pool = some p' ∧
    (runInsCpi c pid ms [owner] ix cpi).accts receipt = some r' ∧
    InsPoolView.readBytes p'.data = withdrawnPool burn p0 ∧
    InsReceiptView.readBytes r'.data = withdrawnReceipt p0 burn r0

def WithdrawRejectsInvalidCallNV : Prop :=
  ∃ c pid pool receipt owner dex mkt dest mint vault core burn,
    let ms := withdrawMetas pool receipt owner dex mkt dest mint vault splTokenProgId core
    let ix := withdrawIx burn
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let pay := insWithdrawPayout c pool receipt mkt burn
    let cpi := withdrawCoreCheckCpi core (poolWithdrawOp p0.kind) pay
    LocalTxSetup c ms [] ix pid ∧ LocalTxSetup c ms [owner] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧ 0 < burn ∧ 0 < pay ∧
    insCpiOk c pid ms [] ix cpi = false ∧
    (runInsCpi c pid ms [] ix cpi).accts = c.accts ∧
    insCpiOk c pid ms [owner] ix cpi = true

/-- Positive `*NV` witness for `WithdrawLive`: directly inhabits `CoreAccepts` + paying instant
    (`delay = 0`) exit on `insCpiOk` while `mkt.insFronted > 0`. -/
def WithdrawLiveNV : Prop :=
  ∃ c pid pool receipt owner dex mkt dest mint vault core burn cpi p' r',
    let ms := withdrawMetas pool receipt owner dex mkt dest mint vault splTokenProgId core
    let ix := withdrawIx burn
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
    let m0 := Market.readBytes (c.acctOrEmpty mkt).data
    let pay := insWithdrawPayout c pool receipt mkt burn
    LocalTxSetup c ms [owner] ix pid ∧ InsLive c ms ∧
    PoolBound c pid pool core dex mkt mint ∧ RecBound c pid receipt pool owner ∧
    p0.delay = 0 ∧ 0 < m0.insFronted ∧ 0 < burn ∧ 0 < pay ∧
    CoreAccepts core (poolWithdrawOp p0.kind) pay cpi ∧
    insCpiOk c pid ms [owner] ix cpi = true ∧
    (runInsCpi c pid ms [owner] ix cpi).accts pool = some p' ∧
    (runInsCpi c pid ms [owner] ix cpi).accts receipt = some r' ∧
    InsPoolView.readBytes p'.data = withdrawnPool burn p0 ∧
    InsReceiptView.readBytes r'.data = withdrawnReceipt p0 burn r0

/-- Positive `*NV` witness for `DelayedExitLive`: concrete 2-tx delayed exit (`Op 4 RequestWithdraw`
    → tick clock past `delay` → paying `Op 2 Withdraw` under `CoreAccepts` with `payout > 0`). -/
def DelayedExitLiveNV : Prop :=
  ∃ c pid pool receipt owner dex mkt dest mint vault core reqShares slot2 cpi p' r',
    let reqMs := requestWithdrawMetas pool receipt owner mkt
    let reqIx := requestWithdrawIx reqShares
    let wdMs := withdrawMetas pool receipt owner dex mkt dest mint vault splTokenProgId core
    let wdIx := withdrawIx reqShares
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
    let c2 := { runIns c pid reqMs [owner] reqIx with slot := slot2 }
    let pay := insWithdrawPayout c2 pool receipt mkt reqShares
    LocalTxSetup c reqMs [owner] reqIx pid ∧ InsLive c reqMs ∧
    LocalTxSetup c wdMs [owner] wdIx pid ∧ InsLive c wdMs ∧
    0 < p0.delay ∧ r0.pending = 0 ∧ 0 < reqShares ∧ c.slot + p0.delay ≤ slot2 ∧ 0 < pay ∧
    CoreAccepts core (poolWithdrawOp p0.kind) pay cpi ∧
    insOk c pid reqMs [owner] reqIx = true ∧ insCpiOk c2 pid wdMs [owner] wdIx cpi = true ∧
    (runInsCpi c2 pid wdMs [owner] wdIx cpi).accts pool = some p' ∧
    (runInsCpi c2 pid wdMs [owner] wdIx cpi).accts receipt = some r' ∧
    InsPoolView.readBytes p'.data = withdrawnPool reqShares p0 ∧
    InsReceiptView.readBytes r'.data =
      withdrawnReceipt p0 reqShares (requestedReceipt c pool mkt reqShares r0)

/-- Concrete `*NV` witness for `ShareLedgerGenesis`: exhibits (1) an `Op 0 InitPool` Genesis
    establishing `ShareLedgerInv c1 pid pool []`, (2) an `Op 0 InitPool` preservation step
    (`cpi = defaultCpiHandler`, initializing a second pool while an existing pool's `ShareLedgerInv`
    remains valid), and (3) a passing `Op 2 Withdraw` preservation step under `CpiNoForgePid`. -/
def ShareLedgerGenesisNV : Prop :=
  (∃ c pid ms sg ix pool rest,
    LocalTxSetup c ms sg ix pid ∧ InsLive c ms ∧ pid ≠ Pubkey.zero ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 0 ∧ insOk c pid ms sg ix = true ∧
    ms = pool :: rest ∧ (∀ k, isInsReceipt c pid pool.key k = false) ∧
    ShareLedgerInv (runIns c pid ms sg ix) pid pool.key []) ∧
  (∃ c pid targetPool keys keys' ms sg ix,
    LocalTxSetup c ms sg ix pid ∧ InsLive c ms ∧ pid ≠ Pubkey.zero ∧
    CoreDistinctFromPid c pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 0 ∧
    insCpiOk c pid ms sg ix defaultCpiHandler = true ∧
    ShareLedgerInv c pid targetPool keys ∧
    ShareLedgerInv (runInsCpi c pid ms sg ix defaultCpiHandler) pid targetPool keys') ∧
  (∃ c pid targetPool keys keys' ms sg ix cpi,
    LocalTxSetup c ms sg ix pid ∧ InsLive c ms ∧ pid ≠ Pubkey.zero ∧
    CoreDistinctFromPid c pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧
    CpiNoForgePid pid cpi ∧ insCpiOk c pid ms sg ix cpi = true ∧
    ShareLedgerInv c pid targetPool keys ∧
    ShareLedgerInv (runInsCpi c pid ms sg ix cpi) pid targetPool keys')

/-- Concrete `*NV` witness for `OwnerOnlyReceiptFrame`: exhibits a passing transaction on a chain
    with a live `pid`-owned `InsReceipt` whose owner did not sign, preserving `owner = pid` and
    exact `data` bytes. -/
def OwnerOnlyReceiptFrameNV : Prop :=
  ∃ c pid rKey rec rec' ms sg ix cpi,
    LocalTxSetup c ms sg ix pid ∧ InsLive c ms ∧ pid ≠ Pubkey.zero ∧
    CoreDistinctFromPid c pid ∧ insCpiOk c pid ms sg ix cpi = true ∧
    c.accts rKey = some rec ∧ rec.owner = pid ∧ rec.data.size = InsRecOff.size.toNat ∧
    (InsReceiptView.readBytes rec.data).magic = MAGIC_INS_RECPT ∧
    rec.lamports ≠ 0 ∧ (InsReceiptView.readBytes rec.data).owner ∉ sg ∧
    (runInsCpi c pid ms sg ix cpi).accts rKey = some rec' ∧
    rec'.owner = pid ∧ rec'.data = rec.data

def DispatchRejectsUnknownOpcodeNV : Prop :=
  ∃ c pid pool receipt owner ix cpi,
    let ms := [⟨pool, false⟩, ⟨receipt, false⟩, ⟨owner, false⟩]
    LocalTxSetup c ms [owner] ix pid ∧
    0 < ix.size ∧ 6 ≤ byteArrayRead ix 0 ∧
    insCpiOk c pid ms [owner] ix cpi = false ∧
    (runInsCpi c pid ms [owner] ix cpi).accts = c.accts

/-! ### Master Half-2 Audit Bundle (Ops 1, 2, Exit Liveness, Share Ledger, Owner Frame & Unknown Op) -/

@[irreducible] def InsuranceCpiPromises : Prop :=
  DepositZeroDilutionAndBooks ∧ DepositRejectsFrontedOrBadAuth ∧
  WithdrawCashOnlyAndBounds ∧ WithdrawRejectsInvalidCall ∧
  WithdrawLive ∧ DelayedExitLive ∧
  DispatchRejectsUnknownOpcode ∧ ShareLedgerGenesis ∧ OwnerOnlyReceiptFrame ∧
  DepositZeroDilutionAndBooksNV ∧ DepositRejectsFrontedOrBadAuthNV ∧
  WithdrawCashOnlyAndBoundsNV ∧ WithdrawRejectsInvalidCallNV ∧
  WithdrawLiveNV ∧ DelayedExitLiveNV ∧
  DispatchRejectsUnknownOpcodeNV ∧ ShareLedgerGenesisNV ∧ OwnerOnlyReceiptFrameNV

end Percolator.Insurance.Audit
