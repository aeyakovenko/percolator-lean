import Percolator.Core.Audit.Withdraw
import Percolator.Core.Dispatch
import Percolator.Layout

/-!
# Percolator.Core.Audit.BufferAndIns

User-facing promises directly over REAL compiled `Percolator.Core.dispatch`
(`executeChainTxn c pid Percolator.Core.dispatch ms sg ix`) for the four remaining
`Percolator.Core.VaultOps` handlers:
- Op 9 (`IxOp.withdrawInsurance`, `VaultOps.handleWithdrawInsurance`)
- Op 24 (`IxOp.depositBuffer`, `VaultOps.handleDepositBuffer`)
- Op 25 (`IxOp.withdrawBuffer`, `VaultOps.handleWithdrawBuffer`)
- Op 21 (`IxOp.claimReward`, `VaultOps.handleClaimReward`)

Classic-SPL scope: `runCore`/`coreOk` run `defaultCpiHandler` (Token-2022 tracks `#250`).
-/
namespace Percolator.Core.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core
open Percolator.Core.Impl (dexSolvent amountIx)

/-! ### Canonical Transaction Meta & Ix Constructors (Ops 9, 24, 25, 21) -/

/-- Canonical 7-account list for Op 9 (`IxOp.withdrawInsurance`). -/
def withdrawInsuranceMetas (dex mkt insAuth destTok mint vault : Pubkey)
    (tokProg : Pubkey := splTokenProgId) : List TxAccMeta :=
  [ ⟨dex, true⟩, ⟨mkt, true⟩, ⟨insAuth, false⟩, ⟨destTok, true⟩
  , ⟨mint, false⟩, ⟨vault, true⟩, ⟨tokProg, false⟩ ]

/-- Canonical 9-byte instruction data for Op 9 (`IxOp.withdrawInsurance`). -/
def withdrawInsuranceIx (amount : UInt64) : ByteArray :=
  amountIx IxOp.withdrawInsurance amount

/-- Canonical 7-account list for Op 24 (`IxOp.depositBuffer`). -/
def depositBufferMetas (dex mkt depositor srcTok mint vault : Pubkey)
    (tokProg : Pubkey := splTokenProgId) : List TxAccMeta :=
  [ ⟨dex, true⟩, ⟨mkt, true⟩, ⟨depositor, false⟩, ⟨srcTok, true⟩
  , ⟨mint, false⟩, ⟨vault, true⟩, ⟨tokProg, false⟩ ]

/-- Canonical 9-byte instruction data for Op 24 (`IxOp.depositBuffer`). -/
def depositBufferIx (amount : UInt64) : ByteArray :=
  amountIx IxOp.depositBuffer amount

/-- Canonical 7-account list for Op 25 (`IxOp.withdrawBuffer`). -/
def withdrawBufferMetas (dex mkt bufAuth destTok mint vault : Pubkey)
    (tokProg : Pubkey := splTokenProgId) : List TxAccMeta :=
  [ ⟨dex, true⟩, ⟨mkt, true⟩, ⟨bufAuth, false⟩, ⟨destTok, true⟩
  , ⟨mint, false⟩, ⟨vault, true⟩, ⟨tokProg, false⟩ ]

/-- Canonical 9-byte instruction data for Op 25 (`IxOp.withdrawBuffer`). -/
def withdrawBufferIx (amount : UInt64) : ByteArray :=
  amountIx IxOp.withdrawBuffer amount

/-- Canonical 7-account list for Op 21 (`IxOp.claimReward` — `mint`, `vault`, `destTok` order). -/
def claimRewardMetas (dex mkt rewAuth mint vault destTok : Pubkey)
    (tokProg : Pubkey := splTokenProgId) : List TxAccMeta :=
  [ ⟨dex, true⟩, ⟨mkt, true⟩, ⟨rewAuth, false⟩, ⟨mint, false⟩
  , ⟨vault, true⟩, ⟨destTok, true⟩, ⟨tokProg, false⟩ ]

/-- Canonical 9-byte instruction data for Op 21 (`IxOp.claimReward`). -/
def claimRewardIx (reqAmt : UInt64) : ByteArray :=
  amountIx IxOp.claimReward reqAmt

/-! ### Op 9: `WithdrawInsurance` Books, Auth & Solvency -/

/-- Any passing Op 9 (`IxOp.withdrawInsurance`) enforces non-zero `insuranceAuth` signing,
    pinned `vault.key = d0.vaultPda ∧ mint.key = d0.quoteMint`, exact `Market.insurance` /
    `Dex.totalInsurance` / `Dex.vaultBalance` debits, 5-bucket `dexSolvent` preservation,
    unconditional non-target account frame, and classic-SPL vault debit / destination credit. -/
def WithdrawInsuranceBooksAndAuth : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → VaultLive c ms → pid ≠ splToken2022ProgId →
    0 < ix.size → byteArrayRead ix 0 = IxOp.withdrawInsurance →
    coreOk c pid ms sg ix = true →
    ∃ dex mkt insAuth destTok mint vault tok rest d' m',
      ms = dex :: mkt :: insAuth :: destTok :: mint :: vault :: tok :: rest ∧
      let amt := byteArrayReadU64 ix 1
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      0 < amt ∧ m0.dex = dex.key ∧
      m0.insuranceAuth ≠ Pubkey.zero ∧ m0.insuranceAuth = insAuth.key ∧ insAuth.key ∈ sg ∧
      vault.key = d0.vaultPda ∧ mint.key = d0.quoteMint ∧
      (tok.key = splTokenProgId ∨ tok.key = splToken2022ProgId) ∧
      (c.acctOrEmpty mint.key).owner = tok.key ∧ (c.acctOrEmpty vault.key).owner = tok.key ∧
      amt ≤ m0.insurance ∧ amt ≤ d0.totalInsurance ∧ amt ≤ d0.vaultBalance ∧
      (runCore c pid ms sg ix).accts dex.key = some d' ∧
      Dex.readBytes d'.data =
        { d0 with vaultBalance := d0.vaultBalance - amt, totalInsurance := d0.totalInsurance - amt } ∧
      (dexSolvent d0 → dexSolvent (Dex.readBytes d'.data)) ∧
      (runCore c pid ms sg ix).accts mkt.key = some m' ∧
      Market.readBytes m'.data = { m0 with insurance := m0.insurance - amt } ∧
      (∀ k a, k ≠ dex.key → k ≠ mkt.key → k ≠ vault.key → k ≠ destTok.key →
        c.accts k = some a →
        ∃ a', (runCore c pid ms sg ix).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) ∧
      (∀ k, k ≠ dex.key → k ≠ mkt.key → k ≠ vault.key → k ≠ destTok.key →
        c.accts k = none →
        ∀ a', (runCore c pid ms sg ix).accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0) ∧
      (tok.key = splTokenProgId →
        (∃ v', (runCore c pid ms sg ix).accts vault.key = some v' ∧
          amt.toNat ≤ (c.acctOrEmpty vault.key).splAmount.toNat ∧
          v'.splAmount = (c.acctOrEmpty vault.key).splAmount - amt) ∧
        (∃ dst', (runCore c pid ms sg ix).accts destTok.key = some dst' ∧
          (c.acctOrEmpty destTok.key).splAmount.toNat + amt.toNat < 2 ^ 64 ∧
          dst'.splAmount = (c.acctOrEmpty destTok.key).splAmount + amt) ∧
        (∀ k a, k ≠ dex.key → k ≠ mkt.key → k ≠ vault.key → k ≠ destTok.key →
          c.accts k = some a → (runCore c pid ms sg ix).accts k = some a))

/-- Op 9 rejects unsigned, zero-authority, wrong-authority, zero-amount, or over-insurance calls. -/
def WithdrawInsuranceRejectsUnauthorized : Prop :=
  ∀ c pid dex mkt insAuth destTok mint vault tok rest sg ix,
    let ms := dex :: mkt :: insAuth :: destTok :: mint :: vault :: tok :: rest
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = IxOp.withdrawInsurance →
    (insAuth.key ∉ sg ∨
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      m0.insuranceAuth = Pubkey.zero ∨ m0.insuranceAuth ≠ insAuth.key ∨
      (9 ≤ ix.size ∧ (byteArrayReadU64 ix 1 = 0 ∨ m0.insurance < byteArrayReadU64 ix 1))) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

/-! ### Op 24: `DepositBuffer` Books & Solvency -/

/-- Any passing Op 24 (`IxOp.depositBuffer`) enforces depositor signing, active/wind-down status,
    pinned `vault.key = d0.vaultPda ∧ mint.key = d0.quoteMint`, exact `Market.buffer` /
    `Dex.totalBuffer` / `Dex.vaultBalance` credits, 5-bucket `dexSolvent` preservation,
    unconditional non-target account frame, and classic-SPL owner-or-matching-delegate authority
    with source debit and vault credit. -/
def DepositBufferBooksAndSolvency : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → VaultLive c ms → pid ≠ splToken2022ProgId →
    0 < ix.size → byteArrayRead ix 0 = IxOp.depositBuffer →
    coreOk c pid ms sg ix = true →
    ∃ dex mkt depositor srcTok mint vault tok rest d' m',
      ms = dex :: mkt :: depositor :: srcTok :: mint :: vault :: tok :: rest ∧
      let amt := byteArrayReadU64 ix 1
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      0 < amt ∧ m0.dex = dex.key ∧
      (m0.status = STATUS_ACTIVE ∨ m0.status = STATUS_WINDDOWN) ∧
      depositor.key ∈ sg ∧
      vault.key = d0.vaultPda ∧ mint.key = d0.quoteMint ∧
      (tok.key = splTokenProgId ∨ tok.key = splToken2022ProgId) ∧
      (c.acctOrEmpty mint.key).owner = tok.key ∧ (c.acctOrEmpty vault.key).owner = tok.key ∧
      m0.buffer.toNat + amt.toNat < 2 ^ 64 ∧
      d0.totalBuffer.toNat + amt.toNat < 2 ^ 64 ∧
      d0.vaultBalance.toNat + amt.toNat < 2 ^ 64 ∧
      (runCore c pid ms sg ix).accts dex.key = some d' ∧
      Dex.readBytes d'.data =
        { d0 with vaultBalance := d0.vaultBalance + amt, totalBuffer := d0.totalBuffer + amt } ∧
      (dexSolvent d0 → dexSolvent (Dex.readBytes d'.data)) ∧
      (runCore c pid ms sg ix).accts mkt.key = some m' ∧
      Market.readBytes m'.data = { m0 with buffer := m0.buffer + amt } ∧
      (∀ k a, k ≠ dex.key → k ≠ mkt.key → k ≠ srcTok.key → k ≠ vault.key →
        c.accts k = some a →
        ∃ a', (runCore c pid ms sg ix).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) ∧
      (∀ k, k ≠ dex.key → k ≠ mkt.key → k ≠ srcTok.key → k ≠ vault.key →
        c.accts k = none →
        ∀ a', (runCore c pid ms sg ix).accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0) ∧
      (tok.key = splTokenProgId →
        splV1AuthOk (c.acctOrEmpty srcTok.key) depositor.key amt ∧
        (∃ src', (runCore c pid ms sg ix).accts srcTok.key = some src' ∧
          amt.toNat ≤ (c.acctOrEmpty srcTok.key).splAmount.toNat ∧
          src'.splAmount = (c.acctOrEmpty srcTok.key).splAmount - amt) ∧
        (∃ v', (runCore c pid ms sg ix).accts vault.key = some v' ∧
          (c.acctOrEmpty vault.key).splAmount.toNat + amt.toNat < 2 ^ 64 ∧
          v'.splAmount = (c.acctOrEmpty vault.key).splAmount + amt) ∧
        (∀ k a, k ≠ dex.key → k ≠ mkt.key → k ≠ srcTok.key → k ≠ vault.key →
          c.accts k = some a → (runCore c pid ms sg ix).accts k = some a))

/-- Op 24 rejects unsigned, non-active/non-wind-down, or zero-amount calls. -/
def DepositBufferRejectsUnsigned : Prop :=
  ∀ c pid dex mkt depositor srcTok mint vault tok rest sg ix,
    let ms := dex :: mkt :: depositor :: srcTok :: mint :: vault :: tok :: rest
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = IxOp.depositBuffer →
    (depositor.key ∉ sg ∨
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      (m0.status ≠ STATUS_ACTIVE ∧ m0.status ≠ STATUS_WINDDOWN) ∨
      (9 ≤ ix.size ∧ byteArrayReadU64 ix 1 = 0)) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

/-! ### Op 25: `WithdrawBuffer` Books, Auth & Solvency -/

/-- Any passing Op 25 (`IxOp.withdrawBuffer`) enforces non-zero `bufferAuth` signing,
    pinned `vault.key = d0.vaultPda ∧ mint.key = d0.quoteMint`, exact `Market.buffer` /
    `Dex.totalBuffer` / `Dex.vaultBalance` debits, 5-bucket `dexSolvent` preservation,
    unconditional non-target account frame, and classic-SPL vault debit / destination credit. -/
def WithdrawBufferBooksAndAuth : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → VaultLive c ms → pid ≠ splToken2022ProgId →
    0 < ix.size → byteArrayRead ix 0 = IxOp.withdrawBuffer →
    coreOk c pid ms sg ix = true →
    ∃ dex mkt bufAuth destTok mint vault tok rest d' m',
      ms = dex :: mkt :: bufAuth :: destTok :: mint :: vault :: tok :: rest ∧
      let amt := byteArrayReadU64 ix 1
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      0 < amt ∧ m0.dex = dex.key ∧
      m0.bufferAuth ≠ Pubkey.zero ∧ m0.bufferAuth = bufAuth.key ∧ bufAuth.key ∈ sg ∧
      vault.key = d0.vaultPda ∧ mint.key = d0.quoteMint ∧
      (tok.key = splTokenProgId ∨ tok.key = splToken2022ProgId) ∧
      (c.acctOrEmpty mint.key).owner = tok.key ∧ (c.acctOrEmpty vault.key).owner = tok.key ∧
      amt ≤ m0.buffer ∧ amt ≤ d0.totalBuffer ∧ amt ≤ d0.vaultBalance ∧
      (runCore c pid ms sg ix).accts dex.key = some d' ∧
      Dex.readBytes d'.data =
        { d0 with vaultBalance := d0.vaultBalance - amt, totalBuffer := d0.totalBuffer - amt } ∧
      (dexSolvent d0 → dexSolvent (Dex.readBytes d'.data)) ∧
      (runCore c pid ms sg ix).accts mkt.key = some m' ∧
      Market.readBytes m'.data = { m0 with buffer := m0.buffer - amt } ∧
      (∀ k a, k ≠ dex.key → k ≠ mkt.key → k ≠ vault.key → k ≠ destTok.key →
        c.accts k = some a →
        ∃ a', (runCore c pid ms sg ix).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) ∧
      (∀ k, k ≠ dex.key → k ≠ mkt.key → k ≠ vault.key → k ≠ destTok.key →
        c.accts k = none →
        ∀ a', (runCore c pid ms sg ix).accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0) ∧
      (tok.key = splTokenProgId →
        (∃ v', (runCore c pid ms sg ix).accts vault.key = some v' ∧
          amt.toNat ≤ (c.acctOrEmpty vault.key).splAmount.toNat ∧
          v'.splAmount = (c.acctOrEmpty vault.key).splAmount - amt) ∧
        (∃ dst', (runCore c pid ms sg ix).accts destTok.key = some dst' ∧
          (c.acctOrEmpty destTok.key).splAmount.toNat + amt.toNat < 2 ^ 64 ∧
          dst'.splAmount = (c.acctOrEmpty destTok.key).splAmount + amt) ∧
        (∀ k a, k ≠ dex.key → k ≠ mkt.key → k ≠ vault.key → k ≠ destTok.key →
          c.accts k = some a → (runCore c pid ms sg ix).accts k = some a))

/-- Op 25 rejects unsigned, zero-authority, wrong-authority, zero-amount, or over-buffer calls. -/
def WithdrawBufferRejectsUnauthorized : Prop :=
  ∀ c pid dex mkt bufAuth destTok mint vault tok rest sg ix,
    let ms := dex :: mkt :: bufAuth :: destTok :: mint :: vault :: tok :: rest
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = IxOp.withdrawBuffer →
    (bufAuth.key ∉ sg ∨
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      m0.bufferAuth = Pubkey.zero ∨ m0.bufferAuth ≠ bufAuth.key ∨
      (9 ≤ ix.size ∧ (byteArrayReadU64 ix 1 = 0 ∨ m0.buffer < byteArrayReadU64 ix 1))) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

/-! ### Op 21: `ClaimReward` Books, Auth & Solvency -/

/-- Any passing Op 21 (`IxOp.claimReward`) enforces non-zero `rewardRecipient` signing,
    pinned `vault.key = d0.vaultPda ∧ mint.key = d0.quoteMint`, exact `claimAmt` selection
    (`reqAmt == 0` claims full `rewardAccrued`), exact `Market.rewardAccrued` / `Dex.totalRewards`
    / `Dex.vaultBalance` debits, 5-bucket `dexSolvent` preservation, unconditional non-target
    account frame, and classic-SPL vault debit / destination credit. -/
def ClaimRewardBooksAndAuth : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → VaultLive c ms → pid ≠ splToken2022ProgId →
    0 < ix.size → byteArrayRead ix 0 = IxOp.claimReward →
    coreOk c pid ms sg ix = true →
    ∃ dex mkt rewAuth mint vault destTok tok rest d' m',
      ms = dex :: mkt :: rewAuth :: mint :: vault :: destTok :: tok :: rest ∧
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let reqAmt := byteArrayReadU64 ix 1
      let amt := if reqAmt == 0 then m0.rewardAccrued else reqAmt
      0 < amt ∧ m0.dex = dex.key ∧
      m0.rewardRecipient ≠ Pubkey.zero ∧ m0.rewardRecipient = rewAuth.key ∧ rewAuth.key ∈ sg ∧
      vault.key = d0.vaultPda ∧ mint.key = d0.quoteMint ∧
      (tok.key = splTokenProgId ∨ tok.key = splToken2022ProgId) ∧
      (c.acctOrEmpty mint.key).owner = tok.key ∧ (c.acctOrEmpty vault.key).owner = tok.key ∧
      amt ≤ m0.rewardAccrued ∧ amt ≤ d0.totalRewards ∧ amt ≤ d0.vaultBalance ∧
      (runCore c pid ms sg ix).accts dex.key = some d' ∧
      Dex.readBytes d'.data =
        { d0 with vaultBalance := d0.vaultBalance - amt, totalRewards := d0.totalRewards - amt } ∧
      (dexSolvent d0 → dexSolvent (Dex.readBytes d'.data)) ∧
      (runCore c pid ms sg ix).accts mkt.key = some m' ∧
      Market.readBytes m'.data = { m0 with rewardAccrued := m0.rewardAccrued - amt } ∧
      (∀ k a, k ≠ dex.key → k ≠ mkt.key → k ≠ vault.key → k ≠ destTok.key →
        c.accts k = some a →
        ∃ a', (runCore c pid ms sg ix).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) ∧
      (∀ k, k ≠ dex.key → k ≠ mkt.key → k ≠ vault.key → k ≠ destTok.key →
        c.accts k = none →
        ∀ a', (runCore c pid ms sg ix).accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0) ∧
      (tok.key = splTokenProgId →
        (∃ v', (runCore c pid ms sg ix).accts vault.key = some v' ∧
          amt.toNat ≤ (c.acctOrEmpty vault.key).splAmount.toNat ∧
          v'.splAmount = (c.acctOrEmpty vault.key).splAmount - amt) ∧
        (∃ dst', (runCore c pid ms sg ix).accts destTok.key = some dst' ∧
          (c.acctOrEmpty destTok.key).splAmount.toNat + amt.toNat < 2 ^ 64 ∧
          dst'.splAmount = (c.acctOrEmpty destTok.key).splAmount + amt) ∧
        (∀ k a, k ≠ dex.key → k ≠ mkt.key → k ≠ vault.key → k ≠ destTok.key →
          c.accts k = some a → (runCore c pid ms sg ix).accts k = some a))

/-- Op 21 rejects unsigned, zero-recipient, wrong-recipient, zero-claim, or over-accrued calls. -/
def ClaimRewardRejectsUnauthorized : Prop :=
  ∀ c pid dex mkt rewAuth mint vault destTok tok rest sg ix,
    let ms := dex :: mkt :: rewAuth :: mint :: vault :: destTok :: tok :: rest
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = IxOp.claimReward →
    (rewAuth.key ∉ sg ∨
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      m0.rewardRecipient = Pubkey.zero ∨ m0.rewardRecipient ≠ rewAuth.key ∨
      (9 ≤ ix.size ∧
        let reqAmt := byteArrayReadU64 ix 1
        let amt := if reqAmt == 0 then m0.rewardAccrued else reqAmt
        amt = 0 ∨ m0.rewardAccrued < amt)) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

/-! ### Concrete Outer-Existential Non-Vacuity Witnesses (Ops 9, 24, 25, 21) -/

def WithdrawInsuranceBooksAndAuthNV : Prop :=
  ∃ c pid dex mkt insAuth destTok mint vault d0 m0 v0 dst0 d' m' v' dst' amt,
    let ms := withdrawInsuranceMetas dex mkt insAuth destTok mint vault
    let ix := withdrawInsuranceIx amt
    LocalTxSetup c ms [insAuth] ix pid ∧ VaultLive c ms ∧ pid ≠ splToken2022ProgId ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.withdrawInsurance ∧ 0 < amt ∧
    c.accts dex = some d0 ∧ c.accts mkt = some m0 ∧
    c.accts vault = some v0 ∧ c.accts destTok = some dst0 ∧
    dexSolvent (Dex.readBytes d0.data) ∧
    coreOk c pid ms [insAuth] ix = true ∧
    (runCore c pid ms [insAuth] ix).accts dex = some d' ∧
    (runCore c pid ms [insAuth] ix).accts mkt = some m' ∧
    (runCore c pid ms [insAuth] ix).accts vault = some v' ∧
    (runCore c pid ms [insAuth] ix).accts destTok = some dst' ∧
    (Dex.readBytes d'.data).vaultBalance = (Dex.readBytes d0.data).vaultBalance - amt ∧
    (Dex.readBytes d'.data).totalInsurance = (Dex.readBytes d0.data).totalInsurance - amt ∧
    (Market.readBytes m'.data).insurance = (Market.readBytes m0.data).insurance - amt ∧
    v'.splAmount = v0.splAmount - amt ∧
    dst'.splAmount = dst0.splAmount + amt ∧
    dexSolvent (Dex.readBytes d'.data)

def WithdrawInsuranceRejectsUnauthorizedNV : Prop :=
  ∃ c pid dex mkt insAuth destTok mint vault m0 amt,
    let ms := withdrawInsuranceMetas dex mkt insAuth destTok mint vault
    let ix := withdrawInsuranceIx amt
    LocalTxSetup c ms [] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.withdrawInsurance ∧
    c.accts mkt = some m0 ∧ (Market.readBytes m0.data).insuranceAuth = insAuth ∧
    coreOk c pid ms [] ix = false ∧ (runCore c pid ms [] ix).accts = c.accts ∧
    coreOk c pid ms [insAuth] ix = true

def DepositBufferBooksAndSolvencyNV : Prop :=
  ∃ c pid dex mkt depositor srcTok mint vault d0 m0 src0 v0 d' m' src' v' amt,
    let ms := depositBufferMetas dex mkt depositor srcTok mint vault
    let ix := depositBufferIx amt
    LocalTxSetup c ms [depositor] ix pid ∧ VaultLive c ms ∧ pid ≠ splToken2022ProgId ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.depositBuffer ∧ 0 < amt ∧
    c.accts dex = some d0 ∧ c.accts mkt = some m0 ∧
    c.accts srcTok = some src0 ∧ c.accts vault = some v0 ∧
    dexSolvent (Dex.readBytes d0.data) ∧
    coreOk c pid ms [depositor] ix = true ∧
    (runCore c pid ms [depositor] ix).accts dex = some d' ∧
    (runCore c pid ms [depositor] ix).accts mkt = some m' ∧
    (runCore c pid ms [depositor] ix).accts srcTok = some src' ∧
    (runCore c pid ms [depositor] ix).accts vault = some v' ∧
    (Dex.readBytes d'.data).vaultBalance = (Dex.readBytes d0.data).vaultBalance + amt ∧
    (Dex.readBytes d'.data).totalBuffer = (Dex.readBytes d0.data).totalBuffer + amt ∧
    (Market.readBytes m'.data).buffer = (Market.readBytes m0.data).buffer + amt ∧
    src'.splAmount = src0.splAmount - amt ∧
    v'.splAmount = v0.splAmount + amt ∧
    dexSolvent (Dex.readBytes d'.data)

def DepositBufferRejectsUnsignedNV : Prop :=
  ∃ c pid dex mkt depositor srcTok mint vault m0 amt,
    let ms := depositBufferMetas dex mkt depositor srcTok mint vault
    let ix := depositBufferIx amt
    LocalTxSetup c ms [] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.depositBuffer ∧
    c.accts mkt = some m0 ∧ (Market.readBytes m0.data).status = STATUS_ACTIVE ∧
    coreOk c pid ms [] ix = false ∧ (runCore c pid ms [] ix).accts = c.accts ∧
    coreOk c pid ms [depositor] ix = true

def WithdrawBufferBooksAndAuthNV : Prop :=
  ∃ c pid dex mkt bufAuth destTok mint vault d0 m0 v0 dst0 d' m' v' dst' amt,
    let ms := withdrawBufferMetas dex mkt bufAuth destTok mint vault
    let ix := withdrawBufferIx amt
    LocalTxSetup c ms [bufAuth] ix pid ∧ VaultLive c ms ∧ pid ≠ splToken2022ProgId ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.withdrawBuffer ∧ 0 < amt ∧
    c.accts dex = some d0 ∧ c.accts mkt = some m0 ∧
    c.accts vault = some v0 ∧ c.accts destTok = some dst0 ∧
    dexSolvent (Dex.readBytes d0.data) ∧
    coreOk c pid ms [bufAuth] ix = true ∧
    (runCore c pid ms [bufAuth] ix).accts dex = some d' ∧
    (runCore c pid ms [bufAuth] ix).accts mkt = some m' ∧
    (runCore c pid ms [bufAuth] ix).accts vault = some v' ∧
    (runCore c pid ms [bufAuth] ix).accts destTok = some dst' ∧
    (Dex.readBytes d'.data).vaultBalance = (Dex.readBytes d0.data).vaultBalance - amt ∧
    (Dex.readBytes d'.data).totalBuffer = (Dex.readBytes d0.data).totalBuffer - amt ∧
    (Market.readBytes m'.data).buffer = (Market.readBytes m0.data).buffer - amt ∧
    v'.splAmount = v0.splAmount - amt ∧
    dst'.splAmount = dst0.splAmount + amt ∧
    dexSolvent (Dex.readBytes d'.data)

def WithdrawBufferRejectsUnauthorizedNV : Prop :=
  ∃ c pid dex mkt bufAuth destTok mint vault m0 amt,
    let ms := withdrawBufferMetas dex mkt bufAuth destTok mint vault
    let ix := withdrawBufferIx amt
    LocalTxSetup c ms [] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.withdrawBuffer ∧
    c.accts mkt = some m0 ∧ (Market.readBytes m0.data).bufferAuth = bufAuth ∧
    coreOk c pid ms [] ix = false ∧ (runCore c pid ms [] ix).accts = c.accts ∧
    coreOk c pid ms [bufAuth] ix = true

def ClaimRewardBooksAndAuthNV : Prop :=
  ∃ c pid dex mkt rewAuth mint vault destTok d0 m0 v0 dst0 d' m' v' dst' amt,
    let ms := claimRewardMetas dex mkt rewAuth mint vault destTok
    let ix := claimRewardIx amt
    LocalTxSetup c ms [rewAuth] ix pid ∧ VaultLive c ms ∧ pid ≠ splToken2022ProgId ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.claimReward ∧ 0 < amt ∧
    c.accts dex = some d0 ∧ c.accts mkt = some m0 ∧
    c.accts vault = some v0 ∧ c.accts destTok = some dst0 ∧
    dexSolvent (Dex.readBytes d0.data) ∧
    coreOk c pid ms [rewAuth] ix = true ∧
    (runCore c pid ms [rewAuth] ix).accts dex = some d' ∧
    (runCore c pid ms [rewAuth] ix).accts mkt = some m' ∧
    (runCore c pid ms [rewAuth] ix).accts vault = some v' ∧
    (runCore c pid ms [rewAuth] ix).accts destTok = some dst' ∧
    (Dex.readBytes d'.data).vaultBalance = (Dex.readBytes d0.data).vaultBalance - amt ∧
    (Dex.readBytes d'.data).totalRewards = (Dex.readBytes d0.data).totalRewards - amt ∧
    (Market.readBytes m'.data).rewardAccrued = (Market.readBytes m0.data).rewardAccrued - amt ∧
    v'.splAmount = v0.splAmount - amt ∧
    dst'.splAmount = dst0.splAmount + amt ∧
    dexSolvent (Dex.readBytes d'.data)

def ClaimRewardRejectsUnauthorizedNV : Prop :=
  ∃ c pid dex mkt rewAuth mint vault destTok m0 amt,
    let ms := claimRewardMetas dex mkt rewAuth mint vault destTok
    let ix := claimRewardIx amt
    LocalTxSetup c ms [] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.claimReward ∧
    c.accts mkt = some m0 ∧ (Market.readBytes m0.data).rewardRecipient = rewAuth ∧
    coreOk c pid ms [] ix = false ∧ (runCore c pid ms [] ix).accts = c.accts ∧
    coreOk c pid ms [rewAuth] ix = true

/-! ### Group Audit Bundle -/

def BufferAndInsPromises : Prop :=
  WithdrawInsuranceBooksAndAuth ∧ WithdrawInsuranceRejectsUnauthorized ∧
  DepositBufferBooksAndSolvency ∧ DepositBufferRejectsUnsigned ∧
  WithdrawBufferBooksAndAuth ∧ WithdrawBufferRejectsUnauthorized ∧
  ClaimRewardBooksAndAuth ∧ ClaimRewardRejectsUnauthorized ∧
  WithdrawInsuranceBooksAndAuthNV ∧ WithdrawInsuranceRejectsUnauthorizedNV ∧
  DepositBufferBooksAndSolvencyNV ∧ DepositBufferRejectsUnsignedNV ∧
  WithdrawBufferBooksAndAuthNV ∧ WithdrawBufferRejectsUnauthorizedNV ∧
  ClaimRewardBooksAndAuthNV ∧ ClaimRewardRejectsUnauthorizedNV

end Percolator.Core.Audit
