import Percolator.Core.Impl.Cash
import Percolator.Core.Audit.Withdraw
import Percolator.Core.Dispatch
import Percolator.Layout

/-!
# Percolator.Core.Audit.Cash

User-facing promises directly over REAL compiled `Percolator.Core.dispatch`
(`executeChainTxn c pid Percolator.Core.dispatch ms sg ix`) for Op 6
(`IxOp.depositCollateral`, `VaultOps.handleDepositCollateral`) and Op 8
(`IxOp.depositInsurance`, `VaultOps.handleDepositInsurance`), plus one strong
outer-existential (`∃`) non-vacuity witness per promise.
Scope: `runCore`/`coreOk` execute under `defaultCpiHandler` (classic SPL Token v1).
Token-2022 custody coverage tracks `#250`.
-/
namespace Percolator.Core.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl

/-! ### Promise 8: `DepositCollateral` Books, Auth & Solvency (Op 6) -/

/-- Any passing Op 6 (`IxOp.depositCollateral`) on REAL `Percolator.Core.dispatch` enforces
    `0 < amt`, `p0.dex = dex.key`, `owner.key ∈ sg`, `vault.key = d0.vaultPda`,
    `mint.key = d0.quoteMint`, non-wrapping credit bounds, exact `PortfolioHeader.capital` /
    `Dex.totalCapital` / `Dex.vaultBalance` credits (leaving all 8 portfolio legs untouched),
    5-bucket `dexSolvent` preservation, and (for SPL Token v1) source-token authority matching
    SPL Token v1 delegate-precedence (`(splOwner = owner.key ∧ (splDelegateOpt ≠ 1 ∨ splDelegate ≠ owner.key)) ∨
    (splDelegateOpt = 1 ∧ splDelegate = owner.key ∧ amt ≤ splDelegatedAmount)`),
    `srcTok` debit, `vault` credit, and full non-interference on all other accounts. -/
def DepositCollateralBooksAndOwner : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → VaultLive c ms → pid ≠ splToken2022ProgId →
    0 < ix.size → byteArrayRead ix 0 = IxOp.depositCollateral →
    coreOk c pid ms sg ix = true →
    ∃ dex pfl owner srcTok mint vault tok rest d' p',
      ms = dex :: pfl :: owner :: srcTok :: mint :: vault :: tok :: rest ∧
      let amt := byteArrayReadU64 ix 1
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let p0 := PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data
      0 < amt ∧ p0.dex = dex.key ∧ owner.key ∈ sg ∧
      vault.key = d0.vaultPda ∧ mint.key = d0.quoteMint ∧
      p0.capital.toNat + amt.toNat < 2 ^ 64 ∧
      d0.totalCapital.toNat + amt.toNat < 2 ^ 64 ∧
      d0.vaultBalance.toNat + amt.toNat < 2 ^ 64 ∧
      (runCore c pid ms sg ix).accts dex.key = some d' ∧
      Dex.readBytes d'.data =
        { d0 with vaultBalance := d0.vaultBalance + amt, totalCapital := d0.totalCapital + amt } ∧
      (dexSolvent d0 → dexSolvent (Dex.readBytes d'.data)) ∧
      (runCore c pid ms sg ix).accts pfl.key = some p' ∧
      PortfolioHeader.readBytes p'.data = { p0 with capital := p0.capital + amt } ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → legAt p'.data j = legAt (c.acctOrEmpty pfl.key).data j) ∧
      (tok.key = splTokenProgId →
        (((c.acctOrEmpty srcTok.key).splOwner = owner.key ∧
          ((c.acctOrEmpty srcTok.key).splDelegateOpt ≠ 1 ∨
           (c.acctOrEmpty srcTok.key).splDelegate ≠ owner.key)) ∨
          ((c.acctOrEmpty srcTok.key).splDelegateOpt = 1 ∧
           (c.acctOrEmpty srcTok.key).splDelegate = owner.key ∧
           amt ≤ (c.acctOrEmpty srcTok.key).splDelegatedAmount)) ∧
        (∃ src', (runCore c pid ms sg ix).accts srcTok.key = some src' ∧
          amt.toNat ≤ (c.acctOrEmpty srcTok.key).splAmount.toNat ∧
          src'.splAmount = (c.acctOrEmpty srcTok.key).splAmount - amt) ∧
        (∃ v', (runCore c pid ms sg ix).accts vault.key = some v' ∧
          (c.acctOrEmpty vault.key).splAmount.toNat + amt.toNat < 2 ^ 64 ∧
          v'.splAmount = (c.acctOrEmpty vault.key).splAmount + amt) ∧
        (∀ k a, k ≠ dex.key → k ≠ pfl.key → k ≠ srcTok.key → k ≠ vault.key →
          c.accts k = some a → (runCore c pid ms sg ix).accts k = some a))

/-! ### Promise 9: `DepositCollateral` Rejects Unsigned / Zero-Amount Calls (Op 6) -/

def DepositCollateralRejectsUnsigned : Prop :=
  ∀ c pid dex pfl owner srcTok mint vault tok rest sg ix,
    let ms := dex :: pfl :: owner :: srcTok :: mint :: vault :: tok :: rest
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = IxOp.depositCollateral →
    (owner.key ∉ sg ∨ (9 ≤ ix.size ∧ byteArrayReadU64 ix 1 = 0)) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

/-! ### Promise 10: `DepositInsurance` Books & Solvency (Op 8) -/

/-- Any passing Op 8 (`IxOp.depositInsurance`) on REAL `Percolator.Core.dispatch` enforces
    `0 < amt`, `m0.dex = dex.key`, `m0.status = STATUS_ACTIVE ∨ m0.status = STATUS_WINDDOWN`,
    `depositor.key ∈ sg`, `vault.key = d0.vaultPda`, `mint.key = d0.quoteMint`, non-wrapping
    credit bounds, exact `Market.insurance` / `Dex.totalInsurance` / `Dex.vaultBalance`
    credits, 5-bucket `dexSolvent` preservation, and (for SPL Token v1) `srcTok` authority matching
    SPL Token v1 delegate-precedence (`(splOwner = depositor.key ∧ (splDelegateOpt ≠ 1 ∨ splDelegate ≠ depositor.key)) ∨
    (splDelegateOpt = 1 ∧ splDelegate = depositor.key ∧ amt ≤ splDelegatedAmount)`),
    `srcTok` debit, `vault` credit, and full non-interference. -/
def DepositInsuranceBooksAndSolvency : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → VaultLive c ms → pid ≠ splToken2022ProgId →
    0 < ix.size → byteArrayRead ix 0 = IxOp.depositInsurance →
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
      m0.insurance.toNat + amt.toNat < 2 ^ 64 ∧
      d0.totalInsurance.toNat + amt.toNat < 2 ^ 64 ∧
      d0.vaultBalance.toNat + amt.toNat < 2 ^ 64 ∧
      (runCore c pid ms sg ix).accts dex.key = some d' ∧
      Dex.readBytes d'.data =
        { d0 with vaultBalance := d0.vaultBalance + amt, totalInsurance := d0.totalInsurance + amt } ∧
      (dexSolvent d0 → dexSolvent (Dex.readBytes d'.data)) ∧
      (runCore c pid ms sg ix).accts mkt.key = some m' ∧
      Market.readBytes m'.data = { m0 with insurance := m0.insurance + amt } ∧
      (tok.key = splTokenProgId →
        (((c.acctOrEmpty srcTok.key).splOwner = depositor.key ∧
          ((c.acctOrEmpty srcTok.key).splDelegateOpt ≠ 1 ∨
           (c.acctOrEmpty srcTok.key).splDelegate ≠ depositor.key)) ∨
          ((c.acctOrEmpty srcTok.key).splDelegateOpt = 1 ∧
           (c.acctOrEmpty srcTok.key).splDelegate = depositor.key ∧
           amt ≤ (c.acctOrEmpty srcTok.key).splDelegatedAmount)) ∧
        (∃ src', (runCore c pid ms sg ix).accts srcTok.key = some src' ∧
          amt.toNat ≤ (c.acctOrEmpty srcTok.key).splAmount.toNat ∧
          src'.splAmount = (c.acctOrEmpty srcTok.key).splAmount - amt) ∧
        (∃ v', (runCore c pid ms sg ix).accts vault.key = some v' ∧
          (c.acctOrEmpty vault.key).splAmount.toNat + amt.toNat < 2 ^ 64 ∧
          v'.splAmount = (c.acctOrEmpty vault.key).splAmount + amt) ∧
        (∀ k a, k ≠ dex.key → k ≠ mkt.key → k ≠ srcTok.key → k ≠ vault.key →
          c.accts k = some a → (runCore c pid ms sg ix).accts k = some a))

/-! ### Promise 11: `DepositInsurance` Rejects Unsigned / Zero-Amount Calls (Op 8) -/

def DepositInsuranceRejectsUnsigned : Prop :=
  ∀ c pid dex mkt depositor srcTok mint vault tok rest sg ix,
    let ms := dex :: mkt :: depositor :: srcTok :: mint :: vault :: tok :: rest
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = IxOp.depositInsurance →
    (depositor.key ∉ sg ∨ (9 ≤ ix.size ∧ byteArrayReadU64 ix 1 = 0)) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

/-! ### Concrete Outer-Existential Non-Vacuity Witnesses (Ops 6 & 8) -/

def DepositCollateralBooksAndOwnerNV : Prop :=
  ∃ c pid dex pfl owner srcTok mint vault d0 p0 src0 v0 d' p' src' v' amt,
    let ms := depositCollateralMetas dex pfl owner srcTok mint vault
    let ix := depositCollateralIx amt
    LocalTxSetup c ms [owner] ix pid ∧ VaultLive c ms ∧ pid ≠ splToken2022ProgId ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.depositCollateral ∧ 0 < amt ∧
    c.accts dex = some d0 ∧ c.accts pfl = some p0 ∧
    c.accts srcTok = some src0 ∧ c.accts vault = some v0 ∧
    dexSolvent (Dex.readBytes d0.data) ∧
    coreOk c pid ms [owner] ix = true ∧
    (runCore c pid ms [owner] ix).accts dex = some d' ∧
    (runCore c pid ms [owner] ix).accts pfl = some p' ∧
    (runCore c pid ms [owner] ix).accts srcTok = some src' ∧
    (runCore c pid ms [owner] ix).accts vault = some v' ∧
    (Dex.readBytes d'.data).vaultBalance = (Dex.readBytes d0.data).vaultBalance + amt ∧
    (Dex.readBytes d'.data).totalCapital = (Dex.readBytes d0.data).totalCapital + amt ∧
    (PortfolioHeader.readBytes p'.data).capital = (PortfolioHeader.readBytes p0.data).capital + amt ∧
    src'.splAmount = src0.splAmount - amt ∧
    v'.splAmount = v0.splAmount + amt ∧
    dexSolvent (Dex.readBytes d'.data)

def DepositCollateralRejectsUnsignedNV : Prop :=
  ∃ c pid dex pfl owner srcTok mint vault p0 amt,
    let ms := depositCollateralMetas dex pfl owner srcTok mint vault
    let ix := depositCollateralIx amt
    LocalTxSetup c ms [] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.depositCollateral ∧
    c.accts pfl = some p0 ∧ (PortfolioHeader.readBytes p0.data).dex = dex ∧
    coreOk c pid ms [] ix = false ∧ (runCore c pid ms [] ix).accts = c.accts ∧
    coreOk c pid ms [owner] ix = true

def DepositInsuranceBooksAndSolvencyNV : Prop :=
  ∃ c pid dex mkt depositor srcTok mint vault d0 m0 src0 v0 d' m' src' v' amt,
    let ms := depositInsuranceMetas dex mkt depositor srcTok mint vault
    let ix := depositInsuranceIx amt
    LocalTxSetup c ms [depositor] ix pid ∧ VaultLive c ms ∧ pid ≠ splToken2022ProgId ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.depositInsurance ∧ 0 < amt ∧
    c.accts dex = some d0 ∧ c.accts mkt = some m0 ∧
    c.accts srcTok = some src0 ∧ c.accts vault = some v0 ∧
    dexSolvent (Dex.readBytes d0.data) ∧
    coreOk c pid ms [depositor] ix = true ∧
    (runCore c pid ms [depositor] ix).accts dex = some d' ∧
    (runCore c pid ms [depositor] ix).accts mkt = some m' ∧
    (runCore c pid ms [depositor] ix).accts srcTok = some src' ∧
    (runCore c pid ms [depositor] ix).accts vault = some v' ∧
    (Dex.readBytes d'.data).vaultBalance = (Dex.readBytes d0.data).vaultBalance + amt ∧
    (Dex.readBytes d'.data).totalInsurance = (Dex.readBytes d0.data).totalInsurance + amt ∧
    (Market.readBytes m'.data).insurance = (Market.readBytes m0.data).insurance + amt ∧
    src'.splAmount = src0.splAmount - amt ∧
    v'.splAmount = v0.splAmount + amt ∧
    dexSolvent (Dex.readBytes d'.data)

def DepositInsuranceRejectsUnsignedNV : Prop :=
  ∃ c pid dex mkt depositor srcTok mint vault m0 amt,
    let ms := depositInsuranceMetas dex mkt depositor srcTok mint vault
    let ix := depositInsuranceIx amt
    LocalTxSetup c ms [] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.depositInsurance ∧
    c.accts mkt = some m0 ∧ (Market.readBytes m0.data).dex = dex ∧
    coreOk c pid ms [] ix = false ∧ (runCore c pid ms [] ix).accts = c.accts ∧
    coreOk c pid ms [depositor] ix = true

end Percolator.Core.Audit
