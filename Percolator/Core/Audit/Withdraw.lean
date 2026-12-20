import Percolator.Core.Impl.Withdraw
import Percolator.Core.Dispatch
import Percolator.Layout

/-!
# Percolator.Core.Audit.Withdraw

User-facing promises directly over REAL compiled `Percolator.Core.dispatch`
(`executeChainTxn c pid Percolator.Core.dispatch ms sg ix`) for Op 7
(`IxOp.withdrawCollateral`, `VaultOps.handleWithdrawCollateral`), plus one strong
outer-existential (`∃`) non-vacuity witness per promise.
Scope: `runCore`/`coreOk` execute under `defaultCpiHandler` (classic SPL Token v1).
Token-2022 custody coverage tracks `#250`.
-/
namespace Percolator.Core.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl

abbrev runCore (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : Chain :=
  executeChainTxn c pid Percolator.Core.dispatch ms sg ix

abbrev coreOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : Bool :=
  Contract.succeeded (Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid))

abbrev Live (c : Chain) (ms : List TxAccMeta) : Prop :=
  ∀ k, metaIsWritable ms k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0

abbrev VaultLive (c : Chain) (ms : List TxAccMeta) : Prop :=
  Live c ms ∧
  ∀ k, metaIsWritable ms k = true → ∀ a, c.accts k = some a →
    a.owner = splTokenProgId → a.data.size = 165 → a.splIsNative ≠ 0 → a.splAmount < a.lamports

/-- SPL Token v1 transfer authority check matching `Runtime.lean` delegate-precedence:
    either owner (when not also the active delegate) or active delegate within allowance. -/
abbrev splV1AuthOk (src : ChainAcct) (auth : Pubkey) (amt : UInt64) : Prop :=
  (src.splOwner = auth ∧ (src.splDelegateOpt ≠ 1 ∨ src.splDelegate ≠ auth)) ∨
    (src.splDelegateOpt = 1 ∧ src.splDelegate = auth ∧ amt ≤ src.splDelegatedAmount)

/-! ### Promise 5: `WithdrawCollateral` Books, Owner-Auth & Solvency (Op 7) -/

def WithdrawCollateralBooksAndOwner : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → VaultLive c ms → pid ≠ splToken2022ProgId →
    0 < ix.size → byteArrayRead ix 0 = IxOp.withdrawCollateral →
    coreOk c pid ms sg ix = true →
    ∃ dex pfl owner destTok mint vault tok rest d' p',
      ms = dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest ∧
      let amt := byteArrayReadU64 ix 1
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let p0 := PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data
      0 < amt ∧ p0.owner = owner.key ∧ owner.key ∈ sg ∧
      vault.key = d0.vaultPda ∧ mint.key = d0.quoteMint ∧
      amt ≤ p0.capital ∧ amt ≤ d0.totalCapital ∧ amt ≤ d0.vaultBalance ∧
      p0.totalIm.toNat ≤ (p0.capital - amt).toNat + p0.totalLockedMm.toNat ∧
      (runCore c pid ms sg ix).accts dex.key = some d' ∧
      Dex.readBytes d'.data =
        { d0 with vaultBalance := d0.vaultBalance - amt, totalCapital := d0.totalCapital - amt } ∧
      (dexSolvent d0 → dexSolvent (Dex.readBytes d'.data)) ∧
      (runCore c pid ms sg ix).accts pfl.key = some p' ∧
      PortfolioHeader.readBytes p'.data = { p0 with capital := p0.capital - amt } ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → legAt p'.data j = legAt (c.acctOrEmpty pfl.key).data j) ∧
      (∀ k a, k ≠ dex.key → k ≠ pfl.key → k ≠ vault.key → k ≠ destTok.key →
        c.accts k = some a →
        ∃ a', (runCore c pid ms sg ix).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) ∧
      (∀ k, k ≠ dex.key → k ≠ pfl.key → k ≠ vault.key → k ≠ destTok.key →
        c.accts k = none →
        ∀ a', (runCore c pid ms sg ix).accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0) ∧
      (tok.key = splTokenProgId →
        (∃ v', (runCore c pid ms sg ix).accts vault.key = some v' ∧
          amt.toNat ≤ (c.acctOrEmpty vault.key).splAmount.toNat ∧
          v'.splAmount = (c.acctOrEmpty vault.key).splAmount - amt) ∧
        (∃ dst', (runCore c pid ms sg ix).accts destTok.key = some dst' ∧
          (c.acctOrEmpty destTok.key).splAmount.toNat + amt.toNat < 2 ^ 64 ∧
          dst'.splAmount = (c.acctOrEmpty destTok.key).splAmount + amt) ∧
        (∀ k a, k ≠ dex.key → k ≠ pfl.key → k ≠ vault.key → k ≠ destTok.key →
          c.accts k = some a → (runCore c pid ms sg ix).accts k = some a))

/-! ### Promise 6: `WithdrawCollateral` IM Safety at Current Marks (Op 7) -/

def WithdrawCollateralIMAtCurrentMarks : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → VaultLive c ms → pid ≠ splToken2022ProgId →
    0 < ix.size → byteArrayRead ix 0 = IxOp.withdrawCollateral →
    coreOk c pid ms sg ix = true →
    ∃ dex pfl owner destTok mint vault tok rest,
      ms = dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest ∧
      let amt := byteArrayReadU64 ix 1
      let pData := (c.acctOrEmpty pfl.key).data
      let p0 := PortfolioHeader.readBytes pData
      (∀ j : Nat, j < MAX_LEGS.toNat → isOpenLeg (legAt pData j) = true →
        (legAt pData j).cachedIm.toNat =
          legExpIm (legAt pData j) (Market.readBytes (c.acctOrEmpty (legAt pData j).market).data)) ∧
      (sumOpenCachedIm pData ≤ p0.totalIm.toNat →
        sumOpenExpIm c pData ≤ (p0.capital - amt).toNat + p0.totalLockedMm.toNat)

/-! ### Promise 7: `WithdrawCollateral` Rejects Unsigned / Underfunded / Margin-Short Calls (Op 7) -/

def WithdrawCollateralRejectsUnsigned : Prop :=
  ∀ c pid dex pfl owner destTok mint vault tok rest sg ix,
    let ms := dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = IxOp.withdrawCollateral →
    (owner.key ∉ sg ∨
      (9 ≤ ix.size ∧
        let amt := byteArrayReadU64 ix 1
        let p0 := PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data
        amt = 0 ∨ p0.capital < amt ∨ (p0.capital - amt).toNat + p0.totalLockedMm.toNat < p0.totalIm.toNat)) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

/-! ### Concrete Outer-Existential Non-Vacuity Witnesses (Op 7) -/

def WithdrawCollateralBooksAndOwnerNV : Prop :=
  ∃ c pid dex pfl owner destTok mint vault d0 p0 v0 dst0 d' p' v' dst' amt,
    let ms := withdrawMetas dex pfl owner destTok mint vault
    let ix := withdrawIx amt
    LocalTxSetup c ms [owner] ix pid ∧ VaultLive c ms ∧ pid ≠ splToken2022ProgId ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.withdrawCollateral ∧ 0 < amt ∧
    c.accts dex = some d0 ∧ c.accts pfl = some p0 ∧
    c.accts vault = some v0 ∧ c.accts destTok = some dst0 ∧
    dexSolvent (Dex.readBytes d0.data) ∧
    coreOk c pid ms [owner] ix = true ∧
    (runCore c pid ms [owner] ix).accts dex = some d' ∧
    (runCore c pid ms [owner] ix).accts pfl = some p' ∧
    (runCore c pid ms [owner] ix).accts vault = some v' ∧
    (runCore c pid ms [owner] ix).accts destTok = some dst' ∧
    (Dex.readBytes d'.data).vaultBalance = (Dex.readBytes d0.data).vaultBalance - amt ∧
    (Dex.readBytes d'.data).totalCapital = (Dex.readBytes d0.data).totalCapital - amt ∧
    (PortfolioHeader.readBytes p'.data).capital = (PortfolioHeader.readBytes p0.data).capital - amt ∧
    v'.splAmount = v0.splAmount - amt ∧
    dst'.splAmount = dst0.splAmount + amt ∧
    dexSolvent (Dex.readBytes d'.data)

def WithdrawCollateralIMAtCurrentMarksNV : Prop :=
  ∃ c pid dex pfl owner destTok mint vault mkt d0 p0 m0 p' amt,
    let ms := withdrawMetas dex pfl owner destTok mint vault splTokenProgId [mkt]
    let ix := withdrawIx amt
    LocalTxSetup c ms [owner] ix pid ∧ VaultLive c ms ∧ pid ≠ splToken2022ProgId ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.withdrawCollateral ∧ 0 < amt ∧
    c.accts dex = some d0 ∧ c.accts pfl = some p0 ∧ c.accts mkt = some m0 ∧
    2800 ≤ (Market.readBytes m0.data).mmBps.toNat ∧
    isOpenLeg (legAt p0.data 0) = true ∧ (legAt p0.data 0).market = mkt ∧
    0 < sumOpenExpIm c p0.data ∧
    sumOpenCachedIm p0.data ≤ (PortfolioHeader.readBytes p0.data).totalIm.toNat ∧
    coreOk c pid ms [owner] ix = true ∧
    (runCore c pid ms [owner] ix).accts pfl = some p' ∧
    sumOpenExpIm c p0.data ≤
      (PortfolioHeader.readBytes p'.data).capital.toNat +
      (PortfolioHeader.readBytes p0.data).totalLockedMm.toNat

def WithdrawCollateralRejectsUnsignedNV : Prop :=
  ∃ c pid dex pfl owner destTok mint vault mkt p0 amt,
    let ms := withdrawMetas dex pfl owner destTok mint vault splTokenProgId [mkt]
    let ix := withdrawIx amt
    LocalTxSetup c ms [] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.withdrawCollateral ∧
    c.accts pfl = some p0 ∧ (PortfolioHeader.readBytes p0.data).owner = owner ∧
    coreOk c pid ms [] ix = false ∧ (runCore c pid ms [] ix).accts = c.accts ∧
    coreOk c pid ms [owner] ix = true

end Percolator.Core.Audit
