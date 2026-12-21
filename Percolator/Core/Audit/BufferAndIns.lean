import Percolator.Core.Audit.Withdraw
import Percolator.Core.Impl.VaultPayoutsDsl
import LeanSVM.Svm.DeclExt

/-!
# Percolator.Core.Audit.BufferAndIns

Concise user-facing promises + `*NV` witnesses over REAL compiled `Percolator.Core.dispatch` for
the 4 live `#128` DSL market vault ops — Op 9 (`withdrawInsuranceHandler`), Op 24
(`depositBufferHandler`), Op 25 (`withdrawBufferHandler`), and Op 21 (`claimRewardHandler`) —
expressed via the unified vault combinators in `Audit.Withdraw`, plus `#34` self-authority
(`auth = vault`) exact forward + backward (`iff`) SPL settlement promises for Ops 9, 25, and 21.
-/
namespace Percolator.Core.Audit

open LeanSVM LeanSVM.Svm.DeclExt LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.DslSplForward LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl

/-- Canonical slot-index map for Ops 9/25 (`isReward = false`, `VaultTransferAccs`) and
    Op 21 (`isReward = true`, `RewardTransferAccs`). -/
def payoutSlotIdx (isReward : Bool) {n : Nat} (h : 7 ≤ n) : VaultSlot → Fin n
  | .dex     => ⟨0, by omega⟩
  | .state   => ⟨1, by omega⟩
  | .auth    => ⟨2, by omega⟩
  | .tok     => if isReward then ⟨5, by omega⟩ else ⟨3, by omega⟩
  | .mint    => if isReward then ⟨3, by omega⟩ else ⟨4, by omega⟩
  | .vault   => if isReward then ⟨4, by omega⟩ else ⟨5, by omega⟩
  | .tokProg => ⟨6, by omega⟩

/-- `VerifiedCpiHandler2` view of `payoutHandler` (SPL Token v1 `splAfter payoutSplCall`). -/
def payoutV1Handler (authOff stateBucketOff dexBucketOff : UInt64) (allowZeroAll : Bool) :
    VerifiedCpiHandler2 VaultSlot 9 PayoutRead (UInt64 × UInt64 × UInt64) where
  first    := .state
  second   := .dex
  specs    := []
  distinct := []
  read     := (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).read
  compute  := (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).compute
  fields₁  := (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).fields₁
  fields₂  := (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).fields₂
  after    := splAfter payoutSplCall

/-- `VerifiedCpiEffectHandler` view of `payoutHandler` for dynamic SPL v1 ∨ Token-2022
    165B / 170B `ImmutableOwner` ATA settlement (`#34`). -/
def payoutEffHandler (authOff stateBucketOff dexBucketOff : UInt64)
    (allowZeroAll allowKyc : Bool) :
    VerifiedCpiEffectHandler VaultSlot 9 PayoutRead (UInt64 × UInt64 × UInt64) where
  first    := .state
  second   := .dex
  specs    := []
  distinct := []
  read     := (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).read
  compute  := (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).compute
  fields₁  := (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).fields₁
  fields₂  := (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).fields₂
  effect   := .splTransfer2022 payoutSplCall allowKyc

/-- Classic SPL Token v1 self-authority (`auth = vault`) token-account & PDA preconditions
    matching `SplChainPreV1SelfAuth payoutSplCall` (zero proof-only imports). -/
structure PayoutV1Pre (x : Query.Inputs VaultSlot) (v : PayoutRead) (pid : Pubkey) : Prop where
  tokKey        : x.key .tokProg = splTokenProgId
  srcOwn        : (x.acct .vault).owner = splTokenProgId
  dstOwn        : (x.acct .tok).owner = splTokenProgId
  mintOwn       : (x.acct .mint).owner = splTokenProgId
  srcSz         : (x.acct .vault).data.size = 165
  dstSz         : (x.acct .tok).data.size = 165
  mintSz        : (x.acct .mint).data.size = 82
  mintInit      : byteArrayRead (x.acct .mint).data 45 = 1
  mintDec       : byteArrayRead (x.acct .mint).data 44 = v.decimals
  srcState      : byteArrayRead (x.acct .vault).data 108 = 1
  dstState      : byteArrayRead (x.acct .tok).data 108 = 1
  srcNotNative  : byteArrayReadU32 (x.acct .vault).data 109 = 0
  dstNotNative  : byteArrayReadU32 (x.acct .tok).data 109 = 0
  srcMint       : byteArrayReadPubkey (x.acct .vault).data 0 = x.key .mint
  dstMint       : byteArrayReadPubkey (x.acct .tok).data 0 = x.key .mint
  srcSelfAuth   : byteArrayReadPubkey (x.acct .vault).data 32 = x.key .vault
  srcNotDelAuth : byteArrayReadU32 (x.acct .vault).data 72 = 1 →
    byteArrayReadPubkey (x.acct .vault).data 76 ≠ x.key .vault
  srcNonExec    : (x.acct .vault).executable = false
  dstNonExec    : (x.acct .tok).executable = false
  pdaOk         :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (x.key .dex) v.bump) (pubkeyToBytes pid) =
      pubkeyToBytes (x.key .vault) ∧
    ed25519IsOffCurve (x.key .vault) = true

/-- Exact `#34` self-authority (`auth = vault`) forward + backward (`iff`) SPL Token v1
    settlement promise over REAL compiled `Percolator.Core.dispatch`. -/
def PayoutSplV1Iff (op : UInt8) (authOff stateBucketOff dexBucketOff : UInt64)
    (allowZeroAll isReward : Bool) : Prop :=
  ∀ c pid ms sg ix (hLen : 7 ≤ ms.length) (pda : Pubkey → Pubkey → Prop),
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = op →
    let idx := payoutSlotIdx isReward hLen
    let x := Query.inputs c ms sg ix pid idx
    let h := payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll
    (∀ a k, payoutSplCall.auth.pdaPred x a pid k → pda pid k) →
    (∀ v res fs₁ fs₂, h.eval x 0 = .ok (v, res, fs₁, fs₂) → PayoutV1Pre x v pid) →
    let s : Scope := ⟨pid, ms, sg⟩
    let P := SplModelPred h payoutSplCall x 0 s pda
    (coreOk c pid ms sg ix = true ↔ P) ∧
    (coreOk c pid ms sg ix = false ↔ ¬ P) ∧
    (¬ P → (runCore c pid ms sg ix).accts = c.accts) ∧
    (P → (runCore c pid ms sg ix).accts = (h.splModel payoutSplCall x 0 c.acctOrEmpty).commit s c)

abbrev withdrawInsuranceMetas := vault7Metas
def withdrawInsuranceIx (amount : UInt64) : ByteArray := amountIx IxOp.withdrawInsurance amount
abbrev depositBufferMetas := vault7Metas
def depositBufferIx (amount : UInt64) : ByteArray := amountIx IxOp.depositBuffer amount
abbrev withdrawBufferMetas := vault7Metas
def withdrawBufferIx (amount : UInt64) : ByteArray := amountIx IxOp.withdrawBuffer amount

def claimRewardMetas (dex mkt rewAuth mint vault destTok : Pubkey)
    (tokProg : Pubkey := splTokenProgId) : List TxAccMeta :=
  [⟨dex, true⟩, ⟨mkt, true⟩, ⟨rewAuth, false⟩, ⟨mint, false⟩, ⟨vault, true⟩, ⟨destTok, true⟩, ⟨tokProg, false⟩]

def claimRewardIx (reqAmt : UInt64) : ByteArray := amountIx IxOp.claimReward reqAmt

abbrev rewardVaultMs (dex st auth dst mint vlt tok : TxAccMeta) (rest : List TxAccMeta) : List TxAccMeta :=
  dex :: st :: auth :: mint :: vlt :: dst :: tok :: rest

def WithdrawInsuranceBooksAndAuth : Prop :=
  VaultTransferPromise IxOp.withdrawInsurance false stdVaultMs (fun _ ix => byteArrayReadU64 ix 1)
    (fun dexKey auth mData amt =>
      let m0 := Market.readBytes mData
      m0.dex = dexKey ∧ m0.insuranceAuth ≠ Pubkey.zero ∧ m0.insuranceAuth = auth ∧ amt ≤ m0.insurance)
    (fun d0 amt => amt ≤ d0.totalInsurance)
    (fun d0 amt => { d0 with vaultBalance := d0.vaultBalance - amt, totalInsurance := d0.totalInsurance - amt })
    (fun m0Data m'Data amt =>
      Market.readBytes m'Data =
        { Market.readBytes m0Data with insurance := (Market.readBytes m0Data).insurance - amt }) ∧
  PayoutSplV1Iff IxOp.withdrawInsurance Market.insuranceAuthOff Market.insuranceOff
    Dex.totalInsuranceOff false false

def WithdrawInsuranceRejectsUnauthorized : Prop :=
  VaultRejectPromise IxOp.withdrawInsurance stdVaultMs fun auth mData ix sg =>
    auth ∉ sg ∨
      let m0 := Market.readBytes mData
      m0.insuranceAuth = Pubkey.zero ∨ m0.insuranceAuth ≠ auth ∨
      (9 ≤ ix.size ∧ (byteArrayReadU64 ix 1 = 0 ∨ m0.insurance < byteArrayReadU64 ix 1))

def DepositBufferBooksAndSolvency : Prop :=
  VaultTransferPromise IxOp.depositBuffer true stdVaultMs (fun _ ix => byteArrayReadU64 ix 1)
    (fun dexKey _ mData amt =>
      let m0 := Market.readBytes mData
      m0.dex = dexKey ∧ (m0.status = STATUS_ACTIVE ∨ m0.status = STATUS_WINDDOWN) ∧
      m0.buffer.toNat + amt.toNat < 2 ^ 64)
    (fun d0 amt => d0.totalBuffer.toNat + amt.toNat < 2 ^ 64)
    (fun d0 amt => { d0 with vaultBalance := d0.vaultBalance + amt, totalBuffer := d0.totalBuffer + amt })
    (fun m0Data m'Data amt =>
      Market.readBytes m'Data =
        { Market.readBytes m0Data with buffer := (Market.readBytes m0Data).buffer + amt })

def DepositBufferRejectsUnsigned : Prop :=
  VaultRejectPromise IxOp.depositBuffer stdVaultMs fun auth mData ix sg =>
    auth ∉ sg ∨
      let m0 := Market.readBytes mData
      (m0.status ≠ STATUS_ACTIVE ∧ m0.status ≠ STATUS_WINDDOWN) ∨
      (9 ≤ ix.size ∧ byteArrayReadU64 ix 1 = 0)

def WithdrawBufferBooksAndAuth : Prop :=
  VaultTransferPromise IxOp.withdrawBuffer false stdVaultMs (fun _ ix => byteArrayReadU64 ix 1)
    (fun dexKey auth mData amt =>
      let m0 := Market.readBytes mData
      m0.dex = dexKey ∧ m0.bufferAuth ≠ Pubkey.zero ∧ m0.bufferAuth = auth ∧ amt ≤ m0.buffer)
    (fun d0 amt => amt ≤ d0.totalBuffer)
    (fun d0 amt => { d0 with vaultBalance := d0.vaultBalance - amt, totalBuffer := d0.totalBuffer - amt })
    (fun m0Data m'Data amt =>
      Market.readBytes m'Data =
        { Market.readBytes m0Data with buffer := (Market.readBytes m0Data).buffer - amt }) ∧
  PayoutSplV1Iff IxOp.withdrawBuffer Market.bufferAuthOff Market.bufferOff
    Dex.totalBufferOff false false

def WithdrawBufferRejectsUnauthorized : Prop :=
  VaultRejectPromise IxOp.withdrawBuffer stdVaultMs fun auth mData ix sg =>
    auth ∉ sg ∨
      let m0 := Market.readBytes mData
      m0.bufferAuth = Pubkey.zero ∨ m0.bufferAuth ≠ auth ∨
      (9 ≤ ix.size ∧ (byteArrayReadU64 ix 1 = 0 ∨ m0.buffer < byteArrayReadU64 ix 1))

def ClaimRewardBooksAndAuth : Prop :=
  VaultTransferPromise IxOp.claimReward false rewardVaultMs
    (fun mData ix =>
      let req := byteArrayReadU64 ix 1
      if req == 0 then (Market.readBytes mData).rewardAccrued else req)
    (fun dexKey auth mData amt =>
      let m0 := Market.readBytes mData
      m0.dex = dexKey ∧ m0.rewardRecipient ≠ Pubkey.zero ∧ m0.rewardRecipient = auth ∧ amt ≤ m0.rewardAccrued)
    (fun d0 amt => amt ≤ d0.totalRewards)
    (fun d0 amt => { d0 with vaultBalance := d0.vaultBalance - amt, totalRewards := d0.totalRewards - amt })
    (fun m0Data m'Data amt =>
      Market.readBytes m'Data =
        { Market.readBytes m0Data with rewardAccrued := (Market.readBytes m0Data).rewardAccrued - amt }) ∧
  PayoutSplV1Iff IxOp.claimReward Market.rewardRecipientOff Market.rewardAccruedOff
    Dex.totalRewardsOff true true

def ClaimRewardRejectsUnauthorized : Prop :=
  VaultRejectPromise IxOp.claimReward rewardVaultMs fun auth mData ix sg =>
    auth ∉ sg ∨
      let m0 := Market.readBytes mData
      m0.rewardRecipient = Pubkey.zero ∨ m0.rewardRecipient ≠ auth ∨
      (9 ≤ ix.size ∧
        let reqAmt := byteArrayReadU64 ix 1
        let amt := if reqAmt == 0 then m0.rewardAccrued else reqAmt
        amt = 0 ∨ m0.rewardAccrued < amt)

def WithdrawInsuranceBooksAndAuthNV : Prop :=
  VaultBookNV IxOp.withdrawInsurance false (fun d m a dst mt v => withdrawInsuranceMetas d m a dst mt v)
    Dex.totalInsurance (fun bs => (Market.readBytes bs).insurance)

def WithdrawInsuranceRejectsUnauthorizedNV : Prop :=
  VaultRejectNV IxOp.withdrawInsurance (fun d m a dst mt v => withdrawInsuranceMetas d m a dst mt v)
    (fun _ auth bs => (Market.readBytes bs).insuranceAuth = auth)

def DepositBufferBooksAndSolvencyNV : Prop :=
  VaultBookNV IxOp.depositBuffer true (fun d m a src mt v => depositBufferMetas d m a src mt v)
    Dex.totalBuffer (fun bs => (Market.readBytes bs).buffer)

def DepositBufferRejectsUnsignedNV : Prop :=
  VaultRejectNV IxOp.depositBuffer (fun d m a src mt v => depositBufferMetas d m a src mt v)
    (fun _ _ bs => (Market.readBytes bs).status = STATUS_ACTIVE)

def WithdrawBufferBooksAndAuthNV : Prop :=
  VaultBookNV IxOp.withdrawBuffer false (fun d m a dst mt v => withdrawBufferMetas d m a dst mt v)
    Dex.totalBuffer (fun bs => (Market.readBytes bs).buffer)

def WithdrawBufferRejectsUnauthorizedNV : Prop :=
  VaultRejectNV IxOp.withdrawBuffer (fun d m a dst mt v => withdrawBufferMetas d m a dst mt v)
    (fun _ auth bs => (Market.readBytes bs).bufferAuth = auth)

def ClaimRewardBooksAndAuthNV : Prop :=
  VaultBookNV IxOp.claimReward false (fun d m a dst mt v => claimRewardMetas d m a mt v dst)
    Dex.totalRewards (fun bs => (Market.readBytes bs).rewardAccrued)

def ClaimRewardRejectsUnauthorizedNV : Prop :=
  VaultRejectNV IxOp.claimReward (fun d m a dst mt v => claimRewardMetas d m a mt v dst)
    (fun _ auth bs => (Market.readBytes bs).rewardRecipient = auth)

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
