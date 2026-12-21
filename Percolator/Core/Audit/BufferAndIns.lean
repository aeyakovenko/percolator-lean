import Percolator.Core.Audit.Withdraw

/-!
# Percolator.Core.Audit.BufferAndIns

Concise user-facing promises + `*NV` witnesses over REAL compiled `Percolator.Core.dispatch` for
the 4 live `#128` DSL market vault ops — Op 9 (`withdrawInsuranceHandler`), Op 24
(`depositBufferHandler`), Op 25 (`withdrawBufferHandler`), and Op 21 (`claimRewardHandler`) —
expressed via the unified vault combinators in `Audit.Withdraw`.
-/
namespace Percolator.Core.Audit

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl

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
        { Market.readBytes m0Data with insurance := (Market.readBytes m0Data).insurance - amt })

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
        { Market.readBytes m0Data with buffer := (Market.readBytes m0Data).buffer - amt })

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
        { Market.readBytes m0Data with rewardAccrued := (Market.readBytes m0Data).rewardAccrued - amt })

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
