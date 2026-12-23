import Percolator.Insurance.Audit.InsuranceCpi

set_option autoImplicit false

/-! A promise of all operations that `IncentivesModule` relies on: since when the shares of a receipt earn. -/

namespace Percolator.Insurance.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule

/-- The receipt at this address, if there is one: an account of the program with the size and the mark of a receipt.
    A blank account and a closed receipt are none. -/
def receiptIn (c : Chain) (pid k : Pubkey) : Option InsReceiptView := do
  let a ← c.accts k
  let r := InsReceiptView.readBytes a.data
  if a.owner = pid ∧ a.data.size = InsRecOff.size.toNat ∧ r.magic = MAGIC_INS_RECPT then some r else none

/-- The shares that are not requested. Incentives counts them for every slot since `startSlot`. -/
def InsReceiptView.earning (r : InsReceiptView) : Nat := r.shares.toNat - r.pending.toNat

/-- Whatever instruction is sent, by whomever: a receipt that is there afterwards either starts now, or it was there
    before with the same start and at least as many earning shares. So nobody earns for time before the shares were
    there. A receipt never moves to another pool.
    It is about every address `k`, also one that the instruction does not name. ASSUMED: no account is listed twice,
    writable accounts have lamports, no pool names this program as its Core (`InsOwnedTypedGenesis` keeps that), Core
    does not hand its accounts to this program, and `InitPool` calls only the System and token programs. -/
def EarningStartsNow : Prop := ∀ c pid ms sg ix cpi k new,
  LocalTxSetup c ms sg ix pid → InsLive c ms → pid ≠ Pubkey.zero → CoreDistinctFromPid c pid →
  (0 < ix.size → byteArrayRead ix 0 ≠ 0 → CpiNoForgePid pid cpi) →
  (0 < ix.size → byteArrayRead ix 0 = 0 → cpi = defaultCpiHandler) →
  receiptIn (runInsCpi c pid ms sg ix cpi) pid k = some new →
  (new.startSlot = c.slot ∨
    ∃ old, receiptIn c pid k = some old ∧ new.startSlot = old.startSlot ∧ new.earning ≤ old.earning) ∧
  ∀ old, receiptIn c pid k = some old → new.pool = old.pool

/-- An example: a withdrawal that succeeds and leaves the receipt there, with the old start and fewer shares. -/
def EarningStartsNowNV : Prop := ∃ c pid ms sg ix cpi k old new,
  LocalTxSetup c ms sg ix pid ∧ InsLive c ms ∧ pid ≠ Pubkey.zero ∧ CoreDistinctFromPid c pid ∧
  0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧ CpiNoForgePid pid cpi ∧ insCpiOk c pid ms sg ix cpi = true ∧
  receiptIn c pid k = some old ∧ receiptIn (runInsCpi c pid ms sg ix cpi) pid k = some new ∧
  new.startSlot = old.startSlot ∧ old.startSlot ≠ c.slot ∧ new.earning < old.earning

end Percolator.Insurance.Audit
