import Percolator.Insurance.Audit.InsuranceCancel
import Percolator.Insurance.Audit.InsuranceClose
import Percolator.Insurance.Audit.InsuranceDeposit
import Percolator.Insurance.Audit.InsuranceEarning
import Percolator.Insurance.Audit.InsuranceForfeit
import Percolator.Insurance.Audit.InsuranceInitPool
import Percolator.Insurance.Audit.InsuranceProgram
import Percolator.Insurance.Audit.InsuranceRequest
import Percolator.Insurance.Audit.InsuranceWithdraw

/-! All promises of the insurance program: one list for each operation, when a deposit starts to earn, and that there is
no other operation. -/

namespace Percolator.Insurance.Audit

def InsurancePromises : Prop :=
  InitPoolCall.Promises ∧ Deposit.Promises ∧ Withdraw.Promises ∧ CloseReceipt.Promises ∧ Request.Promises ∧
  Cancel.Promises ∧ Forfeit.Promises ∧ NobodyEarnsEarlier ∧ Program.OnlyListed

end Percolator.Insurance.Audit
