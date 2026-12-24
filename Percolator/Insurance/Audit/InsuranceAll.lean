import Percolator.Insurance.Audit.InsuranceCancel
import Percolator.Insurance.Audit.InsuranceClose
import Percolator.Insurance.Audit.InsuranceDeposit
import Percolator.Insurance.Audit.InsuranceEarning
import Percolator.Insurance.Audit.InsuranceForfeit
import Percolator.Insurance.Audit.InsuranceHistory
import Percolator.Insurance.Audit.InsuranceInitPool
import Percolator.Insurance.Audit.InsuranceProgram
import Percolator.Insurance.Audit.InsuranceRequest
import Percolator.Insurance.Audit.InsuranceWithdraw
import Percolator.Insurance.Audit.ShareValue

/-! All promises of the insurance program: one list for each operation, when a deposit starts to earn, that there is no
other operation, what holds over any history, and when the value of a share can fall. -/

namespace Percolator.Insurance.Audit

def InsurancePromises : Prop :=
  InitPoolCall.Promises ∧ Deposit.Promises ∧ Withdraw.Promises ∧ CloseReceipt.Promises ∧ Request.Promises ∧
  Cancel.Promises ∧ Forfeit.Promises ∧ NobodyEarnsEarlier ∧ Program.OnlyListed ∧ HistoryPromises ∧
  ShareValue.Promises

end Percolator.Insurance.Audit
