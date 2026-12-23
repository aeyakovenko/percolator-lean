import Percolator.Insurance.Audit.InsuranceClose
import Percolator.Insurance.Audit.InsuranceForfeit
import Percolator.Insurance.Audit.InsuranceInitPool

/-! # Since when the shares of a receipt earn

The Incentives program pays a receipt for its shares that are not requested, for every slot since `startSlot`. So an
instruction that adds such shares, or that makes a receipt, must set `startSlot` to the present slot. It holds for every
instruction of this program. Only `Deposit` gives a receipt new shares, and `Cancel` makes requested shares earn again,
and both start the time anew.

The price for the owner: a new deposit into an old receipt, or a cancelled request, starts the time of the whole
receipt anew. So collect from Incentives first.

About instructions of other programs: they cannot write an account of this program, which Solana ensures. -/
set_option autoImplicit false

namespace Percolator.Insurance.Audit

open LeanSVM LeanSVM.Verify
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec

/-- The shares that earn: those that are not requested. -/
def earning (r : Receipt) : Nat := r.shares.toNat - r.pendingWithdrawShares.toNat

/-- The account holds a receipt of this program: its owner, size and mark. -/
def HoldsReceipt (a : ChainAcct) (pid : Pubkey) : Prop :=
  a.owner = pid ∧ a.data.size = Receipt.size.toNat ∧ byteArrayReadU32 a.data 0 = Receipt.marker

/-- Every receipt that is there after the call, also one that the call does not name, was there before, in the same
    pool, with the same start and no more shares earning, or else its time starts now. -/
def NobodyEarnsForEarlierTime {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) : Prop :=
  ∀ k,
    let old := d.c.acctOrEmpty k
    let new := d.after.acctOrEmpty k
    let was := Receipt.readBytes old.data
    let is_ := Receipt.readBytes new.data
    IsRecord new d.pid Receipt.size Receipt.marker →
    (HoldsReceipt old d.pid →
      is_.pool = was.pool ∧ (is_.startSlot = d.c.slot ∨ is_.startSlot = was.startSlot ∧ earning is_ ≤ earning was)) ∧
    (¬ HoldsReceipt old d.pid → is_.startSlot = d.c.slot)

/-- Every instruction, whoever sends it and with whatever accounts. -/
def NobodyEarnsEarlier : Prop := ∀ (op : UInt8) (d : Attempt InsuranceModule.dispatch op 0), d.ok →
  NobodyEarnsForEarlierTime d

end Percolator.Insurance.Audit
