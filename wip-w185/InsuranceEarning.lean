import Percolator.Insurance.Audit.InsuranceInitPool
import Percolator.Insurance.Audit.InsuranceDeposit
import Percolator.Insurance.Audit.InsuranceCancel
import Percolator.Insurance.Audit.InsuranceForfeit
import Percolator.Insurance.Audit.InsuranceClose

/-! # Since when the shares of a receipt earn

The Incentives program pays a receipt for its shares that are not requested, for every slot since `startSlot`. So an
instruction that adds such shares, or that makes a receipt, must set `startSlot` to the present slot. It holds for every
instruction of this program. Only `Deposit` gives a receipt new shares, and `Cancel` makes requested shares earn again;
both start the time anew.

About instructions of other programs: they cannot write an account of this program, which Solana ensures. -/
set_option autoImplicit false

namespace Percolator.Insurance.Audit

open LeanSVM LeanSVM.Verify
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec

/-- The shares that earn: those that are not requested. -/
def earning (r : Receipt) : Nat := r.shares.toNat - r.pendingWithdrawShares.toNat

/-- Every receipt that is there after the call, also one that the call does not name, was there before, in the same
    pool, with the same start and no more shares earning, or else its time starts now. -/
def NobodyEarnsForEarlierTime {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) : Prop :=
  ∀ k,
    let old := d.c.acctOrEmpty k
    let new := d.after.acctOrEmpty k
    let was := Receipt.readBytes old.data
    let is_ := Receipt.readBytes new.data
    IsRecord new d.pid Receipt.size Receipt.marker →
    (IsRecord old d.pid Receipt.size Receipt.marker →
      is_.pool = was.pool ∧ (is_.startSlot = d.c.slot ∨ is_.startSlot = was.startSlot ∧ earning is_ ≤ earning was)) ∧
    (¬ IsRecord old d.pid Receipt.size Receipt.marker → is_.startSlot = d.c.slot)

/-! One sentence for each instruction. `Withdraw` (opcodes 2 and 8) gets the same one. -/

def InitPoolCall.NobodyEarnsEarlier : Prop := ∀ (kind : PoolKind) (d : InitPoolCall kind), d.ok →
  NobodyEarnsForEarlierTime d
def Deposit.NobodyEarnsEarlier : Prop := ∀ d : Deposit, d.ok → NobodyEarnsForEarlierTime d
def CloseReceipt.NobodyEarnsEarlier : Prop := ∀ d : CloseReceipt, d.ok → NobodyEarnsForEarlierTime d
def Request.NobodyEarnsEarlier : Prop := ∀ d : Request, d.ok → NobodyEarnsForEarlierTime d
def Cancel.NobodyEarnsEarlier : Prop := ∀ d : Cancel, d.ok → NobodyEarnsForEarlierTime d
def Forfeit.NobodyEarnsEarlier : Prop := ∀ d : Forfeit, d.ok → NobodyEarnsForEarlierTime d

end Percolator.Insurance.Audit
