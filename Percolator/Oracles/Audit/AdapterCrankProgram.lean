import LeanSVM.Verify.TransactionKept
import LeanSVM.Verify.TransactionHandler
import Percolator.Oracle.Impl.AdapterCrankDsl

/-!
# Percolator.Oracles.Audit.AdapterCrankProgram

What one successful `OracleAdapter` crank did to the chain. Accounts: `0: adapter`, `1: mkt`,
`2: oracAuth`, `3: percProg`. Which price the crank decides is in `AdapterCrank`.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Audit.AdapterCrankProgram

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt Percolator
  Percolator.Oracle Percolator.OracleAdapter

/-- **What one accepted crank did:** the accounts were this adapter, the market it names and that
market's program; the price was decided by the adapter's recorded words; exactly one `UpdateOracle` call
was made with it, account 3 signing; no account outside the call changed. -/
def Cranked : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix → RanCalling crankAdapter c ms sg ix pid c' calls →
    ∃ (x : Query.Inputs (Fin 4)) (s : CrankState) (u : Update) (made : CpiCall),
      Saw x c ms sg ix pid ∧ (x.acct 0).owner = pid ∧ UInt64.ofNat (x.acct 0).data.size = AdrOff.size ∧
      byteArrayReadU32 (x.acct 0).data AdpOff.magic.toNat = MAGIC_ADAPTER ∧
      x.key 3 = (Key.field 0 AdpOff.percProg).get x ∧ x.key 1 = (Key.field 0 AdpOff.market).get x ∧
      (x.acct 1).owner = x.key 3 ∧ x.writable 1 = true ∧
      UInt64.ofNat (x.acct 1).data.size = MktOff.size ∧ byteArrayReadU32 (x.acct 1).data MktOff.magic.toNat = MAGIC_MARKET ∧
      (crankStateRead (l := 1)).eval x = .ok s ∧ (s.plan ⟨c.slot, c.unixTimestamp⟩).eval = .ok u ∧
      calls = [made] ∧
      made.Is (x.key 3) [(x.key 1, true, false), (x.key 2, false, true)]
        (IxBytes.u8 IxOp.updateOracle
          (IxBytes.u64 u.mark (IxBytes.u8 u.fundSign (IxBytes.u64 u.fund IxBytes.nil)))).toBytes ∧
      WroteBut c c' pid [] [x.key 1]

end Percolator.Oracles.Audit.AdapterCrankProgram
