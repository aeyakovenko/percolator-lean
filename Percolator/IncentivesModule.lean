/-
  Percolator.IncentivesModule
  The deployed tail-emission distributor (`incentives_module.so`). Every operation is a declared handler under
  `Percolator/Incentives/Impl/`; what each one promises is under `Percolator/Incentives/Audit/`.
-/
import Percolator.Incentives.Impl.Dispatch

namespace Percolator.IncentivesModule

open LeanSVM

def dispatch (input : Ptr) : SolanaM Unit :=
  Percolator.Incentives.entry input

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Percolator.IncentivesModule
