import WdAuditS
import Percolator.Insurance.Abi.Insurance
open LeanSVM LeanSVM.Verify Percolator.InsuranceModule Percolator.Insurance.Audit Percolator.Insurance.Abi
def toKey (l : List UInt8) : List Nat := (List.range 4).map fun i => ((List.range 8).foldr (fun j n => n * 256 + (l[i*8+j]!).toNat) 0)
#eval (([PoolKind.insurance, .buffer].map fun k => [0,100].map fun d =>
  (tryFindPda (poolSeeds k insMktKey 10 d) (pubkeyToBytes insPid)).map fun p => (toKey p.1, p.2)))
#eval Percolator.Core.Rec.Market.size
