import Percolator.Core.Proofs.CheckedCall
import Percolator.Core.Proofs.TradeSigned
import Percolator.Core.Audit.TradeOp11
import Percolator.Core.Proofs.Program

/-!
# Op 11 succeeds if its checks and its calculation do

`Join.worksDirect` of lean-svm says it of a deployed program; this says it of the call of a promise (`t.ok`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeRuns

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.OfferCall LeanSVM.Verify.OfferCall.Join
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract LeanSVM.Verify.OfferCall.Rep LeanSVM.Verify.OfferCall.OfferCall
open LeanSVM.Verify.OfferCall (OfferCall)
open Percolator Percolator.Core
open Percolator.Core.Audit.TradeOp11
open Percolator.Core.Impl.Trade (call askLoop stepLoop topLoop askWork)

theorem attempt_ok (t : Call) (count : 5 ≤ t.metas.length) (unique : ((t.metas.take 5).map TxAccMeta.key).Nodup)
    (long : (1 : UInt64).toNat ≤ t.ix.size) {b : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St}
    (before : call.before (trailingInputs t.c t.metas t.sg t.ix t.pid (prefixIndex 5 count) 5) t.c.slot = .ok b)
    {out : List (Pubkey × ByteArray)}
    (after : call.after (trailingInputs t.c t.metas t.sg t.ix t.pid (prefixIndex 5 count) 5)
      (trailingInputs t.c t.metas t.sg t.ix t.pid (prefixIndex 5 count) 5) b () = .ok out) : t.ok :=
  CheckedCall.call_ok (worksDirect call Impl.Trade.direct () fun _ => rfl) t
    ((t.at_start Percolator.Core.routes_trade).trans (congrFun (congrFun Impl.Trade.entry_is ACC_MEM_LO) t.start))
    unique long before after

end Percolator.Core.Proofs.TradeRuns

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeRuns."
