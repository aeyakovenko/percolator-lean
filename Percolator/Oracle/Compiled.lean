import LeanSVM.Verify.DslArithU128
import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.DslEvent
import Percolator.Oracle.Impl.Formats
import Percolator.Oracle.Records

/-!
# What the two oracles compile as functions of their own

The two calls of Core's `UpdateOracle` do what `updateCall` (`Impl/AdapterCrank.lean`) and `updateOracleCall`
(`Impl/Ewma.lean`) declare; that is `crank_after` in these files. `scaleE6Shared` and `scaleU128Shared` are the SDK's
`scaleE6` and `scaleU128ToE6`, compiled once; that is `scaleE6Shared_eval` and `scaleU128Shared_eval` in
`Oracles/Proofs/AdapterRead.lean`.
-/
set_option autoImplicit false

namespace Percolator.Oracle
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt
open Percolator Percolator.OracleAdapter

@[noinline] def scaleE6Call (v : UInt64) (expo : UInt32) (ceil : Bool) : SolanaM UInt64 :=
  DslArithU128.scaleE6Exec v expo ceil

@[noinline] def scaleU128Call (hi lo : UInt64) (expo : UInt32) (ceil : Bool) : SolanaM UInt64 :=
  DslArithU128.scaleU128ToE6Exec hi lo expo ceil

@[inline] def scaleE6Shared (v : UInt64) (expo : UInt32) (ceil : Bool) : Scalar UInt64 :=
  (DslArithU128.scaleE6 v expo ceil).specialize (scaleE6Call v expo ceil) rfl

@[inline] def scaleU128Shared (hi lo : UInt64) (expo : UInt32) (ceil : Bool) : Scalar UInt64 :=
  (DslArithU128.scaleU128ToE6 hi lo expo ceil).specialize (scaleU128Call hi lo expo ceil) rfl

@[inline] def callSlots (adp mkt auth percProg : AccountView) (i : Fin 4) : AccountView :=
  match i.val with
  | 0 => adp
  | 1 => mkt
  | 2 => auth
  | _ => percProg

/-- `percolator::UpdateOracle(mkt, oracAuth, mark)`, signed by `["orac", adp, bump]`. -/
@[noinline] def callAdapterUpdate (adp mkt auth percProg : AccountView) (mark : UInt64)
    (bump : UInt8) : SolanaM Unit :=
  let p : Query.Cursor (Fin 4) :=
    LeanSVM.Verify.Query.Cursor.fixed
      (callSlots adp mkt auth percProg)
      ⟨0, 0⟩ 0
  unroll_handler [invokeBoundExt, CallSigner.write, PdaSpecN.write, keyPtrExt, callSlots]
    (invokeBoundExt (.field (0 : Fin 4) Rec.Adapter.percProgOff) 184 24 (p.slot 3)
      (IxBytes.u8 IxOp.updateOracle
        (IxBytes.u64 mark IxBytes.nil))
      (BoundEntries.cons 1 true false (BoundEntries.cons 2 false true BoundEntries.nil))
      (some (.seeds { tag := TAG_ORAC_AUTH, seed1 := some (.account 0), bump })) p Err.incorrectProgramId)

end Percolator.Oracle

namespace Percolator.EwmaOracle
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslEvent LeanSVM.Verify.DslBoundCpiExt
open Percolator

/-- The call in its own function: the compiler otherwise passes a stack size through a join. -/
@[noinline] def callUpdateOracle (cfg mkt ewoPda percProg : AccountView) (price : UInt64) (bump : UInt8) :
    SolanaM Unit :=
  let p : Query.Cursor (Fin 5) :=
    LeanSVM.Verify.Query.Cursor.fixed (slot5 cfg mkt mkt ewoPda percProg) ⟨0, 0⟩ 0
  unroll_handler [invokeBoundExt, CallSigner.write, PdaSpecN.write, keyPtrExt, slot5]
    (invokeBoundExt (.field (0 : Fin 5) Rec.Oracle.percProgOff) 184 24 (p.slot 4)
      (IxBytes.u8 IxOp.updateOracle
        (IxBytes.u64 price IxBytes.nil))
      (BoundEntries.cons 1 true false (BoundEntries.cons 3 false true BoundEntries.nil))
      (some (.seeds { tag := TAG_EWMA_AUTH, seed1 := some (.account 0), bump })) p Err.incorrectProgramId)

end Percolator.EwmaOracle
