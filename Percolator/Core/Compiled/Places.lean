import LeanSVM.Verify.QueryShared
import Percolator.Core.Impl.Position

/-!
# The check of the eight places, as compiled

The program holds the check of one place once and calls it eight times, from one function. It is `placesSpec` of
`Impl/Position.lean`; that is `placesRun_eq`.
-/
set_option autoImplicit false

namespace Percolator.Core.Impl
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator

/-! `placeSpec` carries no `dsl_unroll`: where it is used, the program calls the compiled copy. -/

def placeSpec (now start : UInt64) : Query Unit 0 Unit := placeReady () now start

@[noinline] def placeRun (now start pfl pid first count : UInt64) : SolanaM Unit :=
  unroll_entry_flat [LeanSVM.Math.mulDiv64Ceil]
    ((placeReady (l := 0) () now start).run ⟨fun _ => pfl, ⟨0, 0⟩, pid, ⟨first, count⟩⟩)

theorem placeRun_eq (now start pfl pid first count : UInt64) :
    placeRun now start pfl pid first count = (placeSpec now start).run ⟨fun _ => pfl, ⟨0, 0⟩, pid, ⟨first, count⟩⟩ := by
  unfold placeRun placeSpec
  exact DslEvent.verifiedBody_eq _ _

@[inline, dsl_unroll] def onePlace (now start : UInt64) : Query Unit 0 Unit :=
  Query.shared () (placeSpec now start) (placeRun now start) (placeRun_eq now start)

def onePlaces (now : UInt64) : Query Unit 0 Unit := do
  onePlace now (Rec.Portfolio.placeOff 0)
  onePlace now (Rec.Portfolio.placeOff 1)
  onePlace now (Rec.Portfolio.placeOff 2)
  onePlace now (Rec.Portfolio.placeOff 3)
  onePlace now (Rec.Portfolio.placeOff 4)
  onePlace now (Rec.Portfolio.placeOff 5)
  onePlace now (Rec.Portfolio.placeOff 6)
  onePlace now (Rec.Portfolio.placeOff 7)

@[noinline] def placesRun (now pfl pid first count : UInt64) : SolanaM Unit :=
  unroll_entry_flat [onePlaces] ((onePlaces now).run ⟨fun _ => pfl, ⟨0, 0⟩, pid, ⟨first, count⟩⟩)

theorem onePlace_run (now start pfl pid first count : UInt64) :
    (onePlace now start).run ⟨fun _ => pfl, ⟨0, 0⟩, pid, ⟨first, count⟩⟩ =
      (placeReady (l := 0) () now start).run ⟨fun _ => pfl, ⟨0, 0⟩, pid, ⟨first, count⟩⟩ :=
  placeRun_eq now start pfl pid first count

theorem placesRun_eq (now pfl pid first count : UInt64) :
    placesRun now pfl pid first count = (placesSpec now).run ⟨fun _ => pfl, ⟨0, 0⟩, pid, ⟨first, count⟩⟩ := by
  have bind {q r : Query Unit 0 Unit} {f g : Unit → Query Unit 0 Unit} {p : Cursor Unit}
      (one : q.run p = r.run p) (rest : ∀ a, (f a).run p = (g a).run p) : (q >>= f).run p = (r >>= g).run p := by
    change (q.run p >>= fun a => (f a).run p) = (r.run p >>= fun a => (g a).run p)
    rw [one, funext rest]
  have unrolled : placesRun now pfl pid first count =
      (onePlaces now).run ⟨fun _ => pfl, ⟨0, 0⟩, pid, ⟨first, count⟩⟩ := by
    unfold placesRun
    exact DslEvent.verifiedBody_eq _ _
  rw [unrolled]
  unfold onePlaces placesSpec
  iterate 7 refine bind (onePlace_run ..) fun _ => ?_
  exact onePlace_run ..

end Percolator.Core.Impl
