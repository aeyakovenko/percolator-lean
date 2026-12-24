import LeanSVM.Verify.OfferCallDirect
import LeanSVM.Verify.OfferCallProofTest

/-!
# lean-svm#231, small: an `OfferCall` step run by `inPlace` that certify refuses

`OfferCallDirectTest` of lean-svm with a two-word row, seven-word records and one choice in `step`
(`let t0 := if m.r0 == 0 then units else t0`). `lean-svm build Step231 LeanSVM.Verify.OfferCall.DirectTest.entry
--certify` at pin 3b6a6e2: `replay join block 23: no checked replay join block`. Without that line it certifies.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.DirectTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.OfferCall.Example LeanSVM.Verify.OfferCall.Rep
open LeanSVM.Verify.OfferCall.ProofTest (inside_one)
open LeanSVM.Verify.PassedWalk (View)

def asks : Asks 5 0 0 Read Asset UInt64 UInt64 Unit Unit UInt64 Unit :=
  .nobody (fun _ _ => 0)         -- carried: what the user has to pay so far
    (fun spent _ _ _ _ _ => Scalar.pure spent)

structure Row where
  (r0 r1 : UInt64)

structure Pos where
  (q0 q1 q2 q3 q4 q5 q6 : UInt64)

structure Out where
  (spent : UInt64) (mine theirs : Pos) (a b : UInt64)

def row : View 16 Row := do
  return ⟨← View.u64 0, ← View.u64 8⟩

def pos : View 56 Pos := do
  return ⟨← View.u64 0, ← View.u64 8, ← View.u64 16, ← View.u64 24, ← View.u64 32, ← View.u64 40, ← View.u64 48⟩

def step (spent units : UInt64) (m : Row) (x y : Pos) : Scalar Out := do
  let t0 ← checkedAdd spent m.r0
  let t0 := if m.r0 == 0 then units else t0
  let t1 ← checkedAdd t0 m.r1
  let u0 ← checkedAdd x.q0 units
  let v0 ← checkedSub y.q0 units
  let u1 ← checkedAdd x.q1 units
  let v1 ← checkedSub y.q1 units
  let u2 ← checkedAdd x.q2 units
  let v2 ← checkedSub y.q2 units
  let u3 ← checkedAdd x.q3 units
  let v3 ← checkedSub y.q3 units
  let u4 ← checkedAdd x.q4 units
  let v4 ← checkedSub y.q4 units
  let u5 ← checkedAdd x.q5 units
  let v5 ← checkedSub y.q5 units
  let u6 ← checkedAdd x.q6 units
  let v6 ← checkedSub y.q6 units
  return ⟨t1, ⟨u0, u1, u2, u3, u4, u5, u6⟩, ⟨v0, v1, v2, v3, v4, v5, v6⟩, t1, units⟩

def perAsset : PerAnswer 56 16 Row Pos UInt64 Unit Unit UInt64 Out where
  row := row
  position := pos
  step spent _ units _ m x y := step spent units m x y
  next b := b.spent
  marketWords b := .put 0 b.a <| .put 8 b.b .nil
  takerWords b := .put 0 b.mine.q0 <| .put 8 b.mine.q1 <| .put 16 b.mine.q2 <| .put 24 b.mine.q3 <| .put 32 b.mine.q4 <| .put 40 b.mine.q5 <| .put 48 b.mine.q6 .nil
  makerWords b := .put 0 b.theirs.q0 <| .put 8 b.theirs.q1 <| .put 16 b.theirs.q2 <| .put 24 b.theirs.q3 <| .put 32 b.theirs.q4 <| .put 40 b.theirs.q5 <| .put 48 b.theirs.q6 .nil

def shop : OfferCall 5 0 0 56 16 8 Read Asset UInt64 UInt64 Unit Unit UInt64 Unit
    Out Unit Cash UInt64 Row Pos :=
  ⟨reads, asks, perAsset, atEnd⟩

/-! ## The program -/

@[noinline] def askOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached shop [askBody, askInPlace, reads, holdings, atEnd, zeroAt, row, pos, step, stackSize,
      InMemory.load, InMemory.store, InMemory.size]
    (askBody shop (askInPlace shop) acc firstT firstM run i)

@[noinline] def stepOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached shop [stepBody, inPlace, reads, holdings, atEnd, zeroAt, row, pos, step, stackSize,
      InMemory.load, InMemory.store, InMemory.size]
    (stepBody shop (inPlace shop) acc firstT firstM run i)

def askLoop (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    askOne acc firstT firstM run i
    askLoop (← AccountView.nextCursor acc) firstT firstM run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact PassedWalk.up h

def stepLoop (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    stepOne acc firstT firstM run i
    stepLoop (← AccountView.nextCursor acc) firstT firstM run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact PassedWalk.up h

def entry (input : Ptr) : SolanaM Unit :=
  unroll_reached shop [mainDirect, mainWith, reads, holdings, atEnd, zeroAt, row, pos, step, stackSize, words,
      LeanSVM.Verify.PassedWalk.sumAll, LeanSVM.Verify.PassedWalk.saveKeys,
      InMemory.load, InMemory.store, InMemory.size]
    (mainDirect shop askLoop stepLoop Test.topLoop 0 LeanSVM.getClockSlot input)

end LeanSVM.Verify.OfferCall.DirectTest
