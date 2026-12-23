import LeanSVM.Verify.HandlerMeets
import Percolator.Core.Audit.PotPayout
import Percolator.Core.Proofs.Records

/-!
# Percolator.Core.Proofs.PotPayout

Proofs of `Percolator.Core.Audit.PotPayout`: Ops 9 and 25.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.PotPayout
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Impl.PotPayout

/-- The handler of a pot. -/
def Pot.handler : Pot → UInt64 → Handler 1 (Fin PotPayout.count) 9 Seen UInt64
  | .insurance => Impl.PotPayout.insurance
  | .buffer => Impl.PotPayout.buffer

theorem insuranceEntry_eq : insuranceEntry =
    exactly PotPayout.count (Handler.entry Impl.PotPayout.insurance LeanSVM.getClockSlot PErr.aliasedAccounts)
      Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 7 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem bufferEntry_eq : bufferEntry =
    exactly PotPayout.count (Handler.entry Impl.PotPayout.buffer LeanSVM.getClockSlot PErr.aliasedAccounts)
      Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 7 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem Pot.entry_eq (pot : Pot) : pot.entry =
    exactly PotPayout.count (Handler.entry pot.handler LeanSVM.getClockSlot PErr.aliasedAccounts)
      Err.invalidArgument := by
  cases pot
  · exact insuranceEntry_eq
  · exact bufferEntry_eq

theorem safe (pot : Pot) (now : UInt64) : (pot.handler now).toUpdateN.Safe := by
  cases pot
  all_goals
    refine (Pot.handler _ now).toVerifiedHandlerN.safe
      (tSpecs := fun _ => Rec.Market.account { writable := true })
      (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => .tail _ (.tail _ (.head _)))
      (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
    exact Rec.Market.set_fits _ _ (by decide)

theorem bounded (pot : Pot) (now : UInt64) : (pot.handler now).toUpdateN.Bounded := by
  cases pot
  all_goals
    refine (Pot.handler _ now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
    · simp only [Pot.handler, Impl.PotPayout.insurance, Impl.PotPayout.buffer, withdraw, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨trivial, trivial⟩
      · exact ⟨trivial, show 0 + 4 ≤ 88 by decide⟩
      · exact ⟨trivial, show 0 + 4 ≤ 464 by decide⟩
    · have dexSize : UInt64.ofNat (x.acct PotPayout.dex).data.size = 88 :=
        (sat _ (.tail _ (.head _))).exactSize 88 rfl
      have mktSize : UInt64.ofNat (x.acct PotPayout.mkt).data.size = 464 :=
        (sat _ (.tail _ (.tail _ (.head _)))).exactSize 464 rfl
      simp only [Pot.handler, Impl.PotPayout.insurance, Impl.PotPayout.buffer, withdraw]
      repeat' first
        | exact trivial
        | apply And.intro
        | intro _ _
      all_goals
        first
          | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct PotPayout.mkt).data.size).toNat
             rw [mktSize]
             decide)
          | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct PotPayout.dex).data.size).toNat
             rw [dexSize]
             decide)

end Percolator.Core.Audit.PotPayout
