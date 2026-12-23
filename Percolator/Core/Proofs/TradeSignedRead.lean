import Percolator.Core.Proofs.TradeSigned
import Percolator.Core.Proofs.TradeFolds

/-!
# What Op 11 has checked of its five named accounts

`before_read`: an accepted first pass has read the named accounts (`read_ok`: who signed, whose portfolios).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeSignedRead

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslArith
open Percolator Percolator.Core
open Percolator.Core.Impl.Trade (call)
open Percolator.Core.Impl.TradeRecords (holdings)

theorem pass {c : Bool} {e : UInt64} {x : Query.Inputs (Fin 5)}
    (ok : (Query.check (ι := Fin 5) (l := (1 : UInt64).toNat) c e).eval x = .ok ()) : c = true := by
  change (if c then Except.ok () else _) = _ at ok
  cases c
  · cases ok
  · rfl

/-- What the program knows of the five named accounts. -/
structure Read (x : Query.Inputs (Fin 5)) (a : Impl.TradeRecords.Read) : Prop where
  specs : ∀ p ∈ call.reads.specs, p.2.Sat x p.1
  signed : x.signer 3 = true ∧ x.signer 4 = true
  people : x.key 3 ≠ x.key 4
  dex : byteArrayReadPubkey (x.acct 1).data Rec.Portfolio.dexOff.toNat = x.key 0 ∧
    byteArrayReadPubkey (x.acct 2).data Rec.Portfolio.dexOff.toNat = x.key 0
  owners : byteArrayReadPubkey (x.acct 1).data Rec.Portfolio.ownerOff.toNat = x.key 3 ∧
    byteArrayReadPubkey (x.acct 2).data Rec.Portfolio.ownerOff.toNat = x.key 4
  apart : x.key 1 ≠ x.key 2
  capital : a.capT = byteArrayReadU64 (x.acct 1).data Rec.Portfolio.capitalOff.toNat ∧
    a.capM = byteArrayReadU64 (x.acct 2).data Rec.Portfolio.capitalOff.toNat

theorem read_ok {x : Query.Inputs (Fin 5)} {a : Impl.TradeRecords.Read}
    (read : (guardedRead call.reads.specs Err.invalidAccountData call.reads.distinct call.reads.read).eval x = .ok a) :
    Read x a := by
  obtain ⟨specs, apart, ok⟩ := (guardedRead_eval_ok_iff ..).mp read
  change (Impl.Trade.reads.read).eval x = .ok a at ok
  unfold Impl.Trade.reads at ok
  dsimp only at ok
  obtain ⟨s3, is3, ok⟩ := query_bind.mp ok
  obtain ⟨_, c3, ok⟩ := query_bind.mp ok
  obtain ⟨s4, is4, ok⟩ := query_bind.mp ok
  obtain ⟨_, c4, ok⟩ := query_bind.mp ok
  obtain ⟨same, isSame, ok⟩ := query_bind.mp ok
  obtain ⟨_, cSame, ok⟩ := query_bind.mp ok
  obtain ⟨d1, is1, ok⟩ := query_bind.mp ok
  obtain ⟨_, k1, ok⟩ := query_bind.mp ok
  obtain ⟨d2, is2, ok⟩ := query_bind.mp ok
  obtain ⟨_, k2, ok⟩ := query_bind.mp ok
  obtain ⟨o1, i1, ok⟩ := query_bind.mp ok
  obtain ⟨_, m1, ok⟩ := query_bind.mp ok
  obtain ⟨o2, i2, ok⟩ := query_bind.mp ok
  obtain ⟨_, m2, ok⟩ := query_bind.mp ok
  obtain ⟨capT, w1, ok⟩ := query_bind.mp ok
  obtain ⟨capM, w2, ok⟩ := query_bind.mp ok
  cases is3
  cases is4
  cases isSame
  cases is1
  cases is2
  cases i1
  cases i2
  cases w1
  cases w2
  cases ok
  have p3 := pass c3
  have p4 := pass c4
  have ps := pass cSame
  have q1 := pass k1
  have q2 := pass k2
  have r1 := pass m1
  have r2 := pass m2
  refine ⟨specs, ⟨p3, p4⟩, fun eq => ?_, ⟨of_decide_eq_true q1, of_decide_eq_true q2⟩,
    ⟨of_decide_eq_true r1, of_decide_eq_true r2⟩, apart (1, 2) List.mem_cons_self, rfl, rfl⟩
  rw [Bool.not_eq_true', decide_eq_false_iff_not] at ps
  exact ps eq

end Percolator.Core.Proofs.TradeSignedRead
