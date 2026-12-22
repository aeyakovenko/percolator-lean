import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.Token2022Specs
import Percolator.Insurance.Impl.Helpers

/-!
# Percolator.Insurance.Impl.Queries

Account loading and account-key `Query` steps shared by the declared insurance handlers.
-/

namespace Percolator.InsuranceModule

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

/-- The ten non-duplicate accounts of Ops 1 and 2, in order from `pool`. -/
@[inline] def poolAccounts10 (pool : AccountView) :
    SolanaM (AccountView × AccountView × AccountView × AccountView × AccountView ×
      AccountView × AccountView × AccountView × AccountView × AccountView) :=
  unroll_entry_flat
    (LeanSVM.Verify.DslGenericEntry.parseSlotsFlat 10 pool PErr.aliasedAccounts
      fun a _ => Pure.pure (a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9))

/-- Read the pubkey of account slot `i` as a `Query`. -/
@[inline] def readKey {ι : Type} {l : Nat} (i : ι) : LeanSVM.Verify.Query ι l LeanSVM.Verify.Pubkey :=
  ⟨fun p => LeanSVM.Verify.loadPubkeyAt (AccountView.keyPtr (p.slot i)) 0,
   fun x => .ok (x.key i),
   fun _ => True,
   fun h _ => by
     have hk := h.key (.account i) trivial
     exact (LeanSVM.Verify.loadPubkeyAt_ok_iff _ 0 _ _ _).mpr
       ⟨by simpa [LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.Key.get, LeanSVM.Verify.u64_add_0]
         using hk.symm, rfl⟩⟩

/-- Check that slot `i` is SPL Token or Token-2022, retaining `checkTokenOr2022ProgWithErr`. -/
@[inline] def queryCheckTokenOr2022 {ι : Type} {l : Nat} (i : ι) (err : UInt64) :
    LeanSVM.Verify.Query ι l Unit where
  run p := LeanSVM.Token2022.checkTokenOr2022ProgWithErr (p.slot i) err
  eval x := if x.key i = LeanSVM.Verify.splTokenProgId ∨
      x.key i = LeanSVM.Verify.splToken2022ProgId then .ok () else .error err
  bounded _ := True
  valid {x p s} h _ := by
    simp only [LeanSVM.Token2022.checkTokenOr2022ProgWithErr, Bind.bind, SolanaM.bind,
      SolanaM.require, LeanSVM.Verify.Query.result]
    rw [(LeanSVM.Verify.Token2022Specs.keyIsSplToken_spec ..).mpr ⟨rfl, rfl⟩]
    dsimp only
    rw [(LeanSVM.Verify.Token2022Specs.keyIsToken2022_spec ..).mpr ⟨rfl, rfl⟩]
    have hk := h.key (.account i) trivial
    dsimp only [LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.Key.get] at hk
    rw [hk]
    dsimp only
    rw [← Bool.decide_or]
    by_cases hOk : x.key i = LeanSVM.Verify.splTokenProgId ∨
        x.key i = LeanSVM.Verify.splToken2022ProgId
    · simp [hOk, SolanaM.pure]
    · simp [hOk, SolanaM.fail]

/-- Check that slot `i` is the Solana System Program (`0...0`), retaining `checkSystemProg`. -/
@[inline] def queryCheckSystemProg {ι : Type} {l : Nat} (i : ι) :
    LeanSVM.Verify.Query ι l Unit where
  run p := checkSystemProg (p.slot i)
  eval x := if x.key i = LeanSVM.Verify.systemProgId then .ok () else .error Err.incorrectProgramId
  bounded _ := True
  valid {x p s} h _ := by
    have hk := h.key (.account i) trivial
    dsimp only [LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.Key.get] at hk
    unfold LeanSVM.Verify.readPubkey at hk
    simp only [checkSystemProg, Bind.bind, SolanaM.bind, loadU64, rawLoadU64, SolanaM.require,
      LeanSVM.Verify.Query.result, LeanSVM.Verify.systemProgId, LeanSVM.Verify.Pubkey.zero]
    have hw : (s.readU64 (AccountView.keyPtr (p.slot i) + 0) |||
        s.readU64 (AccountView.keyPtr (p.slot i) + 8) |||
        s.readU64 (AccountView.keyPtr (p.slot i) + 16) |||
        s.readU64 (AccountView.keyPtr (p.slot i) + 24) == 0) =
        decide (x.key i = ⟨0, 0, 0, 0⟩) := by
      have h0 : s.readU64 (AccountView.keyPtr (p.slot i) + 0) = (x.key i).w0 := by
        simpa [UInt64.add_zero] using congrArg LeanSVM.Verify.Pubkey.w0 hk
      have h1 : s.readU64 (AccountView.keyPtr (p.slot i) + 8) = (x.key i).w1 :=
        congrArg LeanSVM.Verify.Pubkey.w1 hk
      have h2 : s.readU64 (AccountView.keyPtr (p.slot i) + 16) = (x.key i).w2 :=
        congrArg LeanSVM.Verify.Pubkey.w2 hk
      have h3 : s.readU64 (AccountView.keyPtr (p.slot i) + 24) = (x.key i).w3 :=
        congrArg LeanSVM.Verify.Pubkey.w3 hk
      rw [h0, h1, h2, h3]
      cases x.key i with
      | mk a b c d =>
        apply Bool.eq_iff_iff.mpr
        simp only [LeanSVM.Verify.Pubkey.mk.injEq, beq_iff_eq, decide_eq_true_eq]
        constructor
        · intro hOr
          have hbv := congrArg UInt64.toBitVec hOr
          simp only [UInt64.toBitVec_or, UInt64.toBitVec_zero, BitVec.or_eq_zero_iff] at hbv
          exact ⟨UInt64.eq_of_toBitVec_eq hbv.1.1.1, UInt64.eq_of_toBitVec_eq hbv.1.1.2,
            UInt64.eq_of_toBitVec_eq hbv.1.2, UInt64.eq_of_toBitVec_eq hbv.2⟩
        · rintro ⟨rfl, rfl, rfl, rfl⟩
          rfl
    rw [hw]
    by_cases hEq : x.key i = ⟨0, 0, 0, 0⟩
    · simp [hEq, SolanaM.pure]
    · simp [hEq, SolanaM.fail]

end Percolator.InsuranceModule
