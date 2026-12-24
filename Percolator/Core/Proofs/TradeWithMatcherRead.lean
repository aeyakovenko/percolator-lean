import Percolator.Core.Proofs.TradeWithMatcherAfter

/-!
# What Op 23 has checked of its seven named accounts

`read_ok`: who signed, whose portfolios, and which account answers for the maker. `answer_ok`: what counts as an answer.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeWithMatcherRead

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslArith
open Percolator Percolator.Core
open Percolator.Core.Impl.TradeWithMatcher (call)

variable {x : Query.Inputs (Fin 7)}

theorem pass {c : Bool} {e : UInt64}
    (ok : (Query.check (ι := Fin 7) (l := (1 : UInt64).toNat) c e).eval x = .ok ()) : c = true := by
  change (if c then Except.ok () else _) = _ at ok
  cases c
  · cases ok
  · rfl

theorem differ {k k' : Pubkey} (h : (Impl.keyDiff k k' != 0) = true) : k ≠ k' := by
  rintro rfl
  revert h
  simp [Impl.keyDiff]

theorem same_key {k k' : Pubkey} (h0 : (k.w0 == k'.w0) = true) (h1 : (k.w1 == k'.w1) = true)
    (h2 : (k.w2 == k'.w2) = true) (h3 : (k.w3 == k'.w3) = true) : k = k' := by
  cases k
  cases k'
  rw [beq_iff_eq] at h0 h1 h2 h3
  dsimp only at h0 h1 h2 h3
  rw [h0, h1, h2, h3]

/-- What the program knows of the seven named accounts. -/
structure Read (x : Query.Inputs (Fin 7)) (a : Impl.TradeRecords.Read) : Prop where
  specs : ∀ p ∈ call.reads.specs, p.2.Sat x p.1
  signed : x.signer 2 = true
  dex : byteArrayReadPubkey (x.acct 1).data Rec.Portfolio.dexOff.toNat = x.key 0 ∧
    byteArrayReadPubkey (x.acct 3).data Rec.Portfolio.dexOff.toNat = x.key 0
  owners : byteArrayReadPubkey (x.acct 1).data Rec.Portfolio.ownerOff.toNat = x.key 2 ∧
    byteArrayReadPubkey (x.acct 3).data Rec.Portfolio.ownerOff.toNat ≠ x.key 2
  matcher : byteArrayReadPubkey (x.acct 3).data Rec.Portfolio.matcherCtxOff.toNat = x.key 5 ∧ x.key 5 ≠ Pubkey.zero ∧
    (x.acct 5).owner = x.key 4 ∧ (x.acct 5).lamports ≠ 0
  notToken : x.key 4 ≠ splTokenProgId ∧ x.key 4 ≠ splToken2022ProgId
  sysvar : x.key 6 = DslIxSysvar.sysvarInstructionsId
  apart : x.key 1 ≠ x.key 3
  capital : a.capT = byteArrayReadU64 (x.acct 1).data Rec.Portfolio.capitalOff.toNat ∧
    a.capM = byteArrayReadU64 (x.acct 3).data Rec.Portfolio.capitalOff.toNat
  number : a.seq = byteArrayReadU64 (x.acct 5).data MatcherAnswerAt.number

theorem read_ok {a : Impl.TradeRecords.Read}
    (read : (guardedRead call.reads.specs Err.invalidAccountData call.reads.distinct call.reads.read).eval x = .ok a) :
    Read x a := by
  obtain ⟨specs, apart, ok⟩ := (guardedRead_eval_ok_iff ..).mp read
  change (Impl.TradeWithMatcher.reads.read).eval x = .ok a at ok
  unfold Impl.TradeWithMatcher.reads Impl.requireNotTokenProgram Impl.requireInstructionsSysvar at ok
  dsimp only at ok
  obtain ⟨s2, i0, ok⟩ := query_bind.mp ok
  obtain ⟨_, c0, ok⟩ := query_bind.mp ok
  obtain ⟨s2, i1, ok⟩ := query_bind.mp ok
  obtain ⟨_, c1, ok⟩ := query_bind.mp ok
  obtain ⟨s2, i2, ok⟩ := query_bind.mp ok
  obtain ⟨_, c2, ok⟩ := query_bind.mp ok
  obtain ⟨s2, i3, ok⟩ := query_bind.mp ok
  obtain ⟨_, c3, ok⟩ := query_bind.mp ok
  obtain ⟨s2, i4, ok⟩ := query_bind.mp ok
  obtain ⟨_, c4, ok⟩ := query_bind.mp ok
  obtain ⟨w0, j0, ok⟩ := query_bind.mp ok
  obtain ⟨w1, j1, ok⟩ := query_bind.mp ok
  obtain ⟨w2, j2, ok⟩ := query_bind.mp ok
  obtain ⟨w3, j3, ok⟩ := query_bind.mp ok
  obtain ⟨_, c5, ok⟩ := query_bind.mp ok
  obtain ⟨s2, i6, ok⟩ := query_bind.mp ok
  obtain ⟨_, c6, ok⟩ := query_bind.mp ok
  obtain ⟨s2, i7, ok⟩ := query_bind.mp ok
  obtain ⟨_, c7, ok⟩ := query_bind.mp ok
  obtain ⟨_, live, ok⟩ := query_bind.mp ok
  obtain ⟨_, notToken, ok⟩ := query_bind.mp ok
  obtain ⟨_, sysvar, ok⟩ := query_bind.mp ok
  obtain ⟨k4, r4, notToken⟩ := query_bind.mp notToken
  obtain ⟨_, t1, t2⟩ := query_bind.mp notToken
  obtain ⟨k6, r6, sysvar⟩ := query_bind.mp sysvar
  obtain ⟨_, v0, sysvar⟩ := query_bind.mp sysvar
  obtain ⟨_, v1, sysvar⟩ := query_bind.mp sysvar
  obtain ⟨_, v2, v3⟩ := query_bind.mp sysvar
  obtain ⟨capT, l1, ok⟩ := query_bind.mp ok
  obtain ⟨capM, l2, ok⟩ := query_bind.mp ok
  obtain ⟨seq, l3, ok⟩ := query_bind.mp ok
  cases i0
  cases i1
  cases i2
  cases i3
  cases i4
  cases j0
  cases j1
  cases j2
  cases j3
  cases i6
  cases i7
  cases r4
  cases r6
  cases l1
  cases l2
  cases l3
  cases ok
  have p0 := pass c0
  have p1 := pass c1
  have p2 := pass c2
  have p3 := pass c3
  have p4 := pass c4
  have p5 := pass c5
  have p6 := pass c6
  have p7 := pass c7
  have key : byteArrayReadPubkey (x.acct 3).data Rec.Portfolio.matcherCtxOff.toNat = x.key 5 := of_decide_eq_true p6
  refine ⟨specs, p0, ⟨of_decide_eq_true p1, of_decide_eq_true p2⟩, ⟨of_decide_eq_true p3, fun eq => ?_⟩,
    ⟨key, fun zero => ?_, of_decide_eq_true p7, (Query.requireLamports_eval_ok_iff ..).mp live⟩,
    ⟨differ (pass t1), differ (pass t2)⟩, same_key (pass v0) (pass v1) (pass v2) (pass v3),
    apart (1, 3) List.mem_cons_self, ⟨rfl, rfl⟩, rfl⟩
  · rw [Bool.not_eq_true', decide_eq_false_iff_not] at p4
    exact p4 eq
  · have words : byteArrayReadPubkey (x.acct 3).data Rec.Portfolio.matcherCtxOff.toNat = Pubkey.zero := key.trans zero
    unfold byteArrayReadPubkey Pubkey.zero at words
    rw [Pubkey.mk.injEq] at words
    obtain ⟨z0, z1, z2, z3⟩ := words
    change (!((byteArrayReadU64 (x.acct 3).data Rec.Portfolio.matcherCtxOff.toNat |||
      byteArrayReadU64 (x.acct 3).data (Rec.Portfolio.matcherCtxOff.toNat + 8) |||
      byteArrayReadU64 (x.acct 3).data (Rec.Portfolio.matcherCtxOff.toNat + 16) |||
      byteArrayReadU64 (x.acct 3).data (Rec.Portfolio.matcherCtxOff.toNat + 24)) == 0)) = true at p5
    rw [z0, z1, z2, z3] at p5
    revert p5
    decide

/-- After the call, the matcher's account has lamports and holds an answer to this very request. -/
theorem answer_ok {a : Impl.TradeRecords.Read} (ok : (call.asks.answer a).eval x = .ok ()) :
    (x.acct 5).lamports ≠ 0 ∧ byteArrayReadU64 (x.acct 5).data 0 = MAGIC_MRET.toUInt64 ∧
      byteArrayReadU64 (x.acct 5).data MatcherAnswerAt.number = a.seq + 1 := by
  change (Impl.TradeWithMatcher.asks.answer a).eval x = .ok () at ok
  unfold Impl.TradeWithMatcher.asks at ok
  dsimp only at ok
  obtain ⟨_, live, ok⟩ := query_bind.mp ok
  obtain ⟨w, i0, ok⟩ := query_bind.mp ok
  obtain ⟨_, c0, ok⟩ := query_bind.mp ok
  obtain ⟨w', i1, ok⟩ := query_bind.mp ok
  obtain ⟨_, c1, live⟩ := query_bind.mp ok
  cases i0
  cases i1
  have checked {c : Bool} {e : UInt64} (ok : (if c then Except.ok () else Except.error e) = Except.ok ()) :
      c = true := by
    cases c
    · cases ok
    · rfl
  have p0 := checked c0
  have p1 := checked c1
  exact ⟨(Query.requireLamports_eval_ok_iff ..).mp live, beq_iff_eq.mp p0, beq_iff_eq.mp p1⟩

end Percolator.Core.Proofs.TradeWithMatcherRead
