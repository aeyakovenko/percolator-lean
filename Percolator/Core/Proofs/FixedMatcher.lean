import Percolator.Core.Proofs.TradeWithMatcherRunsOk
import LeanSVM.Verify.CalleeWrites

/-!
# A matcher for the examples of Op 23

It writes the same 144 bytes into its account, whatever it is asked: it knows which request comes next. Here is what
such a call leaves, and that Core goes on with the answer.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.FixedMatcher
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.OfferCall LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.OfferCall.OfferCall Percolator Percolator.Core
open Percolator.Core.Impl.TradeWithMatcher (call)

/-- What the matcher `p` asks of a call: its own account, writable, of 144 bytes. -/
abbrev Asked (p : Pubkey) (mem : UInt64 → UInt8) (inv : CpiInvocation) (account : CpiAccountInfo) : Prop :=
  cpiMetaAllowsWrite mem inv account = true ∧
    memReadBytes mem account.ownerPtr 32 = pubkeyToBytes p ∧ account.dataLen = 144

/-- The matcher `p` writes `quotes` into its account. -/
def answer (p : Pubkey) (quotes : List UInt8) : CalleeAnswer := fun mem inv =>
  match inv.infos with
  | account :: _ => if Asked p mem inv account then some (overwrite mem account.dataPtr quotes) else none
  | [] => none

variable {p k : Pubkey} {quotes : List UInt8} {c c₂ : Chain} {rest : List (Pubkey × Bool × Bool)}

theorem own (long : quotes.length = 144) : OnlyOwnData p (answer p quotes) := by
  intro mem inv mem' done x free
  unfold answer at done
  split at done
  · next account rest is =>
    split at done
    · next asked =>
      cases done
      refine ite_eq_right fun inside => ?_
      rw [long] at inside
      refine free account (is ▸ List.mem_cons_self) asked.1 asked.2.1 ⟨inside.1, ?_⟩
      rw [asked.2.2]
      exact inside.2
    · cases done
  · cases done

/-- The matcher's account `k` before the call. -/
def Before (p k : Pubkey) (c : Chain) : Prop := (c.acctOrEmpty k).owner = p ∧ (c.acctOrEmpty k).data.size = 144

theorem all_written (was : Before p k c) {bytes : List UInt8} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (shown : Presents mem inv p bytes ((k, true, false) :: rest) c) : ∃ account more, inv.infos = account :: more ∧
      account.dataLen = 144 ∧ cpiSnapshot mem account = CpiAccountSnapshot.of (c.acctOrEmpty k) ∧
      answer p quotes mem inv = some (overwrite mem account.dataPtr quotes) := by
  obtain ⟨owner, room⟩ := was
  have infos := shown.infos
  rw [List.map_cons] at infos
  obtain ⟨account, more, one, is, -⟩ := List.map_eq_cons_iff.mp infos
  have size : account.dataLen = 144 := by
    have held := congrArg (fun s : CpiAccountSnapshot => s.data.length) is
    change (memReadBytes mem account.dataPtr account.dataLen.toNat).length =
      (c.acctOrEmpty k).data.data.toList.length at held
    rw [Overwrite.length_bytes, Array.length_toList] at held
    exact UInt64.toNat_inj.mp (held.trans room)
  have writes : cpiMetaAllowsWrite mem inv account = true :=
    cpiCalleeIsWritable_implies_cpiMetaAllowsWrite mem inv 0 account
      ((shown.privileges 0 (k, true, false) account rfl (by
        rw [one]
        rfl)).1 rfl)
  have mine : memReadBytes mem account.ownerPtr 32 = pubkeyToBytes p :=
    (congrArg CpiAccountSnapshot.owner is).trans (congrArg pubkeyToBytes owner)
  refine ⟨account, more, one, size, is, ?_⟩
  unfold answer
  rw [one]
  simp only
  rw [ite_eq_left ⟨writes, mine, size⟩]

/-- Whatever chain the call leaves: the matcher's account holds `quotes`, and is otherwise as before. -/
theorem left (long : quotes.length = 144) (was : Before p k c) {bytes : List UInt8}
    (after : AfterCall (calleeModel p (answer p quotes)) p bytes ((k, true, false) :: rest) c c₂) :
    (c₂.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports ∧ (c₂.acctOrEmpty k).owner = p ∧
      (c₂.acctOrEmpty k).data = ⟨⟨quotes⟩⟩ := by
  obtain ⟨mem, inv, mem', shown, ran, -, left⟩ := after
  obtain ⟨account, more, one, size, is, sold⟩ := all_written (quotes := quotes) was shown
  have now : mem' = overwrite mem account.dataPtr quotes := by
    unfold calleeModel at ran
    rw [ite_eq_left shown.program, sold] at ran
    exact (congrArg Prod.snd ran).symm
  subst now
  exact overwritten_account (i := 0) (a := (k, true, false)) shown left rfl (by
    rw [one]
    rfl) rfl was.1 (by
    rw [size, long]
    rfl) is

/-- Nothing else changes: the matcher gets no other account to write. -/
theorem others_stay {cpi : VerifyCpiHandler} (read : ∀ a ∈ rest, a.2.1 = false ∧ a.2.2 = false) {bytes : List UInt8}
    (called : AfterCall cpi p bytes ((k, true, false) :: rest) c c₂) :
    ∀ j, j ≠ k → c₂.acctOrEmpty j = c.acctOrEmpty j := by
  obtain ⟨_, _, _, -, -, others, -⟩ := called
  refine fun j no => others j fun signer mem => no ?_
  rcases List.mem_cons.mp mem with is | more
  · exact (Prod.mk.inj is).1
  · exact absurd (read _ more).1 (show ¬ true = false by decide)

theorem accepts (long : quotes.length = 144) (was : Before p k c)
    (small : ∀ a ∈ (k, true, false) :: rest, (c.acctOrEmpty a.1).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (bytes : List UInt8) :
    Accepts (calleeModel p (answer p quotes)) p bytes ((k, true, false) :: rest) c := by
  refine calleeModel_accepts (own long) small fun mem inv shown => ?_
  obtain ⟨_, _, _, _, _, sold⟩ := all_written (quotes := quotes) was shown
  exact ⟨_, sold⟩

/-! ### What Core does with the answer -/

/-- Of the chain after the call the calculation reads only the data of the matcher's account. -/
theorem after_same {x y y' : Inputs (Fin 7)} (same : (y.acct 5).data = (y'.acct 5).data)
    (b : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St) :
    OfferCall.after call x y b () = OfferCall.after call x y' b () := by
  have step : OfferCall.stepOne call x y () = OfferCall.stepOne call x y' () := by
    funext d p
    unfold OfferCall.OfferCall.stepOne
    rw [show (y.acct call.asks.answers).data = (y'.acct call.asks.answers).data from same]
  unfold OfferCall.OfferCall.after
  rw [step]

/-- The answer passes Core's checks: `y` is what Core reads after the call. -/
theorem goes_on {y : Inputs (Fin 7)} (writable : y.writable 5 = true) (lives : (y.acct 5).lamports ≠ 0)
    (size : (y.acct 5).data.size = 144) (marker : byteArrayReadU64 (y.acct 5).data 0 = MAGIC_MRET.toUInt64)
    {b : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St}
    (number : byteArrayReadU64 (y.acct 5).data 8 = b.read.seq + 1) :
    (∀ p ∈ call.asks.answerSpecs, p.2.Sat y p.1) ∧ (call.asks.answer b.read).eval y = .ok () := by
  refine ⟨fun p listed => ?_, ?_⟩
  · obtain rfl := List.mem_singleton.mp listed
    refine ⟨fun _ => writable, fun no => (nomatch no), trivial, fun _ => ?_, fun _ _ no => (nomatch no),
      fun _ _ no => (nomatch no), fun no => (nomatch no), fun _ no => (nomatch no)⟩
    rw [size]
    decide +kernel
  · refine query_bind.mpr ⟨(), ?_, query_bind.mpr ⟨_, congrArg Except.ok marker, ?_⟩⟩
    · exact (requireLamports_eval_ok_iff ..).mpr lives
    · refine query_bind.mpr ⟨(), rfl, ?_⟩
      refine query_bind.mpr ⟨_, congrArg Except.ok number, ?_⟩
      rw [beq_self_eq_true]
      rfl

end Percolator.Core.Proofs.FixedMatcher

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.FixedMatcher."
