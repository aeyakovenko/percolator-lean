import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.QueryUpdate
import LeanSVM.Verify.TransactionHandlerWorks
import Percolator.Core.Audit.PotPayout
import Percolator.Core.Proofs.Records

/-!
# Percolator.Core.Proofs.PotPayout

Proofs of `Percolator.Core.Audit.PotPayout`: Ops 9 and 25.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.PotPayout
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslArith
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

/-! ### What the handler reads and computes -/

/-- What a successful read returns. -/
def seen (pot : Pot) (x : Inputs (Fin PotPayout.count)) : Seen :=
  ⟨byteArrayReadU64 x.ix 1, pot.held (Rec.Market.readBytes (x.acct PotPayout.mkt).data),
    (Rec.Dex.readBytes (x.acct PotPayout.dex).data).decimals,
    (Rec.Dex.readBytes (x.acct PotPayout.dex).data).vaultBump⟩

/-- What the program checks about the accounts, apart from the specs. -/
structure Linked (pot : Pot) (x : Inputs (Fin PotPayout.count)) : Prop where
  dexIs : (Rec.Market.readBytes (x.acct PotPayout.mkt).data).dex = x.key PotPayout.dex
  keyIs : pot.key (Rec.Market.readBytes (x.acct PotPayout.mkt).data) = x.key PotPayout.auth
  named : pot.key (Rec.Market.readBytes (x.acct PotPayout.mkt).data) ≠ Pubkey.zero
  mintIs : (Rec.Dex.readBytes (x.acct PotPayout.dex).data).quoteMint = x.key PotPayout.mint
  vaultIs : (Rec.Dex.readBytes (x.acct PotPayout.dex).data).vaultPda = x.key PotPayout.vault
  destLives : (x.acct PotPayout.dest).lamports ≠ 0
  vaultLives : (x.acct PotPayout.vault).lamports ≠ 0
  amount : 0 < byteArrayReadU64 x.ix 1

private theorem exists_unit_ok {p : Prop} : (∃ _ : Unit, p) ↔ p := ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

theorem read_iff (pot : Pot) (now : UInt64) (x : Inputs (Fin PotPayout.count)) (v : Seen) :
    (pot.handler now).read.eval x = .ok v ↔ v = seen pot x ∧ Linked pot x := by
  have collect : (pot.handler now).read.eval x = .ok v ↔
      (Rec.Market.readBytes (x.acct PotPayout.mkt).data).dex = x.key PotPayout.dex ∧
      pot.key (Rec.Market.readBytes (x.acct PotPayout.mkt).data) = x.key PotPayout.auth ∧
      pot.key (Rec.Market.readBytes (x.acct PotPayout.mkt).data) ≠ Pubkey.zero ∧
      (Rec.Dex.readBytes (x.acct PotPayout.dex).data).quoteMint = x.key PotPayout.mint ∧
      (Rec.Dex.readBytes (x.acct PotPayout.dex).data).vaultPda = x.key PotPayout.vault ∧
      (x.acct PotPayout.dest).lamports ≠ 0 ∧ (x.acct PotPayout.vault).lamports ≠ 0 ∧
      0 < byteArrayReadU64 x.ix 1 ∧ seen pot x = v := by
    cases pot
    all_goals
      simp only [Pot.handler, Impl.PotPayout.insurance, Impl.PotPayout.buffer, withdraw, Query.query_bind,
        Query.query_pure, Query.check_ok, Query.same, Query.byte, Query.word, Query.arg, Query.lamports,
        Query.requireLamports, Query.key_account, Query.key_field, Rec.Market.q.dex, Rec.Market.q.insuranceAuth,
        Rec.Market.q.bufferAuth, Rec.Market.q.insurance, Rec.Market.q.buffer, Rec.Dex.q.quoteMint,
        Rec.Dex.q.vaultPda, Rec.Dex.q.decimals, Rec.Dex.q.vaultBump, DslPubkeyQuery.keyIsZero, Except.ok.injEq,
        exists_eq_left', exists_and_left, exists_unit_ok, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne, seen, Pot.key, Pot.held]
      exact Iff.rfl
  rw [collect]
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h, i⟩
    exact ⟨i.symm, a, b, c, d, e, f, g, h⟩
  · rintro ⟨rfl, ⟨a, b, c, d, e, f, g, h⟩⟩
    exact ⟨a, b, c, d, e, f, g, h, rfl⟩

theorem compute_iff (pot : Pot) (now slot : UInt64) (v : Seen) (rest : UInt64) :
    ((pot.handler now).compute v slot).eval = .ok rest ↔ v.amount ≤ v.held ∧ rest = v.held - v.amount := by
  cases pot
  all_goals
    change (Impl.PotPayout.left v).eval = .ok rest ↔ _
    have pay {a b r : UInt64} : (Scalar.sub a b).eval = .ok r ↔ b ≤ a ∧ a - b = r := succeeds_test
    have test {b : Bool} {e : UInt64} : (Scalar.require b e).eval = .ok () ↔ b = true :=
      succeeds_test.trans (and_iff_left rfl)
    have bind {α β : Type} {a : Scalar α} {f : α → Scalar β} {r : β} :
        (a >>= f).eval = .ok r ↔ ∃ u, a.eval = .ok u ∧ (f u).eval = .ok r := succeeds_bind
    unfold Impl.PotPayout.left
    simp only [bind, exists_unit_ok, pay, test, decide_eq_true_eq]
    exact ⟨fun ⟨a, _, c⟩ => ⟨a, c.symm⟩, fun ⟨a, c⟩ => ⟨a, a, c.symm⟩⟩

end Percolator.Core.Audit.PotPayout
