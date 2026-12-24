import Percolator.Core.Proofs.WithdrawSane

/-!
# A call that writes only records of one DEX leaves every other DEX alone

It is not enough that the accounts were records of that DEX: afterwards none of them may be a record of another. So the
bytes that name the DEX have to stay. Nothing here assumes that any DEX is sane.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.OtherDexes

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.Words (Clear)

/-- The account `k` is a record of the DEX `x`, or the DEX itself. -/
def RecordOf (c : Chain) (pid x k : Pubkey) : Prop :=
  MarketOf c pid x k ∨ PortfolioOf c pid x k ∨ k = x ∧ DexOf c pid k

/-- From `c` to `c'` the records of every DEX but `home` stay as they are, and none is added. -/
def OthersStay (c c' : Chain) (pid home : Pubkey) : Prop := ∀ x k, x ≠ home →
  RecordOf c pid x k ∨ RecordOf c' pid x k → c'.acctOrEmpty k = c.acctOrEmpty k

/-- Same length, and the same name of the DEX, where a market or a portfolio has it. -/
structure SameNames (d d' : ByteArray) : Prop where
  size : d'.size = d.size
  market : d.size = Rec.Market.size.toNat → (Rec.Market.readBytes d').dex = (Rec.Market.readBytes d).dex
  portfolio : d.size = Rec.Portfolio.accountSize.toNat →
    (Rec.Portfolio.readBytes d').dex = (Rec.Portfolio.readBytes d).dex

theorem names_of {d d' : ByteArray} (size : d'.size = d.size)
    (same : ∀ i, 8 ≤ i → i < 104 → byteArrayRead d' i = byteArrayRead d i) : SameNames d d' := by
  have half (p : Nat) (l : 8 ≤ p) (h : p + 4 ≤ 104) : byteArrayReadU32 d' p = byteArrayReadU32 d p := by
    unfold byteArrayReadU32
    rw [same p (by omega) (by omega), same (p + 1) (by omega) (by omega), same (p + 2) (by omega) (by omega),
      same (p + 3) (by omega) (by omega)]
  have word (p : Nat) (l : 8 ≤ p) (h : p + 8 ≤ 104) : byteArrayReadU64 d' p = byteArrayReadU64 d p := by
    unfold byteArrayReadU64
    rw [half p (by omega) (by omega), half (p + 4) (by omega) (by omega)]
  have key (o : Nat) (low : 8 ≤ o) (high : o + 32 ≤ 104) : byteArrayReadPubkey d' o = byteArrayReadPubkey d o := by
    unfold byteArrayReadPubkey
    rw [word o (by omega) (by omega), word (o + 8) (by omega) (by omega), word (o + 16) (by omega) (by omega),
      word (o + 24) (by omega) (by omega)]
  exact ⟨size, fun _ => key 16 (by decide) (by decide), fun _ => key 8 (by decide) (by decide)⟩

theorem names_put {d : ByteArray} {ws : Contract.Words} (clear : Clear ws 8 96) : SameNames d (Words.put d ws) :=
  names_of (Words.put_size ..) fun i l h => Words.byte_other (clear.sub l (by omega)) d

private theorem sizes : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat ∧
    Rec.Market.size.toNat ≠ Rec.Dex.size.toNat ∧ Rec.Portfolio.accountSize.toNat ≠ Rec.Dex.size.toNat ∧
    Rec.Market.size.toNat ≠ 0 ∧ Rec.Portfolio.accountSize.toNat ≠ 0 ∧ Rec.Dex.size.toNat ≠ 0 := by decide

theorem RecordOf.long {c : Chain} {pid x k : Pubkey} (is : RecordOf c pid x k) : (c.acctOrEmpty k).data.size ≠ 0 := by
  obtain ⟨-, -, -, m, p, d⟩ := sizes
  rcases is with h | h | ⟨-, h⟩
  · exact h.2.1 ▸ m
  · exact h.2.1 ▸ p
  · exact h.2.1 ▸ d

/-- With the same length and names, the record belongs to the same DEX. -/
private theorem one_home {c c' : Chain} {pid home x k : Pubkey}
    (was : MarketOf c pid home k ∨ PortfolioOf c pid home k)
    (same : SameNames (c.acctOrEmpty k).data (c'.acctOrEmpty k).data) (is : RecordOf c' pid x k) : x = home := by
  obtain ⟨mp, md, pd, -⟩ := sizes
  rcases was with w | w
  · have size := same.size.trans w.2.1
    rcases is with h | h | ⟨-, h⟩
    · exact h.2.2.2.symm.trans ((same.market w.2.1).trans w.2.2.2)
    · exact absurd (size.symm.trans h.2.1) mp
    · exact absurd (size.symm.trans h.2.1) md
  · have size := same.size.trans w.2.1
    rcases is with h | h | ⟨-, h⟩
    · exact absurd (h.2.1.symm.trans size) mp
    · exact h.2.2.2.symm.trans ((same.portfolio w.2.1).trans w.2.2.2)
    · exact absurd (size.symm.trans h.2.1) pd

/-- A market or portfolio belongs to one DEX. -/
theorem one_dex {c : Chain} {pid a b k : Pubkey} (first : MarketOf c pid a k ∨ PortfolioOf c pid a k)
    (second : MarketOf c pid b k ∨ PortfolioOf c pid b k) : a = b :=
  one_home second ⟨rfl, fun _ => rfl, fun _ => rfl⟩ (first.imp id .inl)

/-- Each account stays, or was a record of `home` and still names it (or is gone), or is no record at all. -/
theorem others_of {c c' : Chain} {pid home : Pubkey} (each : ∀ k, c'.acctOrEmpty k = c.acctOrEmpty k ∨
    (MarketOf c pid home k ∨ PortfolioOf c pid home k) ∧ ((c'.acctOrEmpty k).data.size = 0 ∨
      SameNames (c.acctOrEmpty k).data (c'.acctOrEmpty k).data) ∨
    ∀ x, ¬ RecordOf c pid x k ∧ ¬ RecordOf c' pid x k) : OthersStay c c' pid home := by
  intro x k ne is
  rcases each k with same | ⟨was, now⟩ | none_
  · exact same
  · refine absurd ?_ ne
    rcases is with before | after
    · exact one_home was ⟨rfl, fun _ => rfl, fun _ => rfl⟩ before
    · rcases now with gone | same
      · exact absurd gone after.long
      · exact one_home was same after
  · exact absurd is (not_or.mpr (none_ x))

/-- **Every other DEX stays sane.** So a call that keeps `home` sane keeps every sane DEX sane. -/
theorem sane_all {c c' : Chain} {pid home : Pubkey} (later : c.slot.toNat ≤ c'.slot.toNat)
    (others : OthersStay c c' pid home)
    (mine : Sane c pid home → Sane c' pid home) (x : Pubkey) (sane : Sane c pid x) : Sane c' pid x := by
  by_cases here : x = home
  · exact here ▸ mine (here ▸ sane)
  · refine Withdraw.sane_records (later := later) sane fun k is => others x k here ?_
    rcases is with h | h | h | h | h
    · exact .inr (.inr (.inr h))
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))

/-- After the transaction an account is what the call left, or it is gone. -/
theorem after_or_gone {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    (k : Pubkey) : d.after.acctOrEmpty k = d.committed.acctOrEmpty k ∨ (d.after.acctOrEmpty k).data.size = 0 := by
  rw [d.after_eq ok]
  cases get : d.committed.accts k with
  | none =>
    left
    simp only [removeEmptied, Chain.acctOrEmpty, get]
  | some a =>
    by_cases gone : a.lamports = 0 ∧ ¬ SameAcct (d.committed.acctOrEmpty k) (d.c.acctOrEmpty k)
    · right
      simp only [removeEmptied, Chain.acctOrEmpty, get] at gone ⊢
      rw [ite_eq_left gone]
      rfl
    · left
      simp only [removeEmptied, Chain.acctOrEmpty, get] at gone ⊢
      rw [ite_eq_right gone]

end Percolator.Core.Proofs.OtherDexes
