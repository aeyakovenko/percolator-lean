/-
  Percolator.Insurance.Proofs.InsuranceLedgerKit — Shared list-sum algebra, `isInsReceipt`
  helpers, and `op3_lamports_no_wrap` for `InsuranceShareLedger` and `InsuranceOwnerFrame`.
-/
import Percolator.Insurance.Proofs.DepositFrame
import Percolator.Insurance.Proofs.InsuranceOp2Frame
import Percolator.Insurance.Proofs.InsuranceOp0Frame

namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

/-! ### `liveReceiptSum` List Algebra -/

theorem foldl_add_shift {α : Type} (f : α → Nat) (l : List α) (a : Nat) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + f x), ih (f x), Nat.add_assoc]

theorem liveReceiptSum_cons (c : Chain) (pid pk k : Pubkey) (ks : List Pubkey) :
    liveReceiptSum c pid pk (k :: ks) = receiptSharesOf c pid pk k + liveReceiptSum c pid pk ks := by
  unfold liveReceiptSum
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_shift (receiptSharesOf c pid pk) ks (receiptSharesOf c pid pk k)

theorem liveReceiptSum_le_of_pointwise {c1 c2 : Chain} {pid pk : Pubkey} {ks : List Pubkey}
    (h : ∀ k ∈ ks, receiptSharesOf c1 pid pk k ≤ receiptSharesOf c2 pid pk k) :
    liveReceiptSum c1 pid pk ks ≤ liveReceiptSum c2 pid pk ks := by
  induction ks with
  | nil => exact Nat.le_refl 0
  | cons k ks ih =>
    rw [liveReceiptSum_cons, liveReceiptSum_cons]
    exact Nat.add_le_add (h k (List.mem_cons_self)) (ih fun x hx => h x (List.mem_cons_of_mem k hx))

theorem liveReceiptSum_update_mem {c1 c2 : Chain} {pid pk r : Pubkey} {ks : List Pubkey}
    (hNd : ks.Nodup) (hMem : r ∈ ks)
    (hOther : ∀ k ∈ ks, k ≠ r → receiptSharesOf c2 pid pk k ≤ receiptSharesOf c1 pid pk k) :
    liveReceiptSum c2 pid pk ks + receiptSharesOf c1 pid pk r ≤
      liveReceiptSum c1 pid pk ks + receiptSharesOf c2 pid pk r := by
  induction ks with
  | nil => cases hMem
  | cons k ks ih =>
    rw [List.nodup_cons] at hNd
    rw [liveReceiptSum_cons, liveReceiptSum_cons]
    rcases List.mem_cons.mp hMem with rfl | hIn
    · have hRest : liveReceiptSum c2 pid pk ks ≤ liveReceiptSum c1 pid pk ks :=
        liveReceiptSum_le_of_pointwise fun x hx =>
          hOther x (List.mem_cons_of_mem r hx) (fun hEq => hNd.1 (hEq ▸ hx))
      omega
    · have hK : receiptSharesOf c2 pid pk k ≤ receiptSharesOf c1 pid pk k :=
        hOther k List.mem_cons_self (fun hEq => hNd.1 (hEq ▸ hIn))
      have hRest := ih hNd.2 hIn fun x hx hne => hOther x (List.mem_cons_of_mem k hx) hne
      omega

theorem receiptSharesOf_le_liveReceiptSum {c : Chain} {pid pk r : Pubkey} {ks : List Pubkey}
    (hMem : r ∈ ks) :
    receiptSharesOf c pid pk r ≤ liveReceiptSum c pid pk ks := by
  induction ks with
  | nil => cases hMem
  | cons k ks ih =>
    rw [liveReceiptSum_cons]
    rcases List.mem_cons.mp hMem with rfl | hIn
    · omega
    · have := ih hIn
      omega

theorem liveReceiptSum_eq_zero_of_all_zero {c : Chain} {pid pk : Pubkey} {ks : List Pubkey}
    (h : ∀ k ∈ ks, receiptSharesOf c pid pk k = 0) :
    liveReceiptSum c pid pk ks = 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [liveReceiptSum_cons, h k List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem k hx)]

theorem isInsReceipt_eq_of_accts {c1 c2 : Chain} {pid pk k : Pubkey}
    (h : c1.accts k = c2.accts k) :
    isInsReceipt c1 pid pk k = isInsReceipt c2 pid pk k := by
  unfold isInsReceipt
  rw [h]

theorem receiptSharesOf_eq_of_accts {c1 c2 : Chain} {pid pk k : Pubkey}
    (h : c1.accts k = c2.accts k) :
    receiptSharesOf c1 pid pk k = receiptSharesOf c2 pid pk k := by
  unfold receiptSharesOf Chain.acctOrEmpty
  rw [isInsReceipt_eq_of_accts h, h]

theorem isInsReceipt_true_iff {c : Chain} {pid pk k : Pubkey} :
    isInsReceipt c pid pk k = true ↔
      ∃ a, c.accts k = some a ∧ a.owner = pid ∧ a.data.size = InsRecOff.size.toNat ∧
        (InsReceiptView.readBytes a.data).magic = MAGIC_INS_RECPT ∧
        (InsReceiptView.readBytes a.data).pool = pk := by
  unfold isInsReceipt
  cases h : c.accts k with
  | none =>
    simp
  | some a =>
    simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

theorem isInsReceipt_false_of_ne_pool {c : Chain} {pid pk k : Pubkey} {a : ChainAcct}
    (hLk : c.accts k = some a) (hNe : (InsReceiptView.readBytes a.data).pool ≠ pk) :
    isInsReceipt c pid pk k = false := by
  cases h : isInsReceipt c pid pk k with
  | false => rfl
  | true =>
    obtain ⟨a', hLk', _, _, _, hPool⟩ := isInsReceipt_true_iff.mp h
    rw [hLk] at hLk'
    obtain rfl := Option.some.inj hLk'
    exact absurd hPool hNe

theorem isInsReceipt_false_of_ne_magic {c : Chain} {pid pk k : Pubkey} {a : ChainAcct}
    (hLk : c.accts k = some a) (hNe : (InsReceiptView.readBytes a.data).magic ≠ MAGIC_INS_RECPT) :
    isInsReceipt c pid pk k = false := by
  cases h : isInsReceipt c pid pk k with
  | false => rfl
  | true =>
    obtain ⟨a', hLk', _, _, hMag, _⟩ := isInsReceipt_true_iff.mp h
    rw [hLk] at hLk'
    obtain rfl := Option.some.inj hLk'
    exact absurd hMag hNe

theorem isInsReceipt_false_of_owner_ne {c : Chain} {pid pk k : Pubkey}
    (h : ∀ a, c.accts k = some a → a.owner ≠ pid) :
    isInsReceipt c pid pk k = false := by
  cases hR : isInsReceipt c pid pk k with
  | false => rfl
  | true =>
    obtain ⟨a, hLk, hOwn, _, _, _⟩ := isInsReceipt_true_iff.mp hR
    exact absurd hOwn (h a hLk)

theorem magic_pool_ne_recpt : MAGIC_INS_POOL ≠ MAGIC_INS_RECPT := by decide

/-! ### Op 3 (`CloseReceipt`) Lamports No-Wrap Helper -/

theorem op3_lamports_no_wrap {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (_hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 3)
    (hOk : insOk c pid ms sg ix = true)
    {receipt owner : TxAccMeta} {rest : List TxAccMeta} (hMs : ms = receipt :: owner :: rest) :
    (c.acctOrEmpty owner.key).lamports.toNat + (c.acctOrEmpty receipt.key).lamports.toNat < 2 ^ 64 ∧
    metaIsWritable ms receipt.key = true := by
  subst hMs
  let q : Verify.PromiseInsBufDelayedExitFwd.QueueShape := ⟨receipt.isWritable, owner.isWritable, rest, false, false⟩
  have P : StrictInput.Prefix 2 c (Verify.PromiseInsBufDelayedExitFwd.cancelMetas receipt.key owner.key q) sg ix pid :=
    .ofLocal 2 S
  obtain ⟨_, _, room, _, writable, _⟩ := (Verify.PromiseInsBufDelayedExitFwd.close_enabled P.bounds).mp
    ((Verify.PromiseInsBufDelayedExitFwd.close_refines P hOp).1.mp hOk)
  exact ⟨room, writable⟩

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
