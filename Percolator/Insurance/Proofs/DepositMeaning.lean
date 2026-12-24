import Percolator.Insurance.Proofs.DepositRun

/-!
# Percolator.Insurance.Proofs.DepositMeaning

Op 1 `Deposit`: what the declared checks and the share price say about the accounts.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.DepositMeaning

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open scoped LeanSVM.Verify.Query
open Percolator Percolator.Insurance.Audit Percolator.InsuranceModule Percolator.InsuranceModule.Deposit

variable {x : Query.Inputs (Fin 10)} {a : DepositRead} {b : DepositPlan} {slot : UInt64}

abbrev poolOf (x : Query.Inputs (Fin 10)) : InsPoolView := InsPoolView.readBytes (x.acct pool).data
abbrev receiptOf (x : Query.Inputs (Fin 10)) : InsReceiptView := InsReceiptView.readBytes (x.acct receipt).data
abbrev marketOf (x : Query.Inputs (Fin 10)) : Percolator.Rec.Market := Percolator.Rec.Market.readBytes (x.acct mkt).data

theorem or_eq_zero {u v : UInt64} (h : u ||| v = 0) : u = 0 ∧ v = 0 := by
  exact UInt64.or_eq_zero_iff.mp h

theorem read_ok (h : depositRead.eval x = .ok a) :
    let p := poolOf x
    let r := receiptOf x
    let m := marketOf x
    x.key core ≠ x.pid ∧ p.core = x.key core ∧ p.dex = x.key dex ∧ p.market = x.key mkt ∧
    p.quoteMint = x.key mint ∧ m.marketId = p.marketId ∧ m.status = STATUS_ACTIVE ∧ x.key token = splTokenProgId ∧
    (p.kind = 0 → m.insFronted = 0) ∧ UInt64.ofNat (x.acct receipt).data.size = InsRecOff.size ∧
    (if r.magic = 0 then x.signer receipt = true ∧ r.shares = 0 ∧ r.pending = 0 ∧ r.unlock = 0 ∧
        r.requestSlot = 0 ∧ r.exitCap = 0
      else r.magic = MAGIC_INS_RECPT ∧ r.pool = x.key pool ∧ r.owner = x.key owner) ∧
    0 < byteArrayReadU64 x.ix 1 ∧
    a = { amount := byteArrayReadU64 x.ix 1, minShares := byteArrayReadU64 x.ix 9
          nav := if p.kind = 0 then m.insurance else m.buffer
          total := p.totalShares, shares := r.shares, oldMin := r.minShares, op := poolDepositOp p.kind
          poolKey := x.key pool, ownerKey := x.key owner } := by
  svm_query_ok [depositRead, DslPubkeyQuery.keyEqConst, DslPubkeyQuery.readKey, Query.branch, Rec.Pool.q.marketId,
    Rec.Pool.q.poolKind,
    Rec.Pool.q.totalShares, Rec.Receipt.q.shares, Rec.Receipt.q.minShares, Rec.Receipt.q.pendingWithdrawShares,
    Rec.Receipt.q.withdrawUnlockSlot, Rec.Receipt.q.withdrawRequestSlot, Rec.Receipt.q.exitCapPayout,
    Percolator.Rec.Market.q.marketId, Percolator.Rec.Market.q.status, Percolator.Rec.Market.q.insFronted] at h
  obtain ⟨hSelf, hCore, hDex, hMkt, hMint, hId, hStatus, hTok, hFront, hSize, hRec, hAmt, rfl⟩ := h
  refine ⟨?_, of_decide_eq_true hCore, (of_decide_eq_true hDex).symm, (of_decide_eq_true hMkt).symm,
    (of_decide_eq_true hMint).symm,
    hId.symm, hStatus, of_decide_eq_true hTok, ?_, hSize, ?_, hAmt, ?_⟩
  · exact of_decide_eq_false ((Bool.not_eq_true' _).mp hSelf)
  · intro hKind
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hFront
    exact hFront.resolve_right (fun h => h hKind)
  · change ite (byteArrayReadU32 (x.acct receipt).data (UInt64.toNat 0) = 0) _ _
    split
    · rename_i hZero
      rw [ite_eq_left hZero] at hRec
      svm_query_ok [Query.branch] at hRec
      obtain ⟨hSig, hBits⟩ := hRec
      obtain ⟨h1, h5⟩ := or_eq_zero hBits
      obtain ⟨h1, h4⟩ := or_eq_zero h1
      obtain ⟨h1, h3⟩ := or_eq_zero h1
      obtain ⟨h1, h2⟩ := or_eq_zero h1
      exact ⟨hSig, h1, h2, h3, h4, h5⟩
    · rename_i hZero
      rw [ite_eq_right hZero] at hRec
      svm_query_ok [Query.branch] at hRec
      obtain ⟨hMagic, hPool, hOwner⟩ := hRec
      exact ⟨hMagic, of_decide_eq_true hPool, of_decide_eq_true hOwner⟩
  · congr 1
    unfold poolCashOff
    change _ = ite (byteArrayRead (x.acct pool).data (UInt64.toNat 5) = 0) _ _
    by_cases hKind : byteArrayRead (x.acct pool).data (UInt64.toNat 5) = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hKind), ite_eq_left hKind]
      rfl
    · rw [ite_eq_right (fun h => hKind (beq_iff_eq.mp h)), ite_eq_right hKind]
      rfl

theorem price_ok (h : (depositPrice a slot).eval = .ok b) :
    0 < b.minted ∧ a.minShares ≤ b.minted ∧
    (if a.total = 0 then a.amount.toNat = b.minted.toNat + DEAD_INS_SHARES.toNat ∧
        b.newTotal.toNat = a.nav.toNat + a.amount.toNat
      else 0 < a.nav.toNat ∧ b.minted.toNat = a.amount.toNat * a.total.toNat / a.nav.toNat ∧
        b.newTotal.toNat = a.total.toNat + b.minted.toNat) ∧
    b.newShares.toNat = a.shares.toNat + b.minted.toNat := by
  have addOk {u v r : UInt64} (hAdd : (Query.Scalar.add u v).eval = .ok r) : r.toNat = u.toNat + v.toNat := by
    unfold Query.Scalar.add at hAdd
    obtain ⟨hFit, rfl⟩ := Query.succeeds_test.mp hAdd
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hFit]
  svm_query_ok [depositPrice] at h
  obtain ⟨minted, hMint, hPos, hMin, total, hTotal, shares, hShares, rfl⟩ := h
  refine ⟨hPos, hMin, ?_, addOk hShares⟩
  by_cases hZero : a.total = 0
  · rw [ite_eq_left hZero] at hMint hTotal ⊢
    svm_query_ok [Query.branch] at hMint
    obtain ⟨hBig, rfl⟩ := hMint
    have hLt := UInt64.lt_iff_toNat_lt.mp hBig
    refine ⟨?_, addOk hTotal⟩
    dsimp only
    rw [u64_sub_toNat_noWrap (Nat.le_of_lt hLt)]
    omega
  · rw [ite_eq_right hZero] at hMint hTotal ⊢
    svm_query_ok [Query.branch] at hMint
    obtain ⟨hNav, hMul⟩ := hMint
    unfold Query.Scalar.mulDiv at hMul
    obtain ⟨⟨_, hFit⟩, rfl⟩ := Query.succeeds_test.mp hMul
    refine ⟨UInt64.lt_iff_toNat_lt.mp hNav, ?_, addOk hTotal⟩
    dsimp only
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFit]

end Percolator.Insurance.Proofs.DepositMeaning
