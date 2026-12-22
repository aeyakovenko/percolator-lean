import Percolator.Insurance.Proofs.DepositFrame
import Percolator.Insurance.Proofs.DepositWitness

/-!
# Percolator.Insurance.Proofs.DepositPromises

Op 1 `Deposit`: each promise of `Audit/InsuranceDeposit.lean`, read off `depositMintsProRata`.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.DepositPromises

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit Percolator.Insurance.Audit.Deposit

/-- What `depositMintsProRata` says about the named accounts of `d`. -/
theorem facts (d : Percolator.Insurance.Audit.Deposit) (h : d.ok) : ∃ minted newTotal : UInt64,
    minted.toNat = d.minted ∧ newTotal.toNat = d.newTotal ∧ 0 < minted ∧ d.minShares ≤ d.minted ∧
    (d.total d.c ≠ 0 → 0 < d.cash) ∧ (d.total d.c = 0 → d.amount = d.minted + 1000) ∧
    d.worth ≤ d.amount ∧ (d.total d.c = 0 → d.worth + 1000 = d.amount) ∧
    (d.total d.c ≠ 0 → (d.amount - d.worth) * d.newTotal < d.newTotal + d.cash ∧
      (d.cash ≤ d.newTotal → d.amount ≤ d.worth + 1)) ∧
    d.owner.key ∈ d.sg ∧ PoolBound d.c d.pid d.pool.key d.core.key d.dex.key d.mkt.key d.mint.key ∧
    (d.token.key = splTokenProgId ∨ d.token.key = splToken2022ProgId) ∧
    insMktMatchesPool d.c d.pool.key d.mkt.key = true ∧ d.market.status = STATUS_ACTIVE ∧
    ((d.poolAt d.c).kind = 0 → d.market.insFronted = 0) ∧ (d.c.acctOrEmpty d.receipt.key).owner = d.pid ∧
    (d.c.acctOrEmpty d.receipt.key).data.size = InsRecOff.size.toNat ∧
    (if (d.receiptAt d.c).magic = 0 then d.receipt.key ∈ d.sg ∧ (d.receiptAt d.c).shares = 0 ∧
        (d.receiptAt d.c).pending = 0 ∧ (d.receiptAt d.c).unlock = 0 ∧ (d.receiptAt d.c).requestSlot = 0 ∧
        (d.receiptAt d.c).exitCap = 0
      else RecBound d.c d.pid d.receipt.key d.pool.key d.owner.key) ∧
    ((d.receiptAt d.c).shares + minted).toNat = d.shares d.c + d.minted ∧
    (d.funded → StaysOurs d.c d.after d.pid d.pool.key ∧ StaysOurs d.c d.after d.pid d.receipt.key ∧
      d.poolAt d.after = { d.poolAt d.c with totalShares := newTotal } ∧
      d.receiptAt d.after = { d.receiptAt d.c with
        magic := MAGIC_INS_RECPT, pool := d.pool.key, owner := d.owner.key
        shares := (d.receiptAt d.c).shares + minted, depositSlot := d.c.slot, startSlot := d.c.slot
        minShares := if (d.receiptAt d.c).shares = 0 then (d.receiptAt d.c).shares + minted
          else min (d.receiptAt d.c).minShares ((d.receiptAt d.c).shares + minted) }) ∧
    (LocalTxSetup d.c d.metas d.sg d.ix d.pid → d.pid ≠ d.core.key → ∀ k a, k ≠ d.pool.key → k ≠ d.receipt.key →
      d.c.accts k = some a → a.owner = d.pid → a.lamports ≠ 0 →
      ∃ a', d.after.accts k = some a' ∧ a'.owner = d.pid ∧ a'.data = a.data) := by
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, rest, minted, newTotal, hMs, _, hSigned, hPool, hTok, hMatch,
    hActive, hFront, hOwn, hSize, hRec, hPos, hMin, hPrice, hBack, hLoss, hSum, hP, hR, hRest⟩ :=
    depositMintsProRata _ _ _ _ _ _ d.bounds d.isDeposit.1 d.isDeposit.2 h
  simp only [List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  have hDead : DEAD_INS_SHARES.toNat = 1000 := rfl
  have hZero : d.total d.c = 0 ↔ (d.poolAt d.c).totalShares = 0 := UInt64.toNat_inj (b := 0)
  replace hPrice : if (d.poolAt d.c).totalShares = 0 then
      d.amount = minted.toNat + DEAD_INS_SHARES.toNat ∧ newTotal.toNat = d.cash + d.amount
    else 0 < d.cash ∧ minted.toNat = d.amount * d.total d.c / d.cash ∧
      newTotal.toNat = d.total d.c + minted.toNat := hPrice
  replace hLoss : if (d.poolAt d.c).totalShares = 0 then
      minted.toNat * (d.cash + d.amount) / newTotal.toNat + DEAD_INS_SHARES.toNat = d.amount
    else (d.amount - minted.toNat * (d.cash + d.amount) / newTotal.toNat) * newTotal.toNat < newTotal.toNat + d.cash ∧
      (d.cash ≤ newTotal.toNat → d.amount ≤ minted.toNat * (d.cash + d.amount) / newTotal.toNat + 1) := hLoss
  have hBoth : minted.toNat = d.minted ∧ newTotal.toNat = d.newTotal := by
    unfold Deposit.newTotal Deposit.minted
    by_cases hz : d.total d.c = 0
    · rw [ite_eq_left (hZero.mp hz)] at hPrice
      rw [ite_eq_left hz, ite_eq_left hz]
      have h1 : d.amount = minted.toNat + DEAD_INS_SHARES.toNat := hPrice.1
      exact ⟨by omega, hPrice.2⟩
    · rw [ite_eq_right fun e => hz (hZero.mpr e)] at hPrice
      rw [ite_eq_right hz, ite_eq_right hz]
      exact ⟨hPrice.2.1, hPrice.2.2.trans (congrArg _ hPrice.2.1)⟩
  have hWorth : minted.toNat * (d.cash + d.amount) / newTotal.toNat = d.worth := by
    rw [hBoth.1, hBoth.2]
    rfl
  refine ⟨minted, newTotal, hBoth.1, hBoth.2, hPos, hBoth.1 ▸ UInt64.le_iff_toNat_le.mp hMin, ?_, ?_, ?_, ?_, ?_,
    hSigned, hPool, hTok, hMatch, hActive, hFront, hOwn, hSize, hRec, hSum.trans (congrArg _ hBoth.1), ?_, hRest⟩
  · intro hz
    rw [ite_eq_right fun e => hz (hZero.mpr e)] at hPrice
    exact hPrice.1
  · intro hz
    rw [ite_eq_left (hZero.mp hz)] at hPrice
    exact hPrice.1.trans (congrArg (· + 1000) hBoth.1)
  · exact hWorth ▸ hBack
  · intro hz
    rw [ite_eq_left (hZero.mp hz)] at hLoss
    exact hWorth ▸ hLoss
  · intro hz
    rw [ite_eq_right fun e => hz (hZero.mpr e)] at hLoss
    rw [← hWorth, ← hBoth.2]
    exact hLoss
  · intro hf
    exact ⟨(hP hf.1).1, (hR hf.2).1, (hP hf.1).2, (hR hf.2).2⟩

theorem nothingLeftOut : NothingLeftOut := by
  intro c pid ms sg ix cpi hB hPos hOp h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, hIx, _⟩ := depositMintsProRata _ _ _ _ _ _ hB hPos hOp h
  exact ⟨by
    simp only [List.length_cons]
    omega, hIx⟩

theorem fairPrice : FairPrice := by
  intro d h
  obtain ⟨minted, newTotal, hM, hT, hPos, hMin, hCash, _, _, _, _, _, _, _, _, _, _, _, _, _, hSum, hF, _⟩ := facts d h
  refine ⟨hM ▸ UInt64.lt_iff_toNat_lt.mp hPos, hMin, hCash, fun hf => ?_⟩
  obtain ⟨_, _, hP, hR⟩ := hF hf
  have hTot : (d.poolAt d.after).totalShares = newTotal := congrArg InsPoolView.totalShares hP
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg UInt64.toNat (congrArg InsReceiptView.shares hR)).trans hSum
  · exact (congrArg UInt64.toNat hTot).trans hT
  · rw [hTot]
    exact hP

theorem onlyRoundingIsLost : OnlyRoundingIsLost := by
  intro d h
  obtain ⟨_, _, _, _, _, _, _, _, hLe, hFirst, hLater, _⟩ := facts d h
  exact ⟨hLe, hFirst, hLater⟩

theorem receiptIsTheOwners : ReceiptIsTheOwners := by
  intro d h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hSigned, _, _, _, _, _, hOwn, hSize, hRec, _⟩ := facts d h
  refine ⟨hSigned, hOwn, hSize, fun hu => ?_, fun hu => ?_⟩
  · rwa [ite_eq_right (show ¬ (d.receiptAt d.c).magic = 0 from hu)] at hRec
  · rwa [ite_eq_left (show (d.receiptAt d.c).magic = 0 from hu)] at hRec

theorem rightMarket : RightMarket := by
  intro d h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hPool, _, hMatch, hActive, hFront, _⟩ := facts d h
  exact ⟨hPool, hMatch, hActive, hFront⟩

theorem asksCoreForPayment : AsksCoreForPayment := by
  intro d h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hTok, _⟩ := facts d h
  obtain ⟨post, hRun⟩ := ok_run h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hMs, hCore, hDex, hMkt, hMint, _, hNe, hCalls⟩ :=
    DepositPayment.depositAsksCoreForPayment _ _ _ _ _ _ _ d.bounds d.isDeposit.1 d.isDeposit.2 hRun
  simp only [List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  refine ⟨hNe, hTok, post, hRun, ?_⟩
  unfold Deposit.poolAt
  rw [hCalls, hCore, hDex, hMkt, hMint]

theorem waitingTimeRestarts : WaitingTimeRestarts := by
  intro d h hf
  obtain ⟨minted, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hF, _⟩ := facts d h
  obtain ⟨_, _, _, hR⟩ := hF hf
  have hShares : (d.receiptAt d.after).shares = (d.receiptAt d.c).shares + minted := congrArg InsReceiptView.shares hR
  dsimp only
  rw [hShares]
  exact hR

theorem accountsStay : AccountsStay := by
  intro d h hf a ha
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hF, _⟩ := facts d h
  obtain ⟨hP, hR, _⟩ := hF hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact hP
  · exact hR

theorem nothingElseChanges : NothingElseChanges := by
  intro d k a h S hNe h0 h1 hAt hOwn hLive
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRest⟩ := facts d h
  obtain ⟨a', hAt', hOwn', hData⟩ := hRest S hNe k a h0 h1 hAt hOwn hLive
  unfold Chain.acctOrEmpty
  rw [hAt']
  exact ⟨hOwn', hData⟩

theorem promises : Promises :=
  ⟨nothingLeftOut, fairPrice, onlyRoundingIsLost, receiptIsTheOwners, rightMarket, asksCoreForPayment,
    waitingTimeRestarts, accountsStay, nothingElseChanges, DepositWitness.depositWorks⟩

end Percolator.Insurance.Proofs.DepositPromises
