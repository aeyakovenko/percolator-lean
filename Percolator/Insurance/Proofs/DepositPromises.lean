import Percolator.Insurance.Proofs.DepositOthers

/-!
# Percolator.Insurance.Proofs.DepositPromises

Op 1 `Deposit`: each promise of `Audit/InsuranceDeposit.lean`, read off `deposited`.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.DepositPromises

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit Percolator.Insurance.Audit.Deposit

/-- What `deposited` says about the named accounts of `d`. -/
theorem facts (d : Percolator.Insurance.Audit.Deposit) (h : d.ok) : ∃ minted newTotal : UInt64,
    minted.toNat = d.minted ∧ newTotal.toNat = d.newTotal ∧ 0 < minted ∧ d.minShares ≤ d.minted ∧
    (d.total d.c ≠ 0 → 0 < d.cash) ∧
    d.worth ≤ d.amount ∧ (d.total d.c = 0 → d.worth + 1000 = d.amount) ∧
    (d.total d.c ≠ 0 → d.cash * d.newTotal ≤ (d.cash + d.amount) * d.total d.c ∧
      (d.amount - d.worth) * d.newTotal < d.newTotal + d.cash) ∧
    d.owner.key ∈ d.sg ∧ PoolBound d.c d.pid d.pool.key d.core.key d.dex.key d.mkt.key d.mint.key ∧
    (d.token.key = splTokenProgId ∨ d.token.key = splToken2022ProgId) ∧
    insMktMatchesPool d.c d.pool.key d.mkt.key = true ∧ d.market.status = STATUS_ACTIVE ∧
    ((d.poolAt d.c).kind = 0 → d.market.insFronted = 0) ∧
    (d.c.acctOrEmpty d.receipt.key).data.size = InsRecOff.size.toNat ∧
    (if (d.receiptAt d.c).magic = 0 then d.receipt.key ∈ d.sg ∧ (d.receiptAt d.c).shares = 0 ∧
        (d.receiptAt d.c).pending = 0 ∧ (d.receiptAt d.c).unlock = 0 ∧ (d.receiptAt d.c).requestSlot = 0 ∧
        (d.receiptAt d.c).exitCap = 0
      else RecBound d.c d.pid d.receipt.key d.pool.key d.owner.key) ∧
    ((d.receiptAt d.c).shares + minted).toNat = d.shares d.c + d.minted ∧
    StaysOurs d.c d.after d.pid d.pool.key ∧ StaysOurs d.c d.after d.pid d.receipt.key ∧
    d.poolAt d.after = { d.poolAt d.c with totalShares := newTotal } ∧
    d.receiptAt d.after = { d.receiptAt d.c with
      magic := MAGIC_INS_RECPT, pool := d.pool.key, owner := d.owner.key
      shares := (d.receiptAt d.c).shares + minted, depositSlot := d.c.slot, startSlot := d.c.slot
      minShares := if (d.receiptAt d.c).shares = 0 then (d.receiptAt d.c).shares + minted
        else min (d.receiptAt d.c).minShares ((d.receiptAt d.c).shares + minted) } ∧
    d.core.key ≠ d.pid ∧ d.src.key ≠ d.vault.key := by
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, rest, minted, newTotal, hMs, _, hSigned, hPool, hTok, hMatch,
    hActive, hFront, _, hSize, hRec, hPos, hMin, hPrice, hBack, hLoss, hSum, hP, hR, hSelf, hNe, _⟩ :=
    deposited (pid := d.pid) (cpi := d.cpi) (linked := d.linked) d.bounds d.isDeposit.1 d.isDeposit.2 h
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
      d.cash * newTotal.toNat ≤ (d.cash + d.amount) * d.total d.c := hLoss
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
  refine ⟨minted, newTotal, hBoth.1, hBoth.2, hPos, hBoth.1 ▸ UInt64.le_iff_toNat_le.mp hMin, ?_, ?_, ?_, ?_,
    hSigned, hPool, hTok, hMatch, hActive, hFront, hSize, hRec, hSum.trans (congrArg _ hBoth.1), hP.1, hR.1, hP.2,
    hR.2, hSelf, hNe⟩
  · intro hz
    rw [ite_eq_right fun e => hz (hZero.mpr e)] at hPrice
    exact hPrice.1
  · exact hWorth ▸ hBack
  · intro hz
    rw [ite_eq_left (hZero.mp hz)] at hLoss
    exact hWorth ▸ hLoss
  · intro hz
    rw [ite_eq_right fun e => hz (hZero.mpr e)] at hLoss
    rw [← hWorth, ← hBoth.2]
    exact hLoss.symm

theorem nothingLeftOut : NothingLeftOut := by
  intro c pid ms sg ix cpi linked hB hPos hOp h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hIx, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ten⟩ :=
    deposited (pid := pid) (cpi := cpi) (linked := linked) hB hPos hOp h
  exact ⟨ten, hIx⟩

theorem fairPrice : FairPrice := by
  intro d h
  obtain ⟨minted, newTotal, hM, hT, hPos, hMin, hCash, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hP, _⟩ := facts d h
  have hTot : (d.poolAt d.after).totalShares = newTotal := congrArg InsPoolView.totalShares hP
  refine ⟨hM ▸ UInt64.lt_iff_toNat_lt.mp hPos, hMin, hCash, (congrArg UInt64.toNat hTot).trans hT, ?_⟩
  rw [hTot]
  exact hP

theorem onlyRoundingIsLost : OnlyRoundingIsLost := by
  intro d h
  obtain ⟨_, _, _, _, _, _, _, hLe, hFirst, hLater, _⟩ := facts d h
  exact ⟨hLe, hFirst, hLater⟩

theorem receiptIsTheOwners : ReceiptIsTheOwners := by
  intro d h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hSigned, _, _, _, _, _, hSize, hRec, hSum, _, hStays, _, hR, _⟩ := facts d h
  refine ⟨hSigned, ⟨(congrArg ChainAcct.owner hStays.only).trans hStays.owner, hStays.size.trans hSize,
    congrArg InsReceiptView.magic hR, congrArg InsReceiptView.pool hR, congrArg InsReceiptView.owner hR⟩,
    (congrArg UInt64.toNat (congrArg InsReceiptView.shares hR)).trans hSum, fun hu => ?_, fun hu => ?_⟩
  · rwa [ite_eq_right (show ¬ (d.receiptAt d.c).magic = 0 from hu)] at hRec
  · rwa [ite_eq_left (show (d.receiptAt d.c).magic = 0 from hu)] at hRec

theorem rightMarket : RightMarket := by
  intro d h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hPool, _, hMatch, hActive, hFront, _, _, _, _, _, _, _, hSelf, _⟩ :=
    facts d h
  exact ⟨hPool, hMatch, hActive, hFront, hSelf⟩

theorem asksCoreForPayment : AsksCoreForPayment := by
  intro d h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hTok, _, _, _, _, _, _, _, _, _, _, _, hNe⟩ := facts d h
  obtain ⟨post, hRun⟩ := ok_run h
  obtain ⟨N, a, made, hRead, hOne, hIs⟩ :=
    DepositPayment.one_call (pid := d.pid) (cpi := d.cpi) (linked := d.linked) d.bounds d.isDeposit.1 d.isDeposit.2 hRun
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := DepositMeaning.read_ok hRead
  have hOp (k : UInt8) : poolDepositOp k = if k = 0 then 8 else 24 := by
    unfold poolDepositOp
    split
    · next h => exact (ite_eq_left (beq_iff_eq.mp h)).symm
    · next h => exact (ite_eq_right fun e => h (beq_iff_eq.mpr e)).symm
  dsimp only at hIs
  rw [hOp] at hIs
  exact ⟨hNe, hTok, made, ⟨post, hRun, hOne⟩, hIs⟩

theorem waitingTimeRestarts : WaitingTimeRestarts := by
  intro d h
  obtain ⟨minted, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hR, _⟩ := facts d h
  have hShares : (d.receiptAt d.after).shares = (d.receiptAt d.c).shares + minted := congrArg InsReceiptView.shares hR
  have hMagic : (d.receiptAt d.after).magic = MAGIC_INS_RECPT := congrArg InsReceiptView.magic hR
  have hPool : (d.receiptAt d.after).pool = d.pool.key := congrArg InsReceiptView.pool hR
  have hOwner : (d.receiptAt d.after).owner = d.owner.key := congrArg InsReceiptView.owner hR
  dsimp only
  rw [hShares, hMagic, hPool, hOwner]
  exact hR

theorem accountsStay : AccountsStay := by
  intro d h a ha
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hP, hR, _⟩ := facts d h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨hP.only, hP.size, hP.live⟩
  · exact ⟨hR.only, hR.size, hR.live⟩

theorem nothingElseChanges : NothingElseChanges := by
  intro d k a h h0 h1 hAt hOwn hLive
  obtain ⟨post, hRun⟩ := ok_run h
  obtain ⟨N, _, _, _, _, _, ten, _⟩ := DepositStages.ran d.bounds d.isDeposit.1 d.isDeposit.2 hRun
  have hAfter : d.after = commitTx d.c d.metas d.sg post := run_eq hRun
  rw [hAfter]
  exact DepositOthers.others_kept N ten d.isDeposit.1 d.isDeposit.2 d.rules.1 d.rules.2 hRun h0 h1 hAt hOwn hLive

end Percolator.Insurance.Proofs.DepositPromises
