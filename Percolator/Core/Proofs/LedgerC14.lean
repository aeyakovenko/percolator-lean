import Percolator.Core.Proofs.LedgerC13
import Percolator.Core.Proofs.TradeMatcher
import Percolator.Verify.AbstractSimpleSpecs

/-!
# Percolator.Core.Proofs.LedgerC14

Kernel-pure proofs for **C14 (`PflMarginHeaderLedger`)** over REAL compiled `Percolator.Core.dispatch`:
1. **Genesis (`InitPortfolio`, Op 5):** `initPortfolio_effect` guarantees all 8 leg slots equal
   `zeroLeg` and the header has `legCount = 0`, `totalLockedMm = 0`, `totalMm = 0`, `totalIm = 0`,
   hence `activeLegCount = 0` and `pflTotalsExact`.
2. **All-21-Op Step Preservation:** Direct projection of `core_step_preserves_ledger` (`LedgerC13.lean`).
3. **Op 23 External Matcher CPI Preservation:** Direct projection of
   `tradeWithMatcherAuthSolvencyAndFrame_proved` (`TradeMatcher.lean`).
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Verify.AbstractSimpleSpecs
open Percolator.Verify.TypedChainComposition (routeOK)

private theorem activeLegCount_zero_of_all_inactive {d : ByteArray}
    (hZero : ∀ j, j < MAX_LEGS.toNat → (legAt d j).active = 0) :
    activeLegCount d = 0 := by
  have hAux : ∀ (ls : List Nat) (acc : Nat),
      (∀ j ∈ ls, j < MAX_LEGS.toNat) →
      ls.foldl (fun s j => if (legAt d j).active = 0 then s else s + 1) acc = acc := by
    intro ls
    induction ls with
    | nil =>
      intro acc _
      rfl
    | cons j rest ih =>
      intro acc hMem
      have hj : (legAt d j).active = 0 := hZero j (hMem j (List.mem_cons_self ..))
      simp only [List.foldl_cons, hj, ↓reduceIte]
      exact ih acc (fun x hx => hMem x (List.mem_cons_of_mem j hx))
  unfold activeLegCount
  exact hAux (List.range MAX_LEGS.toNat) 0 (fun _ hj => List.mem_range.mp hj)

private theorem sumActiveLegField_zero_of_all_inactive (f : Leg → UInt64) {d : ByteArray}
    (hZero : ∀ j, j < MAX_LEGS.toNat → (legAt d j).active = 0) :
    sumActiveLegField f d = 0 := by
  have hAux : ∀ (ls : List Nat) (acc : Nat),
      (∀ j ∈ ls, j < MAX_LEGS.toNat) →
      ls.foldl (fun s j =>
        let l := legAt d j
        if l.active = 0 then s else s + (f l).toNat) acc = acc := by
    intro ls
    induction ls with
    | nil =>
      intro acc _
      rfl
    | cons j rest ih =>
      intro acc hMem
      have hj : (legAt d j).active = 0 := hZero j (hMem j (List.mem_cons_self ..))
      simp only [List.foldl_cons, hj, ↓reduceIte]
      exact ih acc (fun x hx => hMem x (List.mem_cons_of_mem j hx))
  unfold sumActiveLegField
  exact hAux (List.range MAX_LEGS.toNat) 0 (fun _ hj => List.mem_range.mp hj)

/-- **C14 Portfolio Header Margin Ledger (Genesis + All-21-Op Step + Op 23 Arbitrary-`hCpi` Preservation).** -/
theorem pflMarginHeaderLedger_proved : PflMarginHeaderLedger := by
  refine ⟨?_, ?_, ?_⟩
  · intro c pid ms sg ix S hLive _ hOp hOk
    have hSuc : ∃ t, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t := by
      unfold coreOk Contract.succeeded at hOk
      cases hD : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
      | err _ _ =>
        rw [hD] at hOk
        cases hOk
      | ok u t =>
        cases u
        exact ⟨t, rfl⟩
    obtain ⟨t, hDisp⟩ := hSuc
    have hRun : SimpleOps.handleInitPortfolio ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t := by
      obtain ⟨o, hCode, hHand⟩ := routeOK S.bounds (hCpi := defaultCpiHandler) hDisp
      have hEqOp : o = .initPortfolio := by
        have hC : o.code = IxOp.initPortfolio := hCode.symm.trans hOp
        cases o
        all_goals first | rfl | exact absurd hC (by decide)
      subst hEqOp
      exact hHand
    obtain ⟨⟨b, _, ⟨p', hp', _, _, hHdr, hSlots⟩, _⟩, _⟩ :=
      initPortfolio_effect S.bounds hLive hRun
    have hLen : 3 ≤ ms.length := b.tx.hLen
    rcases ms with _ | ⟨dex, _ | ⟨pfl, _ | ⟨owner, rest⟩⟩⟩
    · simp at hLen
    · simp at hLen
    · simp at hLen
    · have hRc : runCore c pid (dex :: pfl :: owner :: rest) sg ix =
          commitTx c (dex :: pfl :: owner :: rest) sg t := by
        unfold runCore executeChainTxn
        change (match Percolator.Core.dispatch ACC_MEM_LO
            (serializeTx c (dex :: pfl :: owner :: rest) sg ix pid) with
          | .ok () sPost => commitTx c (dex :: pfl :: owner :: rest) sg sPost
          | .err _ _ => c) = _
        rw [hDisp]
      have hAllZero : ∀ j, j < MAX_LEGS.toNat →
          (legAt p'.data j).active = 0 ∧ (legAt p'.data j).lockedMm = 0 ∧
          (legAt p'.data j).cachedMm = 0 ∧ (legAt p'.data j).cachedIm = 0 := by
        intro j hj
        have hL : legAt p'.data j = zeroLeg := hSlots j hj
        rw [hL]
        exact ⟨rfl, rfl, rfl, rfl⟩
      have hActZero : ∀ j, j < MAX_LEGS.toNat → (legAt p'.data j).active = 0 :=
        fun j hj => (hAllZero j hj).1
      have hMag : (PortfolioHeader.readBytes p'.data).magic = MAGIC_PORTFOLIO := by
        rw [hHdr]
      have hDex : (PortfolioHeader.readBytes p'.data).dex = dex.key := by
        rw [hHdr]
        rfl
      have hLc0 : (PortfolioHeader.readBytes p'.data).legCount = 0 := by
        rw [hHdr]
        rfl
      have hLk0 : (PortfolioHeader.readBytes p'.data).totalLockedMm = 0 := by
        rw [hHdr]
        rfl
      have hMm0 : (PortfolioHeader.readBytes p'.data).totalMm = 0 := by
        rw [hHdr]
        rfl
      have hIm0 : (PortfolioHeader.readBytes p'.data).totalIm = 0 := by
        rw [hHdr]
        rfl
      have hExact : pflTotalsExact p'.data := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hLk0, sumActiveLegField_zero_of_all_inactive Leg.lockedMm hActZero]
          rfl
        · rw [hMm0, sumActiveLegField_zero_of_all_inactive Leg.cachedMm hActZero]
          rfl
        · rw [hIm0, sumActiveLegField_zero_of_all_inactive Leg.cachedIm hActZero]
          rfl
        · intro j hj
          dsimp only
          intro _
          obtain ⟨_, h1, h2, h3⟩ := hAllZero j hj
          exact ⟨h1, h2, h3⟩
      refine ⟨dex, pfl, owner, rest, p', rfl, hRc.symm ▸ hp',
        hMag, hDex, hLc0, activeLegCount_zero_of_all_inactive hActZero,
        hLk0, hMm0, hIm0, hAllZero, hExact⟩
  · intro c pid dexKey vaultKey vaultBump ms sg ix hInv hSetup hLive hNe22 hNoSg hSc
    have hPost := (core_step_preserves_ledger hInv hSetup hLive hNe22 hNoSg hSc).1
    exact hPost.2.2
  · intro c pid ms sg ix hCpi hB hLive hPos hOp hOk
    obtain ⟨dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, rest, d', pT', pL',
      hMs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpT', hpL',
      _, _, _, _, _, _, _, _, _, hTExact, hLExact, _, _⟩ :=
      tradeWithMatcherAuthSolvencyAndFrame_proved c pid ms sg ix hCpi hB hLive hPos hOp hOk
    exact ⟨dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, rest, pT', pL',
      hMs, hpT', hpL', hTExact, hLExact⟩

end Percolator.Core.Proofs
