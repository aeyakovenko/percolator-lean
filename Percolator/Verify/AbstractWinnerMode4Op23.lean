import Percolator.Verify.AbstractWinnerMode4Setup
import Percolator.Verify.TypedOp23LpGrowDispatch
import LeanSVM.Verify.Hygiene

/-!
Chain-level (`AccountDb` / `commitTx`) lift of compiled Op 23 `mode = 4` LP-growing fills
(`TypedOp23LpGrowDispatch.dispatch_oracleAmm_lpGrow_mode4_entry_exists`), covering `kind : LpStartKind`
and both taker directions (`takerIsLong = 0` close-Long, `takerIsLong ≠ 0` close-Short) (Issue #173).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerMode4Op23

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto LeanSVM.Verify.ChainLiveness
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.TypedArrayAuto
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23LpGrowModel
open Percolator.Verify.TypedOp23LpGrowHyps Percolator.Verify.TypedOp23LpGrowPreHyps
open Percolator.Verify.TypedOp23LpGrowMatcher Percolator.Verify.TypedOp23LpGrowDispatch
open Percolator.Verify.TypedVaultLpOracleAmmFront
open Percolator.Verify.AbstractWinnerFrontedOp23Core Percolator.Verify.AbstractWinnerFrontedSetup
open Percolator.Verify.AbstractWinnerMode4Setup

/-- Chain-level compiled Op 23 (`mode = 4` LP-growing via `dispatch_oracleAmm_lpGrow_mode4_entry_exists`)
    commit step on `AccountDb`, preserving all non-target accounts and sibling legs. -/
theorem op23_oracleAmm_lpGrow_commit_step
    (K : WinnerFrontedKeys) {c0 : Chain} {d0 m0 fW0 fLp0 : ChainAcct}
    {trailKeys : List Pubkey} {ix23 : ByteArray} {px fq : UInt64}
    {kind : LpStartKind} {side : UInt8}
    (P : Mode4Op23Pre K c0 d0 m0 fW0 fLp0 trailKeys ix23 px fq kind side) :
    let metas23 := op23Mode4Metas K trailKeys
    let s0 := P.b.sPreCpi (oracleAmmCpiHandler K.matcherProgKey c0.slot)
    let c1 := commitTx c0 metas23 [K.ownerWKey] (Core.entrypoint ACC_MEM_LO s0).2
    Op23Mode4CalleeLinkedStep K trailKeys ix23 c0 c1 ∧ ChainDataBounded c1 ∧ c1.slot = c0.slot ∧
    (∃ d1 m1 fW1 fLp1,
      c1.accts K.dexKey = some d1 ∧ c1.accts K.mktKey = some m1 ∧
      c1.accts K.pflWKey = some fW1 ∧ c1.accts K.lpPflKey = some fLp1 ∧
      d1.owner = K.pid ∧ m1.owner = K.pid ∧ fW1.owner = K.pid ∧
      d1.data.size = Dex.size.toNat ∧ m1.data.size = Market.size.toNat ∧
      fW1.data.size = portfolioLayout.totalSize.toNat ∧
      Dex.readBytes d1.data = hoPostDex kind P.H.D P.H.M P.H.HSell P.H.HBuy P.H.LSell P.H.LBuy K.mktKey fq ∧
      Market.readBytes m1.data = hoPostMkt kind P.H.M P.H.HSell P.H.HBuy P.H.LSell P.H.LBuy K.mktKey
        (lpGrowHoMode side) fq px ∧
      PortfolioHeader.readBytes fW1.data = hoPostHdrSell kind P.H.M P.H.HSell P.H.HBuy P.H.LSell P.H.LBuy
        K.mktKey (lpGrowHoMode side) fq px P.tail.sCore.slot ∧
      portfolioLayout.readSlotBytes fW1.data P.H.slotSell.toNat = hoPostLegSell kind P.H.M P.H.HSell
        P.H.HBuy P.H.LSell P.H.LBuy K.mktKey (lpGrowHoMode side) fq P.tail.sCore.slot ∧
      (∀ j, j < 8 → j ≠ P.H.slotSell.toNat →
        portfolioLayout.readSlotBytes fW1.data j = portfolioLayout.readSlotBytes fW0.data j) ∧
      portfolioLayout.readSlotBytes fLp1.data P.H.slotBuy.toNat = hoPostLegBuy kind P.H.M P.H.HSell
        P.H.HBuy P.H.LSell P.H.LBuy K.mktKey (lpGrowHoMode side) fq px P.tail.sCore.slot) ∧
    (∀ k, k ≠ K.dexKey → k ≠ K.pflWKey → k ≠ K.lpPflKey → k ≠ K.matcherCtxKey → k ≠ K.mktKey →
      c1.accts k = c0.accts k) := by
  dsimp only
  have hAcct (i : Fin (8 + trailKeys.length)) (k : Pubkey) (a : ChainAcct) (hk : P.b.key i = k)
      (ha : c0.accts k = some a) : P.b.acct i = a := by
    change c0.acctOrEmpty (P.b.key i) = a
    unfold Chain.acctOrEmpty
    rw [hk, ha]
  have hA0 := hAcct ⟨0, by omega⟩ K.dexKey d0 rfl P.hd0
  have hA1 := hAcct ⟨1, by omega⟩ K.pflWKey fW0 rfl P.hfW0
  have hA3 := hAcct ⟨3, by omega⟩ K.lpPflKey fLp0 rfl P.hfLp0
  have hA6 := hAcct ⟨6, by omega⟩ K.mktKey m0 rfl P.hm0
  have hLen6 : 6 ≤ (op23Mode4Metas K trailKeys).length := by simp [op23Mode4Metas, op23AmmMetas]
  have hW := matcherFront_wire P.b.hB hLen6 P.front
  obtain ⟨_, _, _, _, hFd, hFt, hFlp, hFmc, _, _, _, hFrontMem0, _⟩ := matcherFront_wire P.b.hB hLen6 P.front
  change P.f.dData = P.b.dataPtr 0 at hFd
  change P.f.takerData = P.b.dataPtr 1 at hFt
  change P.f.lpData = P.b.dataPtr 3 at hFlp
  change P.f.mcData = P.b.dataPtr 5 at hFmc
  have hCtxSpan : SpanValid P.f.mcData AmmOff.size := by
    have hSp5 := (P.b.slot_spanValid (P.hNd ⟨5, by omega⟩)).1
    have hSzLt : (P.b.acct ⟨5, by omega⟩).data.size < 2 ^ 64 := by
      have := P.b.hB.2.1 (P.b.accMeta ⟨5, by omega⟩)
        (List.getElem_mem (by simp [op23Mode4Metas, op23AmmMetas]))
      change (P.b.acct ⟨5, by omega⟩).data.size + _ < _ at this
      omega
    have hEnd := hSp5.2
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt] at hEnd
    exact ⟨hFmc ▸ hSp5.1, hFmc ▸ (Nat.lt_of_le_of_lt (Nat.add_le_add_left P.hMcSz _) hEnd)⟩
  have hOpMem : (P.b.sPreCpi (oracleAmmCpiHandler K.matcherProgKey c0.slot)).readU8
      (afterAccsPtr ACC_MEM_LO P.b.specs + 8) = 23 := by
    have h0 : (P.b.sPreCpi (oracleAmmCpiHandler K.matcherProgKey c0.slot)).readU8
        (afterAccsPtr ACC_MEM_LO P.b.specs + 8 + 0) = 23 :=
      (serializeTxWithCpi_readU8 c0 _ [K.ownerWKey] ix23 K.pid _ _).trans
        ((ChainLiveness.serializeTx_ix_readU8 c0 _ [K.ownerWKey] ix23 K.pid P.b.hB 0 P.hLen).trans P.hOp)
    rwa [u64_add_0] at h0
  obtain ⟨t1, _, _, hHnd, hDisp, hEntry, hCore, hOut, hSibTk, _⟩ :=
    dispatch_oracleAmm_lpGrow_mode4_entry_exists P.front P.ammEntry P.syscall P.retAgree P.ammHdr
      P.tail hCtxSpan P.hSide P.hMkt P.hQuoteOk P.H
      (P.b.validInputWithCpi (oracleAmmCpiHandler K.matcherProgKey c0.slot)).parseIxOnly_valid
      ((UInt64.toNat_ofNat_of_lt (Nat.lt_of_le_of_lt P.hIxSz (by decide))).symm ▸ P.hLen) hOpMem
  obtain ⟨t1', hCore', hCoreMem, _⟩ := dispatchOfferCore_lpGrow_mode4_exists (P.hMkt ▸ P.tail.quad) P.H
  have htEq : t1' = t1 := by
    cases hCore'.symm.trans hCore
    rfl
  subst htEq
  have hWrBounds := matcherOfferWrite_facts_general (bound := STACK_MEM_HI.toNat)
    (Nat.le_trans P.tail.argsBound (Nat.le_trans P.tail.ctxAbove (by
      have := P.tail.ctxHi
      omega)))
    (Nat.le_refl _) P.tail.write
  have hWrMem : MemStackOr P.tail.sLoop P.tail.sCore (fun _ => False) := fun x hx =>
    hWrBounds.1 x (fun h => h.elim (fun hlt => (not_or.mp hx).1 hlt) False.elim)
  rw [P.H.argsRead.2.1.symm.trans hWrBounds.2.2.2.2.2.2.1,
    P.H.argsRead.2.2.1.symm.trans hWrBounds.2.2.2.2.2.2.2.1, P.H.mktKeySell.symm.trans P.hLegMkt] at hOut
  have hFrontMem : MemStackOr (P.b.sPreCpi (oracleAmmCpiHandler K.matcherProgKey c0.slot)) P.sM
      (fun _ => False) := fun x hx => hFrontMem0 x (Nat.le_of_not_lt (not_or.mp hx).1)
  have hPreCoreMc : MemStackOr (P.b.sPreCpi (oracleAmmCpiHandler K.matcherProgKey c0.slot))
      P.tail.sCore (dirtyData P.b [⟨5, by omega⟩]) :=
    (hFrontMem.weaken (fun _ => False.elim)).trans_same
      (P.hCpiFrame.trans_same ((P.tail.frame.trans_same hWrMem).weaken (fun _ => False.elim)))
  have hPreCoreMem : MemStackOr (P.b.sPreCpi (oracleAmmCpiHandler K.matcherProgKey c0.slot))
      P.tail.sCore (dirtyData P.b (op23DirtyN trailKeys.length)) :=
    hPreCoreMc.weaken fun x ⟨i, hi, hnd, hIn⟩ => by
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
      have hi5 : i = ⟨5, by omega⟩ := Fin.ext hi
      exact ⟨⟨5, by omega⟩, by simp [op23DirtyN], hi5 ▸ hnd, hi5 ▸ hIn⟩
  have hCoreDirty : MemStackOr P.tail.sCore t1' (dirtyData P.b (op23DirtyN trailKeys.length)) := fun x hx =>
    hCoreMem x (fun h => hx (h.elim Or.inl (fun hw => Or.inr (by
      have add0 (p : Ptr) : p + 0 = p := u64_add_0 p
      rw [hFd, hFt, hFlp] at hw
      rcases hw with hD | hM | hL | hS
      · exact in_dirtyData (i := ⟨0, by omega⟩) (by simp [op23DirtyN]) (P.hNd _) (off := 0) (size := Dex.size)
          (hA0 ▸ Nat.le_of_eq P.hSz.1.symm) (by simpa [add0] using hD)
      · exact in_dirtyData (i := ⟨6, by omega⟩) (by simp [op23DirtyN]) (P.hNd _) (off := 0) (size := Market.size)
          (hA6 ▸ Nat.le_of_eq P.hSz.2.2.2.symm) (by simpa [add0] using hM)
      · exact in_dirtyData (i := ⟨1, by omega⟩) (by simp [op23DirtyN]) (P.hNd _) (off := 0) (size := PflOff.size)
          (hA1 ▸ Nat.le_of_eq P.hSz.2.1.symm) (by simpa [add0] using hL)
      · exact in_dirtyData (i := ⟨3, by omega⟩) (by simp [op23DirtyN]) (P.hNd _) (off := 0) (size := PflOff.size)
          (hA3 ▸ Nat.le_of_eq P.hSz.2.2.1.symm) (by simpa [add0] using hS)))))
  have hWritable : ∀ j ∈ op23DirtyN trailKeys.length, WritableSlot P.b j := fun j hj => ⟨P.hNd j, by
    simp only [op23DirtyN, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    all_goals exact metaIsWritable_of_getElem _ _ (by simp [op23Mode4Metas, op23AmmMetas])⟩
  have hPreMemEq : (P.b.sPreCpi (oracleAmmCpiHandler K.matcherProgKey c0.slot)).mem = P.b.sPre.mem :=
    serializeTxWithCpi_mem c0 _ [K.ownerWKey] ix23 K.pid _
  have hDf := TxCommitFrame.of_memStackOr (sPre := P.b.sPreCpi (oracleAmmCpiHandler K.matcherProgKey c0.slot))
    (b := P.b) (dirty := op23DirtyN trailKeys.length) hPreMemEq (hPreCoreMem.trans_same hCoreDirty)
    hWritable (op23Mode4_absent P.b)
  have rb0 := hDf.readback ⟨0, by omega⟩ (by simp [op23DirtyN])
  have rb1 := hDf.readback ⟨1, by omega⟩ (by simp [op23DirtyN])
  have rb3 := hDf.readback ⟨3, by omega⟩ (by simp [op23DirtyN])
  have rb6 := hDf.readback ⟨6, by omega⟩ (by simp [op23DirtyN])
  have hProgKey := hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let inv := decodeCpiInvocation P.sM.mem P.f.wire.1 P.f.wire.2.1 P.f.wire.2.2 0 0
    P.sM.callerProgramId P.sM.txDataAllocated P.sM.callerSlotPrivileges
    P.sM.slot P.sM.epochStartTimestamp P.sM.epoch P.sM.leaderScheduleEpoch
    P.sM.unixTimestamp P.sM.rent P.sM.callerSlotOrigDataLens
  have hProg : isProgInv K.matcherProgKey P.sM.mem inv := by
    rw [show (mkCanonBundle (progId := K.pid) P.b.hB hLen6).key 4 = K.matcherProgKey from rfl] at hProgKey
    unfold isProgInv
    rw [show inv.progKeyPtr = AccountView.keyPtr ((mkCanonBundle (progId := K.pid) P.b.hB hLen6).slotPtr 4) from
      hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact ⟨congrArg Pubkey.w0 hProgKey, congrArg Pubkey.w1 hProgKey,
      congrArg Pubkey.w2 hProgKey, congrArg Pubkey.w3 hProgKey⟩
  obtain ⟨_, _, _, proposal, hCall, _⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ P.sM P.sC P.syscall
  have hCall' : oracleAmmCpiHandler K.matcherProgKey c0.slot P.sM.mem inv = (0, proposal) := hW.1 ▸ hCall
  unfold oracleAmmCpiHandler at hCall'
  rw [(isProgInvBool_eq_true_iff K.matcherProgKey P.sM.mem inv).mpr hProg] at hCall'
  simp only [↓reduceIte] at hCall'
  cases hMar : marshalCpiCalleeState K.matcherProgKey P.sM.mem inv with
  | none =>
    rw [hMar] at hCall'
    exact absurd (Prod.mk.inj hCall').1 (by decide)
  | some cs =>
    rw [hMar] at hCall'
    dsimp only at hCall'
    cases hAmmD : OracleAmmMatcher.dispatch ACC_MEM_LO { cs with slot := c0.slot } with
    | err e _ =>
      rw [hAmmD] at hCall'
      have hE0 : (if e == 0 then 1 else e) = 0 := (Prod.mk.inj hCall').1
      split at hE0
      · exact absurd hE0 (by decide)
      · exact absurd (beq_iff_eq.mpr hE0) (by assumption)
    | ok u cs' =>
      cases u
      have hAmmEnt : OracleAmmMatcher.entrypoint ACC_MEM_LO { cs with slot := c0.slot } = (0, cs') := by
        unfold OracleAmmMatcher.entrypoint SolanaM.runEntry
        rw [hAmmD]
      have hEntryEq :
          (Core.entrypoint ACC_MEM_LO (P.b.sPreCpi (oracleAmmCpiHandler K.matcherProgKey c0.slot))).2 = t1' :=
        congrArg Prod.snd hEntry
      have hSz1b : (P.b.acct ⟨1, by omega⟩).data.size = portfolioLayout.totalSize.toNat :=
        (congrArg (fun (a : ChainAcct) => a.data.size) hA1).trans P.hSz.2.1
      have hSz3b : (P.b.acct ⟨3, by omega⟩).data.size = portfolioLayout.totalSize.toNat :=
        (congrArg (fun (a : ChainAcct) => a.data.size) hA3).trans P.hSz.2.2.1
      refine ⟨⟨P.f, P.sM, P.sC, cs, cs', t1', P.front, hProg, hMar, hAmmEnt, P.syscall, hDisp, hEntry,
          by rw [hEntryEq]⟩,
        hEntryEq.symm ▸ hDf.chainDataBounded P.hc0, hEntryEq.symm ▸ rfl,
        ⟨_, _, _, _, hEntryEq.symm ▸ rb0.lookup, hEntryEq.symm ▸ rb6.lookup,
          hEntryEq.symm ▸ rb1.lookup, hEntryEq.symm ▸ rb3.lookup,
          (hEntryEq.symm ▸ rb0.owner_eq).trans ((congrArg ChainAcct.owner hA0).trans P.hOwn.1),
          (hEntryEq.symm ▸ rb6.owner_eq).trans ((congrArg ChainAcct.owner hA6).trans P.hOwn.2.1),
          (hEntryEq.symm ▸ rb1.owner_eq).trans ((congrArg ChainAcct.owner hA1).trans P.hOwn.2.2),
          (hEntryEq.symm ▸ rb0.data_size_eq).trans ((congrArg (fun (a : ChainAcct) => a.data.size) hA0).trans P.hSz.1),
          (hEntryEq.symm ▸ rb6.data_size_eq).trans
            ((congrArg (fun (a : ChainAcct) => a.data.size) hA6).trans P.hSz.2.2.2),
          (hEntryEq.symm ▸ rb1.data_size_eq).trans hSz1b,
          (hEntryEq.symm ▸ (hFd ▸ rb0.readStruct (svm_codec Dex) (hA0 ▸ Nat.le_of_eq P.hSz.1.symm)).trans hOut.1),
          (hEntryEq.symm ▸ (rb6.readStruct (svm_codec Market) (hA6 ▸ Nat.le_of_eq P.hSz.2.2.2.symm)).trans hOut.2.1),
          (hEntryEq.symm ▸ (hFt ▸ rb1.readStruct (svm_codec PortfolioHeader)
            (Nat.le_trans (by decide) (Nat.le_of_eq hSz1b.symm))).trans hOut.2.2.1),
          ?_, ?_, ?_⟩,
        fun k hk0 hk1 hk3 hk5 hk6 => hEntryEq.symm ▸ hDf.unchanged (key := k) (by
          simp only [dirtyKeys, op23DirtyN, List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false, not_or]
          exact ⟨hk0, hk1, hk3, hk5, hk6⟩)⟩
      · have hL := leg_readback_eq rb1 (Nat.le_of_eq hSz1b.symm) P.H.hiSell
        dsimp only at hL
        rw [UInt64.ofNat_toNat, ← hFt] at hL
        exact hEntryEq.symm ▸ hL.trans hOut.2.2.2.2.1
      · intro j hj hNe
        have hL := leg_readback_eq rb1 (Nat.le_of_eq hSz1b.symm) hj
        dsimp only at hL
        rw [← hEntryEq] at hL
        have hJ : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt (Nat.lt_trans hj (by decide))
        have hNeU : UInt64.ofNat j ≠ P.H.slotSell := fun heq => hNe (hJ.symm.trans (congrArg UInt64.toNat heq))
        have hPreL := (portfolioLayout.readBytes_pre P.b (P.hNd ⟨1, by omega⟩) (Nat.le_of_eq hSz1b.symm)).2.1 j hj
        dsimp only at hPreL
        rw [hA1] at hPreL
        have hFrL := leg_mcFrameN P.b (P.hNd ⟨1, by omega⟩) (P.hNd ⟨5, by omega⟩) hPreMemEq hSz1b hPreCoreMc hj
        rw [hL, hEntryEq, ← hFt, hSibTk (UInt64.ofNat j) (hJ.symm ▸ hj) hNeU, hFt, hFrL]
        exact hPreL.symm
      · have hL := leg_readback_eq rb3 (Nat.le_of_eq hSz3b.symm) P.H.hiBuy
        dsimp only at hL
        rw [UInt64.ofNat_toNat, ← hFlp] at hL
        exact hEntryEq.symm ▸ hL.trans hOut.2.2.2.2.2.1

#print axioms op23_oracleAmm_lpGrow_commit_step
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerMode4Op23."

end Percolator.Verify.AbstractWinnerMode4Op23
