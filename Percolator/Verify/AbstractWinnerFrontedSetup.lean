import Percolator.Verify.AbstractWinnerFrontedOp23
import Percolator.Verify.TypedVaultLpOracleAmmHandler
import Percolator.Verify.TypedLiveWinnerFlat
import Percolator.Verify.TypedWithdrawOpenMultiLeg
import Percolator.Verify.TypedExactTrace
import LeanSVM.Verify.Hygiene

/-!
Account-key bundle, callee-linked `OracleAmmMatcher` CPI handler, compiled 2-tx and 3-tx trace
predicates (`WinnerFrontedTrace`, `WinnerFrontedMultiLegTrace`, `WinnerFrontedMultiLegDirectTrace`),
and SPL/sibling-leg pre-state obligations (Issues #162 and #168).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerFrontedSetup

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.ChainLiveness
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.AbstractWinnerFrontedOp23Core Percolator.Verify.AbstractWinnerFrontedOp23
open Percolator.Verify.TypedWindDownAndLiveness (op17Metas)
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)
open Percolator.Verify.TypedOutageExit (withdrawMetas withdrawIx)
open Percolator.Verify.TypedWithdrawOpenMultiLeg
open Percolator.Verify.TypedExactTrace

/-- All 13 public keys participating in the fronting-enabled winner payout chains. -/
structure WinnerFrontedKeys where
  pid : Pubkey
  dexKey : Pubkey
  mktKey : Pubkey
  pflWKey : Pubkey
  ownerWKey : Pubkey
  lpPflKey : Pubkey
  matcherProgKey : Pubkey
  matcherCtxKey : Pubkey
  feedKey : Pubkey
  tokWKey : Pubkey
  mintKey : Pubkey
  vaultKey : Pubkey
  tokProgKey : Pubkey

/-- Agave-marshaling callee-linked `VerifyCpiHandler` executing compiled `OracleAmmMatcher.dispatch`
    at `slot` on `marshalCpiCalleeState`, committing only `oracleAmmWriteAllowed` bytes via
    `commitCpiCalleeWritable`, and delegating all non-matcher targets to `defaultCpiHandler`. -/
def oracleAmmCpiHandler (ammProg : Pubkey) (slot : UInt64) : VerifyCpiHandler := fun mem inv =>
  if isProgInvBool ammProg mem inv then
    match marshalCpiCalleeState ammProg mem inv with
    | none => (1, mem)
    | some cs0 =>
      match OracleAmmMatcher.dispatch ACC_MEM_LO { cs0 with slot := slot } with
      | .ok () cs' =>
        let raw := commitCpiCalleeWritable mem inv cs'
        (0, fun x =>
          if TypedVaultLpOracleAmmHandler.oracleAmmWriteAllowed mem inv x then raw x else mem x)
      | .err e _ => (if e == 0 then 1 else e, mem)
  else
    defaultCpiHandler mem inv

/-- Callee-linked Tx 1 step: compiled `Core.dispatch` + `commitTx` executing compiled
    `OracleAmmMatcher.entrypoint` on the exact marshaled CPI callee state from `decodeCpiInvocation`. -/
def Op23CalleeLinkedStep (K : WinnerFrontedKeys) (ix23 : ByteArray) (c0 cClose : Chain) : Prop :=
  let metas23 := op23AmmMetas K.dexKey K.pflWKey K.ownerWKey K.lpPflKey
    K.matcherProgKey K.matcherCtxKey K.mktKey K.feedKey
  let hCpi := oracleAmmCpiHandler K.matcherProgKey c0.slot
  let s0 := serializeTxWithCpi c0 metas23 [K.ownerWKey] ix23 K.pid hCpi
  ∃ f sM sC cs cs' t1,
    matcherFront ACC_MEM_LO s0 = .ok f sM ∧
    let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
      sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
      sM.slot sM.epochStartTimestamp sM.epoch sM.leaderScheduleEpoch
      sM.unixTimestamp sM.rent sM.callerSlotOrigDataLens
    isProgInv K.matcherProgKey sM.mem inv ∧
    marshalCpiCalleeState K.matcherProgKey sM.mem inv = some cs ∧
    OracleAmmMatcher.entrypoint ACC_MEM_LO { cs with slot := c0.slot } = (0, cs') ∧
    sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC ∧
    Core.dispatch ACC_MEM_LO s0 = .ok () t1 ∧
    Core.entrypoint ACC_MEM_LO s0 = (0, t1) ∧
    cClose = commitTx c0 metas23 [K.ownerWKey] t1

/-- Structured 3-transaction compiled trace (Issue #162): callee-linked Op 23 → permissionless
    Op 10 `RefreshLeg` → PDA-signed Op 7 `WithdrawCollateral` (`withdrawMetas`). -/
structure WinnerFrontedTrace
    (K : WinnerFrontedKeys) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop) (ix23 : ByteArray) (payout : UInt64)
    (c0 cClose cRealized cFinal : Chain) : Prop where
  op23CalleeLinked : Op23CalleeLinkedStep K ix23 c0 cClose
  op10Step : CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
    (op17Metas K.dexKey K.mktKey K.pflWKey) [] refreshIx IxOp.refreshLeg cClose cRealized
  op7Step : CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
    (withdrawMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey K.tokProgKey)
    [K.ownerWKey] (withdrawIx payout) IxOp.withdrawCollateral cRealized cFinal

/-- Structured 3-transaction compiled trace for multi-leg partial withdrawal (Issue #168, Long). -/
structure WinnerFrontedMultiLegTrace
    (K : WinnerFrontedKeys) (trailKeys : List Pubkey)
    (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop) (ix23 : ByteArray) (w : UInt64)
    (c0 cClose cRealized cFinal : Chain) : Prop where
  op23CalleeLinked : Op23CalleeLinkedStep K ix23 c0 cClose
  op10Step : CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
    (op17Metas K.dexKey K.mktKey K.pflWKey) [] refreshIx IxOp.refreshLeg cClose cRealized
  op7Step : CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
    (withdrawMultiMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey K.tokProgKey
      trailKeys) [K.ownerWKey] (withdrawIx w) IxOp.withdrawCollateral cRealized cFinal

/-- Structured 2-transaction compiled trace when Op 23 directly realizes via fronting (Issue #168). -/
structure WinnerFrontedMultiLegDirectTrace
    (K : WinnerFrontedKeys) (trailKeys : List Pubkey)
    (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop) (ix23 : ByteArray) (w : UInt64)
    (c0 cClose cFinal : Chain) : Prop where
  op23CalleeLinked : Op23CalleeLinkedStep K ix23 c0 cClose
  op7Step : CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
    (withdrawMultiMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey K.tokProgKey
      trailKeys) [K.ownerWKey] (withdrawIx w) IxOp.withdrawCollateral cClose cFinal

/-- SPL Token & Vault PDA obligations for the Op 7 withdrawal leg, including trader wallet ownership. -/
structure WinnerFrontedSplPre (K : WinnerFrontedKeys) (d0 tokW0 mnt0 vlt0 : ChainAcct) : Prop where
  tokId : K.tokProgKey = splTokenProgId
  splOwn : vlt0.owner = splTokenProgId ∧ mnt0.owner = splTokenProgId ∧ tokW0.owner = splTokenProgId
  splSz : vlt0.data.size = 165 ∧ mnt0.data.size = 82 ∧ tokW0.data.size = 165
  mintInit : byteArrayRead mnt0.data 45 = 1
  mintDec : byteArrayRead mnt0.data 44 = (Dex.readBytes d0.data).decimals
  vaultSt : byteArrayRead vlt0.data 108 = 1
  destSt : byteArrayRead tokW0.data 108 = 1
  vaultMint : byteArrayReadPubkey vlt0.data 0 = K.mintKey
  destMint : byteArrayReadPubkey tokW0.data 0 = K.mintKey
  destOwner : tokW0.splOwner = K.ownerWKey
  vaultNN : byteArrayReadU32 vlt0.data 109 = 0
  destNN : byteArrayReadU32 tokW0.data 109 = 0
  vaultAuth : byteArrayReadPubkey vlt0.data 32 = K.vaultKey
  pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT K.dexKey (Dex.readBytes d0.data).vaultBump)
    (pubkeyToBytes K.pid) = pubkeyToBytes K.vaultKey
  offCurve : ConcreteIsOffCurvePda K.vaultKey
  vaultDelegate : byteArrayReadU32 vlt0.data 72 = 1 → byteArrayReadPubkey vlt0.data 76 ≠ K.vaultKey

/-- Pre-state obligations on the remaining open sibling legs (`j ≠ slotT`) and their trailing
    active, fresh-priced market accounts `trailKeys`. -/
def OpenSiblingLegsPre (c0 : Chain) (K : WinnerFrontedKeys) (fW0 : ChainAcct)
    (slotT : UInt64) (trailKeys : List Pubkey) (mktAcct : Nat → ChainAcct) : Prop :=
  1 ≤ trailKeys.length ∧ trailKeys.length ≤ 8 ∧
  (∀ r (hr : r < trailKeys.length), c0.accts trailKeys[r] = some (mktAcct r)) ∧
  (∀ r, r < trailKeys.length → (mktAcct r).owner = K.pid) ∧
  (∀ r, r < trailKeys.length → (mktAcct r).data.size = Market.size.toNat) ∧
  (∀ r, r < trailKeys.length → (Market.readBytes (mktAcct r).data).magic = MAGIC_MARKET) ∧
  (∀ i : Fin 8, i.val ≠ slotT.toNat →
    let l := portfolioLayout.readSlotBytes fW0.data i.val
    l.active = 0 ∨ l.side = SIDE_FLAT ∨ ∃ r : Fin trailKeys.length,
    let M := Market.readBytes (mktAcct r.val).data
    l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.market = trailKeys[r.val] ∧
    l.lastRefreshSlot = c0.slot ∧ l.bankruptMark = 0 ∧
    l.cachedMm.toNat ≤ l.lockedMm.toNat ∧
    l.cachedMm.toNat = newMarginNat l M M.mmBps ∧
    l.cachedIm.toNat = newMarginNat l M M.imBps ∧
    l.entryK = (if l.side = SIDE_LONG then M.kLong else M.kShort) ∧
    (M.lastOracleSlot ≠ c0.slot ∨ l.postOracle = 1) ∧ 0 < l.rawBasis.toNat ∧
    LiveMarginFits l M ∧
    (if c0.slot ≥ M.lastOracleSlot then c0.slot - M.lastOracleSlot else 0) ≤ M.maxStaleness ∧
    M.status = STATUS_ACTIVE)

/-- Derives the marshaled `OracleAmmMatcher.entrypoint` execution and authorized
    `commitCpiCalleeWritable` writeback directly from the decoded Op 23 CPI invocation. -/
theorem op23_callee_linked_amm_entry
    (K : WinnerFrontedKeys) {c0 : Chain} {ix23 : ByteArray}
    {f : MatcherFront} {sM sC : SvmState}
    (b : TxSlotBundle c0 (op23AmmMetas K.dexKey K.pflWKey K.ownerWKey K.lpPflKey
      K.matcherProgKey K.matcherCtxKey K.mktKey K.feedKey) [K.ownerWKey] ix23 K.pid 8)
    (front : matcherFront ACC_MEM_LO (b.sPreCpi (oracleAmmCpiHandler K.matcherProgKey c0.slot)) = .ok f sM)
    (syscall : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC) :
    let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
      sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
      sM.slot sM.epochStartTimestamp sM.epoch sM.leaderScheduleEpoch
      sM.unixTimestamp sM.rent sM.callerSlotOrigDataLens
    isProgInv K.matcherProgKey sM.mem inv ∧
    ∃ cs cs',
      marshalCpiCalleeState K.matcherProgKey sM.mem inv = some cs ∧
      OracleAmmMatcher.entrypoint ACC_MEM_LO { cs with slot := c0.slot } = (0, cs') ∧
      sM.cpiHandler sM.mem inv = (0, fun x =>
        if TypedVaultLpOracleAmmHandler.oracleAmmWriteAllowed sM.mem inv x then
          commitCpiCalleeWritable sM.mem inv cs' x
        else sM.mem x) := by
  have hW := TypedVaultLpOracleAmmFront.matcherFront_wire b.hB (by simp [op23AmmMetas]) front
  have hCpiEq : sM.cpiHandler = oracleAmmCpiHandler K.matcherProgKey c0.slot := hW.1
  have hProgPtr := hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hProgKey := hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
    sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
    sM.slot sM.epochStartTimestamp sM.epoch sM.leaderScheduleEpoch
    sM.unixTimestamp sM.rent sM.callerSlotOrigDataLens
  have hProg : isProgInv K.matcherProgKey sM.mem inv := by
    have hLen6 : 6 ≤ (op23AmmMetas K.dexKey K.pflWKey K.ownerWKey K.lpPflKey
        K.matcherProgKey K.matcherCtxKey K.mktKey K.feedKey).length := by simp [op23AmmMetas]
    have hK4 : (mkCanonBundle (progId := K.pid) b.hB hLen6).key 4 = K.matcherProgKey := rfl
    have hPtrEq : inv.progKeyPtr =
        AccountView.keyPtr ((mkCanonBundle (progId := K.pid) b.hB hLen6).slotPtr 4) := hProgPtr
    rw [hK4] at hProgKey
    unfold isProgInv
    rw [hPtrEq]
    exact ⟨congrArg Pubkey.w0 hProgKey, congrArg Pubkey.w1 hProgKey,
      congrArg Pubkey.w2 hProgKey, congrArg Pubkey.w3 hProgKey⟩
  obtain ⟨_, _, _, proposal, hCall, _⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ sM sC syscall
  have hCall' : oracleAmmCpiHandler K.matcherProgKey c0.slot sM.mem inv = (0, proposal) :=
    hCpiEq ▸ hCall
  unfold oracleAmmCpiHandler at hCall'
  rw [(isProgInvBool_eq_true_iff K.matcherProgKey sM.mem inv).mpr hProg] at hCall'
  simp only [↓reduceIte] at hCall'
  cases hM : marshalCpiCalleeState K.matcherProgKey sM.mem inv with
  | none =>
    rw [hM] at hCall'
    exact absurd (Prod.mk.inj hCall').1 (by decide)
  | some cs =>
    rw [hM] at hCall'
    dsimp only at hCall'
    cases hD : OracleAmmMatcher.dispatch ACC_MEM_LO { cs with slot := c0.slot } with
    | ok u cs' =>
      cases u
      rw [hD] at hCall'
      have hEntry : OracleAmmMatcher.entrypoint ACC_MEM_LO { cs with slot := c0.slot } = (0, cs') := by
        unfold OracleAmmMatcher.entrypoint SolanaM.runEntry
        rw [hD]
      exact ⟨hProg, cs, cs', hM, hEntry, hCall.trans (congrArg (0, ·) (Prod.mk.inj hCall').2.symm)⟩
    | err e _ =>
      rw [hD] at hCall'
      have hE0 : (if e == 0 then 1 else e) = 0 := (Prod.mk.inj hCall').1
      split at hE0
      · exact absurd hE0 (by decide)
      · exact absurd (beq_iff_eq.mpr hE0) (by assumption)

/-- Arithmetic lemma: fronted slice `fromIns = pp - minU pp M1.realizedPool` is positive and
    `M1.insFronted + fromIns > 0` without `UInt64` wrap. -/
theorem fronted_slice_pos {D1 : Dex} {M1 : Market} {H1 : PortfolioHeader} {pp : UInt64}
    (hLt : M1.realizedPool.toNat < pp.toNat)
    (hCap : M1.totalPosPnl.toNat ≤ M1.realizedPool.toNat + (TypedLiveRefresh.frontAvail M1).toNat)
    (hFits : TypedLiveRefresh.PayoutFits D1 M1 H1 pp) :
    let fromIns := pp - minU pp M1.realizedPool
    0 < fromIns.toNat ∧ 0 < (M1.insFronted + fromIns).toNat := by
  dsimp only
  have hMin : (minU pp M1.realizedPool).toNat = M1.realizedPool.toNat := by
    rw [minU_toNat, Nat.min_eq_right (Nat.le_of_lt hLt)]
  have hSub : (pp - minU pp M1.realizedPool).toNat = pp.toNat - M1.realizedPool.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hMin.symm ▸ Nat.le_of_lt hLt)), hMin]
  have hNoOv : M1.insFronted.toNat + (pp - minU pp M1.realizedPool).toNat < 2 ^ 64 :=
    hFits.fronted (UInt64.le_iff_toNat_le.mpr (by
      rw [u64_add_toNat_noWrap hFits.available]
      exact hCap))
  refine ⟨by omega, ?_⟩
  rw [u64_add_toNat_noWrap hNoOv]
  omega

/-- Preserves `ChainDataBounded` across a 3-account update keeping data sizes fixed. -/
theorem cdb_update3_local {c c' : Chain} {k0 k1 k2 : Pubkey} {a0 a1 a2 a0' a1' a2' : ChainAcct}
    (hc : ChainDataBounded c)
    (h0 : c.accts k0 = some a0) (h1 : c.accts k1 = some a1) (h2 : c.accts k2 = some a2)
    (h0' : c'.accts k0 = some a0') (h1' : c'.accts k1 = some a1') (h2' : c'.accts k2 = some a2')
    (s0 : a0'.data.size = a0.data.size) (s1 : a1'.data.size = a1.data.size)
    (s2 : a2'.data.size = a2.data.size)
    (hFr : ∀ k, k ≠ k0 → k ≠ k1 → k ≠ k2 → c'.accts k = c.accts k) :
    ChainDataBounded c' := by
  intro k a ha
  by_cases e0 : k = k0
  · subst e0
    cases h0'.symm.trans ha
    exact s0.symm ▸ hc k a0 h0
  · by_cases e1 : k = k1
    · subst e1
      cases h1'.symm.trans ha
      exact s1.symm ▸ hc k a1 h1
    · by_cases e2 : k = k2
      · subst e2
        cases h2'.symm.trans ha
        exact s2.symm ▸ hc k a2 h2
      · exact hc k a ((hFr k e0 e1 e2).symm.trans ha)

#print axioms op23_callee_linked_amm_entry
#print axioms fronted_slice_pos
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerFrontedSetup."

end Percolator.Verify.AbstractWinnerFrontedSetup
