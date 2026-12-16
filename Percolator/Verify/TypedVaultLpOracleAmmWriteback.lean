import Percolator.Verify.TypedVaultLpOracleAmmMarshal

/-!
End-to-end compiled `OracleAmmMatcher.handleOracleAmmQuote` CPI writeback into
`Core.handleTradeWithMatcher`'s `settlePre` state (Issues #131, #150, Astra 6.3 P0 fix).

Uses Agave-marshaling `oracleAmmCpiHandler` (`marshalCpiCalleeState` + `handleOracleAmmQuote` +
`commitCpiCalleeWritable`), `handleTradeWithMatcher_factor`, `matcherFront_wire`,
`sysInvokeSignedC_ok0_elim`, `oracleAmm_ctxBind`, and `oracleAmm_writeback_byte` to **derive**
`cs0`, `tQuote`, exact 32-byte writeback into `settlePre`, AND exact `ctxAcc`/`lpPfl` key & span
binding — ZERO assumed `hAgree`, `hAmmCtx`, or `CpiPolicyAgave` hypotheses!
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpOracleAmmWriteback

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.TradeAndLiqOps Percolator.OracleAmmMatcher
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedVaultLpOracleAmmWire Percolator.Verify.TypedVaultLpOracleAmmFront
open Percolator.Verify.TypedVaultLpOracleAmmHandler Percolator.Verify.TypedVaultLpOracleAmmMarshal

/-- Real Agave-marshaling CPI writeback theorem for Core Op 23 + compiled `handleOracleAmmQuote`:
derives `cs0`, `tQuote`, exact 32-byte writeback into `settlePre`, and exact `ctxAcc`/`lpPfl` key
and span binding directly from `sysInvokeSignedC` — ZERO assumed `hAgree` or `hAmmCtx`! -/
theorem oracleMatcherCpi_writeback32 {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {slot ts : UInt64} {post : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hLen : 6 ≤ metas.length)
    (hLen5Max : ((mkCanonBundle (progId := pid) hB hLen).acct 5).data.size ≤
      MAX_ACCOUNT_DATA_LEN.toNat)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix pid
        (oracleAmmCpiHandler ((mkCanonBundle (progId := pid) hB hLen).key 4) slot ts)) =
      .ok () post) :
    let bC := mkCanonBundle (progId := pid) hB hLen
    ∃ (f : MatcherFront) (sM sC settlePre cs0 tQuote : SvmState),
      let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
        sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
        sM.slot sM.epochStartTimestamp sM.epoch sM.leaderScheduleEpoch
        sM.unixTimestamp sM.rent sM.callerSlotOrigDataLens
      let cs := { cs0 with slot := slot, unixTimestamp := ts }
      matcherFront ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix pid
          (oracleAmmCpiHandler (bC.key 4) slot ts)) = .ok f sM ∧
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC ∧
      marshalCpiCalleeState (bC.key 4) sM.mem inv = some cs0 ∧
      handleOracleAmmQuote ACC_MEM_LO cs = .ok () tQuote ∧
      matcherBackSetup f sC = .ok () settlePre ∧
      settleMatcherOffersLoop (bC.dataPtr 0) (bC.dataPtr 1) (bC.dataPtr 3) f.ctxBuf 0 settlePre =
        .ok () post ∧
      f.k = (TxBuilderAuto.byteArrayReadU8 ix 1).toUInt64 ∧
      1 ≤ f.k.toNat ∧ f.k.toNat ≤ 8 ∧
      settlePre.readU64 (f.ctxBuf + 16) = bC.dataPtr 5 ∧
      settlePre.readU64 (f.ctxBuf + 24) = f.k ∧
      (∀ (ctxAcc feedAcc lpPfl : AccountView) (ix' : LeanSVM.ByteSlice) (progId : Ptr),
        Input.parseStrict3 ACC_MEM_LO PErr.aliasedAccounts cs =
          .ok (ctxAcc, feedAcc, lpPfl, ix', progId) cs →
        ctxAcc.dataPtr = AccountView.dataPtr (ACC_MEM_LO + 8) ∧
        SpanValid ctxAcc.dataPtr AmmOff.size ∧
        readPubkey cs (AccountView.keyPtr ctxAcc) = bC.key 5 ∧
        readPubkey cs (AccountView.keyPtr lpPfl) = bC.key 3) ∧
      ∀ off : UInt64, off.toNat < 32 →
        settlePre.readU8 (bC.dataPtr 5 + off) =
          tQuote.readU8 (AccountView.dataPtr (ACC_MEM_LO + 8) + off) := by
  rw [handleTradeWithMatcher_factor] at hRun
  obtain ⟨f, sM, hFront, hRun1⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rc, sC, hSys, hRun2⟩ := (bind_ok_iff ..).mp hRun1
  obtain ⟨_, sReq, hReq, hRun3⟩ := (bind_ok_iff ..).mp hRun2
  obtain ⟨hRc0, hEqReq⟩ := (require_ok_iff ..).mp hReq
  have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
  subst hRcEq
  rw [hEqReq] at hRun3
  obtain ⟨_, sV, hVal, hRun4⟩ := (bind_ok_iff ..).mp hRun3
  have hVEq := validateMatcherHeader_pure hVal
  rw [hVEq] at hRun4
  obtain ⟨_, settlePre, hBack, hLoop⟩ := (bind_ok_iff ..).mp hRun4
  obtain ⟨hCpiM, hSp80, hSpHi, hCtxHi, hFd, hFt, hFlp, hFmc, hFk, hKLo, hKHi, _,
    hW1, hW21, hWTag, hProg, hMptr, hMlen, hM0Key, hM0W, hI0Key, hI0Lam, hI0Len, hI0Data, hI0Own,
    hM12RO, hSz32, hOwn32, h5NW, h5Abv, hK4Eq, hK5Eq, hK3Eq⟩ := matcherFront_wire hB hLen hFront
  obtain ⟨_, _, hPriv, proposedMem, hHandler, hSpC, _, _, _, hMemC, _, _⟩ :=
    sysInvokeSignedC_ok0_elim f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM sC hSys
  rw [hCpiM] at hHandler
  let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
    sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
    sM.slot sM.epochStartTimestamp sM.epoch sM.leaderScheduleEpoch
    sM.unixTimestamp sM.rent sM.callerSlotOrigDataLens
  have hPK : inv.progKeyPtr = AccountView.keyPtr ((mkCanonBundle (progId := pid) hB hLen).slotPtr 4) := by
    simp only [inv, decodeCpiInvocation, memReadU64_eq_readU64, hProg]
  have hIsProg : isProgInvBool ((mkCanonBundle (progId := pid) hB hLen).key 4) sM.mem inv = true := by
    rw [isProgInvBool_eq_true_iff]
    unfold isProgInv
    rw [hPK, memReadU64_eq_readU64, memReadU64_eq_readU64, memReadU64_eq_readU64, memReadU64_eq_readU64]
    exact ⟨congrArg Pubkey.w0 hK4Eq, congrArg Pubkey.w1 hK4Eq,
      congrArg Pubkey.w2 hK4Eq, congrArg Pubkey.w3 hK4Eq⟩
  have hQuote : ∃ cs0 tQuote,
      marshalCpiCalleeState ((mkCanonBundle (progId := pid) hB hLen).key 4) sM.mem inv = some cs0 ∧
      handleOracleAmmQuote ACC_MEM_LO { cs0 with slot := slot, unixTimestamp := ts } = .ok () tQuote ∧
      proposedMem = fun x =>
        if oracleAmmWriteAllowed sM.mem inv x then commitCpiCalleeWritable sM.mem inv tQuote x
        else sM.mem x := by
    change oracleAmmCpiHandler ((mkCanonBundle (progId := pid) hB hLen).key 4) slot ts sM.mem inv =
      (0, proposedMem) at hHandler
    unfold oracleAmmCpiHandler at hHandler
    simp only [hIsProg, ↓reduceIte] at hHandler
    cases hM : marshalCpiCalleeState ((mkCanonBundle (progId := pid) hB hLen).key 4) sM.mem inv with
    | none =>
      rw [hM] at hHandler
      exact absurd (Prod.mk.inj hHandler).1 (by decide)
    | some cs0 =>
      rw [hM] at hHandler
      dsimp only at hHandler
      cases hQ : handleOracleAmmQuote ACC_MEM_LO { cs0 with slot := slot, unixTimestamp := ts } with
      | ok u tQuote =>
        cases u
        rw [hQ] at hHandler
        exact ⟨cs0, tQuote, rfl, hQ, (Prod.mk.inj hHandler).2.symm⟩
      | err e _ =>
        rw [hQ] at hHandler
        have hE0 : (if e == 0 then 1 else e) = 0 := (Prod.mk.inj hHandler).1
        split at hE0
        · exact absurd hE0 (by decide)
        · rename_i hNe
          exact absurd (beq_iff_eq.mpr hE0) hNe
  obtain ⟨cs0, tQuote, hMarshal, hAmmRun, hPropEq⟩ := hQuote
  let cs : SvmState := { cs0 with slot := slot, unixTimestamp := ts }
  have hvCs : ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs sM.mem inv) inv.dataLen :=
    { marshalCpiCalleeState_valid_input hMarshal with }
  obtain ⟨hMarBnd, _, _, _, _, _⟩ := marshalCpiCalleeState_fields hMarshal
  cases hRes : resolveCpiInfos sM.mem inv with
  | none =>
    simp only [CpiCalleeMarshalBounds, hRes] at hMarBnd
  | some resolved =>
    have hResLen : resolved.length = inv.metasLen.toNat := resolveCpiInfos_length hRes
    have hSpLen : (cpiCalleeAccSpecs sM.mem inv).length = resolved.length := cpiCalleeAccSpecs_length hRes
    have hParseEx : ∃ a0 a1 a2 ix' pid',
        Input.parseStrict3 ACC_MEM_LO PErr.aliasedAccounts cs = .ok (a0, a1, a2, ix', pid') cs := by
      unfold handleOracleAmmQuote at hAmmRun
      obtain ⟨⟨a0, a1, a2, ix', pid'⟩, s1, hP, _⟩ := (bind_ok_iff ..).mp hAmmRun
      have hS1 := (hvCs.parseStrict3_ok hP).1
      subst hS1
      exact ⟨a0, a1, a2, ix', pid', hP⟩
    obtain ⟨_, _, _, _, _, hP0⟩ := hParseEx
    obtain ⟨_, hGe3, _, _, _, _, _, hNd0, _, _⟩ := hvCs.parseStrict3_ok hP0
    have hMP : inv.metasPtr = f.wire.1 + 40 := by
      simp only [inv, decodeCpiInvocation, memReadU64_eq_readU64, hMptr]
    have hML : inv.metasLen = f.wire.2.2 := by
      simp only [inv, decodeCpiInvocation, memReadU64_eq_readU64, hMlen]
    have hW3 : f.wire.2.2 = 3 := by
      rcases hWTag with h1 | h3
      · exfalso
        have : inv.metasLen.toNat = 1 := by
          rw [hML, h1]
          rfl
        omega
      · exact h3
    obtain ⟨hM1W, hM2W, hM2K⟩ := hM12RO hW3
    let info0 : CpiAccountInfo :=
      { infoPtr := f.wire.2.1,
        keyPtr := AccountView.keyPtr ((mkCanonBundle (progId := pid) hB hLen).slotPtr 5),
        lamportsPtr := (mkCanonBundle (progId := pid) hB hLen).slotPtr 5 + ABI.accLamportsOffset,
        dataLen := UInt64.ofNat ((mkCanonBundle (progId := pid) hB hLen).acct 5).data.size,
        dataPtr := (mkCanonBundle (progId := pid) hB hLen).dataPtr 5,
        ownerPtr := AccountView.ownerPtr ((mkCanonBundle (progId := pid) hB hLen).slotPtr 5),
        isSigner := sM.mem (f.wire.2.1 + 48) != 0, isWritable := sM.mem (f.wire.2.1 + 49) != 0 }
    have hInfosEq : ∃ restI, inv.infos = info0 :: restI :=
      ⟨decodeCpiInfos sM.mem (f.wire.2.1 + 56) 2, by
        simp only [inv, decodeCpiInvocation, hW3, UInt64.reduceToNat, decodeCpiInfos,
          memReadU64_eq_readU64, hI0Key, hI0Lam, hI0Len, hI0Data, hI0Own, info0]⟩
    obtain ⟨restI, hInfosEq⟩ := hInfosEq
    have hMetas3 : decodeCpiMetas sM.mem inv.metasPtr inv.metasLen.toNat =
        [{ pubkeyPtr := info0.keyPtr, isWritable := true, isSigner := sM.mem (f.wire.1 + 40 + 9) != 0 },
         { pubkeyPtr := memReadU64 sM.mem (f.wire.1 + 56), isWritable := false,
           isSigner := sM.mem (f.wire.1 + 56 + 9) != 0 },
         { pubkeyPtr := AccountView.keyPtr ((mkCanonBundle (progId := pid) hB hLen).slotPtr 3),
           isWritable := false, isSigner := sM.mem (f.wire.1 + 72 + 9) != 0 }] := by
      rw [hMP, hML, hW3]
      change ([{ pubkeyPtr := memReadU64 sM.mem (f.wire.1 + 40),
                 isWritable := sM.mem (f.wire.1 + 40 + 8) != 0,
                 isSigner := sM.mem (f.wire.1 + 40 + 9) != 0 },
               { pubkeyPtr := memReadU64 sM.mem (f.wire.1 + 40 + 16),
                 isWritable := sM.mem (f.wire.1 + 40 + 16 + 8) != 0,
                 isSigner := sM.mem (f.wire.1 + 40 + 16 + 9) != 0 },
               { pubkeyPtr := memReadU64 sM.mem (f.wire.1 + 40 + 16 + 16),
                 isWritable := sM.mem (f.wire.1 + 40 + 16 + 16 + 8) != 0,
                 isSigner := sM.mem (f.wire.1 + 40 + 16 + 16 + 9) != 0 }] : List CpiAccountMeta) = _
      have h56 : f.wire.1 + 40 + 16 = f.wire.1 + 56 := by
        rw [u64_add_assoc]
        rfl
      have h72 : f.wire.1 + 56 + 16 = f.wire.1 + 72 := by
        rw [u64_add_assoc]
        rfl
      rw [h56, h72, memReadU64_eq_readU64, hM0Key, hM0W, hM1W, hM2W]
      rw [show memReadU64 sM.mem (f.wire.1 + 72) =
          AccountView.keyPtr ((mkCanonBundle (progId := pid) hB hLen).slotPtr 3) from
        (memReadU64_eq_readU64 ..).trans hM2K]
      rfl
    have hMPNe0 : inv.metasPtr ≠ 0 := by
      rw [hMP, hW1]
      intro hZ
      have h1 := congrArg UInt64.toNat hZ
      have hHiCap : STACK_MEM_HI.toNat + 40 < 2 ^ 64 := by decide
      have hAdd : (sM.stackSp + 40).toNat = sM.stackSp.toNat + 40 := by
        rw [u64_add_toNat_noWrap (by simp only [UInt64.reduceToNat]
                                     omega)]
        rfl
      rw [hAdd] at h1
      simp only [UInt64.reduceToNat] at h1
      omega
    have hAllows : cpiMetaAllowsWrite sM.mem inv info0 = true :=
      cpiMeta0_allowsWrite hPriv rfl (hML.trans hW3) hMPNe0 hInfosEq hMetas3
    have hRL3 : resolved.length = 3 := by
      rw [hResLen, hML, hW3]
      rfl
    have hRes0 : resolved[0]'(by omega) = info0 := by
      have h1 := resolveCpiInfos_getElem hRes (i := 0) (by rw [decodeCpiMetas_length, hML, hW3]
                                                           decide) (by omega)
      have hM0 : ((decodeCpiMetas sM.mem inv.metasPtr inv.metasLen.toNat)[0]'(by
          rw [decodeCpiMetas_length, hML, hW3]
          decide)).pubkeyPtr = info0.keyPtr := by
        simp only [hMetas3, List.getElem_cons_zero]
      rw [resolveCpiInfo_eq_find?, hM0, hInfosEq] at h1
      simp only [List.find?, memEq32_refl_local, Option.some.injEq] at h1
      exact h1.symm
    have hBackW := matcherBackSetup_above_stack_mem (hSpC ▸ hSp80) (hSpC ▸ hSpHi) hCtxHi hBack
    have hOwnInfo : memEq32 sM.mem info0.ownerPtr inv.progKeyPtr = true := by
      rw [hPK]
      exact hOwn32
    have hWrite32 : ∀ off : UInt64, off.toNat < 32 →
        settlePre.readU8 ((mkCanonBundle (progId := pid) hB hLen).dataPtr 5 + off) =
          tQuote.readU8 (AccountView.dataPtr (ACC_MEM_LO + 8) + off) := fun off hOff =>
      oracleAmm_writeback_byte hBackW.1 hMemC hPropEq
        (by rw [hInfosEq]
            exact List.Mem.head _) rfl rfl rfl hAllows hOwnInfo
        hRes hRL3 hRes0 hNd0 hMetas3 rfl rfl hSz32 hLen5Max h5NW h5Abv hOff
    exact ⟨f, sM, sC, settlePre, cs0, tQuote, hFront, hSys, hMarshal, hAmmRun, hBack,
      hFd ▸ hFt ▸ hFlp ▸ hLoop, hFk, hKLo, hKHi, hBackW.2.1.trans hFmc, hBackW.2.2,
      fun _ _ _ _ _ hP => oracleAmm_ctxBind hvCs hRes hMetas3 hK5Eq hK3Eq hP, hWrite32⟩

#print axioms oracleMatcherCpi_writeback32

end Percolator.Verify.TypedVaultLpOracleAmmWriteback

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpOracleAmmWriteback."
