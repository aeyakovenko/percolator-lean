import Percolator.Core.Proofs.DepositMoney

/-! Core Ops 6, 8 and 24: a deposit that is ready succeeds, and one example of each kind. -/
namespace Percolator.Core.Proofs.Deposit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.CpiReadback
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Deposit
open Percolator.Core.VaultOps Percolator.Core.Impl Percolator.Core.Proofs Percolator.Core.Proofs.CashFrame
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractToken2022VaultCpi
open Percolator.Verify.TypedChainComposition LeanSVM.Verify.Token2022Transfer

/-! ### A deposit that is ready succeeds -/

theorem forward {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {g : Goal}
    (S : LocalTxSetup c ms sg ix pid) (hLen : 7 ≤ ms.length)
    {r : DepositRead} {res : UInt64 × UInt64 × UInt64} {fs₁ fs₂ : Contract.Words}
    (hEv : (handler g).eval (Query.inputs c ms sg ix pid (vaultIndex hLen)) 0 = .ok (r, res, fs₁, fs₂))
    (w3 : metaIsWritable ms (S.slots.key (vaultIndex hLen .tok)) = true)
    (w5 : metaIsWritable ms (S.slots.key (vaultIndex hLen .vault)) = true)
    (facts : SplTransferFacts (S.slots.acct (vaultIndex hLen .tok)) (S.slots.acct (vaultIndex hLen .mint))
      (S.slots.acct (vaultIndex hLen .vault)) (S.slots.key (vaultIndex hLen .mint))
      (S.slots.key (vaultIndex hLen .auth)) r.amount r.decimals)
    (tok : S.slots.key (vaultIndex hLen .tokProg) = splTokenProgId)
    (signed : S.slots.key (vaultIndex hLen .auth) ∈ sg) :
    ∃ t, runVault7 (handler g) ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t := by
  let idx : VaultSlot → Fin ms.length := vaultIndex hLen
  let x := Query.inputs c ms sg ix pid idx
  let cur : Query.Cursor VaultSlot := Query.slotCursor S.slots idx
  have ft := fit g
  have hIxFit : ix.size < 2 ^ 64 := by
    have := S.bounds.2.2
    omega
  have hPacket : cur.ix.len.toNat = x.ix.size := by
    change (UInt64.ofNat ix.size).toNat = ix.size
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxFit]
  have hReads : 9 ≤ x.ix.size → Query.Decodes 9 x cur S.slots.sPre := fun h9 =>
    Query.decodeSlots S.slots idx (fun i => S.nonDup (idx i)) (fun _ _ => rfl) h9
  have hPerf := (handler g).performs
    (depositHandler_bounded (size g) (magic g) (linkOff g) (heldOff g) (totalOff g) (isMarket g)
      ft.1 ft.2.1 ft.2.2.1 ft.2.2.2.1 ft.2.2.2.2)
    hPacket hReads (rfl : (pure (0 : UInt64) : SolanaM UInt64) S.slots.sPre = .ok 0 S.slots.sPre)
  dsimp only [x, idx] at hPerf
  rw [hEv] at hPerf
  obtain ⟨-, -, -, -, -, -, zD, -, -, zG, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hFs1, hFs2⟩ :=
    (depositHandler_eval_ok_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hEv
  have sz (i : Fin ms.length) {u : UInt64} (h : UInt64.ofNat (S.slots.acct i).data.size = u) :
      u.toNat ≤ (S.slots.acct i).data.size := by
    rw [← h, UInt64.toNat_ofNat']
    exact Nat.mod_le _ _
  obtain ⟨s1, hs1⟩ : ∃ t, t = S.slots.sPre.writeU64 (S.slots.dataPtr 1 + heldOff g) res.1 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ t, t = s1.writeU64 (S.slots.dataPtr 0 + totalOff g) res.2.1 := ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ : ∃ t, t = s2.writeU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) res.2.2 := ⟨_, rfl⟩
  have hp1 : s1 = { S.slots.sPre with mem := s1.mem, stackSp := S.slots.sPre.stackSp } := writeU64_plain hs1
  have hp2 : s2 = { S.slots.sPre with mem := s2.mem, stackSp := S.slots.sPre.stackSp } := by
    rw [writeU64_plain hs2, hp1]
  have hp3 : s3 = { S.slots.sPre with mem := s3.mem, stackSp := S.slots.sPre.stackSp } := by
    rw [writeU64_plain hs3, hp2]
  have hf1 : MemStackOr S.slots.sPre s1 (TxCommitFrame.dirtyData S.slots [idx .state]) :=
    hs1 ▸ writeU64_dirty_step S (k := idx .state) (sz (idx .state) zG) ft.2.2.1
  have hf2 : MemStackOr s1 s2 (TxCommitFrame.dirtyData S.slots [idx .dex]) :=
    hs2 ▸ writeU64_dirty_step S (k := idx .dex) (sz (idx .dex) zD) ft.2.2.2.1
  have hf3 : MemStackOr s2 s3 (TxCommitFrame.dirtyData S.slots [idx .dex]) :=
    hs3 ▸ writeU64_dirty_step S (k := idx .dex) (sz (idx .dex) zD) (by decide)
  have fw : MemStackOr S.slots.sPre s3 (TxCommitFrame.dirtyData S.slots [idx .state, idx .dex]) := by
    have h := SlotFrameAuto.writes_join hf1 (hf2.trans_same hf3)
    exact h
  have before := S.transferInputsOf (tok := idx .tokProg) (src := idx .tok) (mint := idx .mint) (dst := idx .vault)
    (auth := idx .auth) (fun h => absurd (congrArg Fin.val h) (show ¬ (3 : Nat) = 5 by decide)) w3 w5 facts tok
  have ready := transferInputs_canonical_after S before facts.srcNonExec facts.dstNonExec hp3 fw (by
    intro i hi hMem
    simp only [idx, vaultIndex, vaultSlotFin, Fin.ext_iff, List.mem_cons, List.not_mem_nil, or_false] at hi hMem
    rcases hi with h | h | h | h | h
    all_goals rcases hMem with hm | hm
    all_goals exact absurd (h.symm.trans hm) (by decide))
  have sig : SplTokenSpecs.accCallerSigner s3 (S.slots.slotPtr 2) = true := by
    have priv : s3.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges := by rw [hp3]
    have flag : s3.mem (S.slots.slotPtr 2 + ABI.accIsSignerOffset) =
        S.slots.sPre.mem (S.slots.slotPtr 2 + ABI.accIsSignerOffset) :=
      ((S.slots.hdr_unchanged_of_inDirtyDataSlots fw (S.nonDup (idx .auth))) (S.slots.slotPtr 2 + ABI.accIsSignerOffset)
        (by
          have hSpan : (S.slots.slotPtr 2).toNat + 88 < 2 ^ 64 := ready.authoritySpan.2
          have h1 : ABI.accIsSignerOffset.toNat = 1 := rfl
          have h88 : (88 : UInt64).toNat = 88 := rfl
          have hAdd : (S.slots.slotPtr 2 + ABI.accIsSignerOffset).toNat = (S.slots.slotPtr 2).toNat + 1 :=
            u64_add_toNat_noWrap (by omega)
          change (S.slots.slotPtr 2).toNat ≤ (S.slots.slotPtr 2 + ABI.accIsSignerOffset).toNat ∧
            (S.slots.slotPtr 2 + ABI.accIsSignerOffset).toNat < (S.slots.slotPtr 2).toNat + 88
          omega)).symm
    unfold SplTokenSpecs.accCallerSigner
    rw [priv, flag]
    exact S.accCallerSigner (i := idx .auth) signed
  have room : MathSpecs.StackRoom s3 377 := by
    have hR : MathSpecs.StackRoom S.slots.sPre 377 := S.room (by decide)
    unfold MathSpecs.StackRoom at hR ⊢
    rw [hp3]
    exact hR
  obtain ⟨⟨⟩, t, eXfer, _, _⟩ := tokenTransferChecked_succeeds ready room sig
  refine ⟨t, ?_⟩
  unfold runVault7
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind]
  refine (bind_ok (fwd_parseStrict7 S.slots PErr.aliasedAccounts hLen fun j _ => S.nonDup j).run).trans ?_
  dsimp only
  have same : (handler g).run (pure 0)
        { slot := fun i : VaultSlot => match i with
            | .dex => S.slots.slotPtr 0 | .state => S.slots.slotPtr 1
            | .auth => S.slots.slotPtr 2 | .tok => S.slots.slotPtr 3
            | .mint => S.slots.slotPtr 4 | .vault => S.slots.slotPtr 5
            | .tokProg => S.slots.slotPtr 6
          ix := TxBuilderAuto.ixSlice S.slots, pid := S.slots.progIdPtr } S.slots.sPre =
      (handler g).run (pure 0) cur S.slots.sPre := by
    congr 2
    dsimp only [cur, Query.slotCursor, idx, vaultIndex, vaultSlotFin]
    congr 1
    funext i
    cases i
    all_goals rfl
  refine same.trans ?_
  dsimp only [Query.CpiUpdate2.Performs] at hPerf
  rw [hPerf, hFs1, hFs2]
  dsimp only [handler, depositHandler, splAfter, SplTransferCall.after, depositSplCall,
    cur, Query.slotCursor, idx, vaultIndex, vaultSlotFin]
  rw [wordStores_cons, wordStores_nil]
  have hD1 : AccountView.dataPtr (S.slots.slotPtr ↑(1 : Fin 7)) = S.slots.dataPtr 1 := rfl
  have hD0 : AccountView.dataPtr (S.slots.slotPtr ↑(0 : Fin 7)) = S.slots.dataPtr 0 := rfl
  rw [hD1, ← hs1, wordStores_cons, hD0, ← hs2, wordStores_cons, wordStores_nil, ← hs3]
  refine Eq.trans (SplTransferCall.run_token _ ?_) ?_
  · exact ready.tokenKey
  dsimp only [SplTransferCall.send]
  exact eXfer.run

theorem depositWorks : DepositWorks := by
  intro d r
  have hLen : 7 ≤ d.metas.length := by simp [Call.metas]
  let S := r.usual
  let x := Query.inputs d.c d.metas d.sg d.ix d.pid (vaultIndex hLen)
  have f := r.transfer
  have w0 := r.writable d.dex.key (by simp)
  have w1 := r.writable d.goal.key (by simp)
  have w3 := r.writable d.from_.key (by simp)
  have w5 := r.writable d.vault.key (by simp)
  have sizeOf {n : Nat} {u : UInt64} (h : n = u.toNat) : UInt64.ofNat n = u := by
    rw [h, UInt64.ofNat_toNat]
  have ne {i j : Fin d.metas.length} (h : i.val ≠ j.val) : S.slots.key i ≠ S.slots.key j :=
    S.key_ne fun e => h (congrArg Fin.val e)
  have goal : (d.c.acctOrEmpty d.goal.key).owner = d.pid ∧
      (d.c.acctOrEmpty d.goal.key).data.size = (size d.kind).toNat ∧
      byteArrayReadU32 (d.c.acctOrEmpty d.goal.key).data 0 = magic d.kind ∧
      byteArrayReadPubkey (d.c.acctOrEmpty d.goal.key).data (linkOff d.kind).toNat = d.dex.key ∧
      (isMarket d.kind = true →
        byteArrayRead (d.c.acctOrEmpty d.goal.key).data Market.statusOff.toNat = STATUS_ACTIVE ∨
        byteArrayRead (d.c.acctOrEmpty d.goal.key).data Market.statusOff.toNat = STATUS_WINDDOWN) := by
    have g := r.genuine.2
    revert g
    cases d.kind with
    | portfolio => exact fun g => ⟨g.1, g.2.1, g.2.2.1, g.2.2.2, fun h => absurd h (by decide)⟩
    | insurance => exact fun g => ⟨g.1.1, g.1.2.1, g.1.2.2.1, g.1.2.2.2, fun _ => g.2⟩
    | buffer => exact fun g => ⟨g.1.1, g.1.2.1, g.1.2.2.1, g.1.2.2.2, fun _ => g.2⟩
  have room : (byteArrayReadU64 (d.c.acctOrEmpty d.goal.key).data (heldOff d.kind).toNat).toNat + d.amount.toNat <
        2 ^ 64 ∧
      (byteArrayReadU64 (d.c.acctOrEmpty d.dex.key).data (totalOff d.kind).toNat).toNat + d.amount.toNat < 2 ^ 64 := by
    have g := r.room
    revert g
    cases d.kind
    all_goals exact fun g => ⟨g.1, g.2.1⟩
  have hEv := (depositHandler_eval_ok_iff (size d.kind) (magic d.kind) (linkOff d.kind) (heldOff d.kind)
      (totalOff d.kind) (isMarket d.kind) x 0 _ _ _ _).mpr
    ⟨r.data.1, decide_eq_true r.signed, w0, w1, fun _ => ⟨w3, w5⟩,
      r.genuine.1.1, sizeOf r.genuine.1.2.1, r.genuine.1.2.2, goal.1, sizeOf goal.2.1, goal.2.2.1,
      ne (i := vaultIndex hLen .dex) (j := vaultIndex hLen .state) (show (0 : Nat) ≠ 1 by decide), goal.2.2.2.1,
      .inl r.dexTokens.2.2,
      r.dexTokens.2.1.symm, r.dexTokens.1.symm, f.mintOwner.trans r.dexTokens.2.2.symm,
      f.dstOwner.trans r.dexTokens.2.2.symm,
      ne (i := vaultIndex hLen .tok) (j := vaultIndex hLen .vault) (show (3 : Nat) ≠ 5 by decide), goal.2.2.2.2,
      rfl, r.data.2,
      room.1, room.2, r.room.2.2, rfl, rfl, rfl⟩
  obtain ⟨t, run⟩ := forward (g := d.kind) S hLen hEv w3 w5 f r.dexTokens.2.2 r.signed
  have route : Percolator.Core.dispatch ACC_MEM_LO (serializeTx d.c d.metas d.sg d.ix d.pid) = .ok () t := by
    have h := Percolator.Verify.PromiseCoreWindDownCranksFwd.dispatch_route S d.isDeposit.1
    rw [d.isDeposit.2, route_eq] at h
    exact h.trans run
  change coreOk d.c d.pid d.metas d.sg d.ix = true
  unfold coreOk
  rw [route]
  rfl

/-! ### The example -/

open Percolator.Core.Abi

/-- The accounts of the examples in `Pots.lean`, and a portfolio with 300,000 of free money. -/
def exampleChain : Chain := WitnessAuto.mkChain 1 (bufInsAccts ++ [mkFlatPflAcct 300_000 0 0])

/-- One payment of 40,000 by somebody who holds 200,000. -/
def example_ (kind : Goal) (signed : Bool) : Call where
  kind := kind
  c := exampleChain
  pid := abiVaultPid
  sg := if signed then [abiWOwnerKey] else []
  ix := amountIx kind.op 40_000
  dex := ⟨abiDexKey, true⟩
  goal := ⟨match kind with | .portfolio => abiWPflKey | _ => abiWMktKey, true⟩
  payer := ⟨abiWOwnerKey, false⟩
  from_ := ⟨abiWDestKey, true⟩
  mint := ⟨abiWMintKey, false⟩
  vault := ⟨abiVaultKey, true⟩
  tokProg := ⟨splTokenProgId, false⟩
  rest := []
  fits := by
    cases kind
    all_goals
      cases signed
      all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  isDeposit := by
    cases kind
    all_goals decide

theorem example_ready (kind : Goal) : Ready (example_ kind true) := by
  constructor
  case transfer =>
    cases kind
    all_goals
      constructor
      all_goals decide +kernel
  case usual =>
    cases kind
    all_goals exact ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  case genuine =>
    cases kind with
    | portfolio =>
      exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
        by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    | insurance =>
      exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
        ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, .inl (by decide +kernel)⟩
    | buffer =>
      exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
        ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, .inl (by decide +kernel)⟩
  all_goals
    cases kind
    all_goals decide +kernel

theorem example_funded (kind : Goal) : (example_ kind true).funded := by
  refine ⟨?_, fun native => absurd (by decide +kernel : openUserTokAcct.splIsNative = 0) native⟩
  cases kind
  all_goals decide +kernel

theorem shown (kind : Goal) : Shown kind (example_ kind true) (example_ kind false) :=
  ⟨rfl, example_ready kind, example_funded kind, rfl, depositWorks _ (example_ready kind), rfl, rfl, rfl, rfl, rfl, rfl,
    fun h => absurd (onlyWithPermission _ h).1 List.not_mem_nil⟩

end Percolator.Core.Proofs.Deposit

namespace Percolator.Core.Proofs
open Percolator.Core.Audit

theorem depositPromises_proved : DepositPromises :=
  ⟨Deposit.tokensArrive, Deposit.goalGetsIt, Deposit.theDexCounts, Deposit.onlyWithPermission,
    Deposit.nothingElseChanges, Deposit.refusalChangesNothing, Deposit.depositWorks,
    Deposit.theMoneyIsThere⟩

theorem depositPromisesNV_proved : DepositPromisesNV :=
  ⟨_, _, _, _, _, _, Deposit.shown .portfolio, Deposit.shown .insurance, Deposit.shown .buffer⟩

end Percolator.Core.Proofs
