import LeanSVM.Verify.ExitViewAuto
/-
  Percolator.Verify.PromiseCoreWindDownFwd
  Forward existence (G3) of compiled Core cranks, over ANY chain and `LocalTxSetup`. Every premise is a
  fact about the account database, the instruction bytes, the meta list or the signer list.
  * `op14_startWindDown_constructive` in `RefineWindDown` covers a stale active market (`lastOracleSlot + maxStaleness <
    slot`) accepts `StartWindDown` with an EMPTY signer list. Compiled `Core.dispatch` returns `.ok`, the
    transaction is a `ProgramAgaveStep`, and the committed market differs only in `status = STATUS_WINDDOWN`.
  * `op19_closeAccount_constructive`: a flat portfolio with zero capital and zero margin totals, signed by its
    stored owner, accepts `CloseAccount` to a distinct writable recipient. `Core.dispatch` returns `.ok`, the
    transaction is a `ProgramAgaveStep`, the portfolio is deleted and the recipient gets its balance.
    The handler also zeroes the data and writes the `MAGIC_CLOSED` tombstone. That readback is not restated here.
    The owner-as-recipient form (duplicate marker) is out of scope: `LocalTxSetup` requires distinct keys.
  * `op16_resolveMarket_constructive` (namespace `PromiseCoreWindDownOpsFwd`): a wind-down market whose open
    interest, raw basis and active-leg count are all zero accepts `ResolveMarket` with an EMPTY signer list.
    Compiled `Core.dispatch` returns `.ok` (`ExitStep.run`), the transaction is a `ProgramAgaveStep` writing only
    the market (`ExitStep`), and the committed market is `resolved before`: `status = STATUS_RESOLVED`, the payout
    ratio frozen at `min realizedPool totalPosPnl / totalPosPnl`, `insFronted = 0`, every other field unchanged.
    It REQUIRES `totalPosPnl ≠ 0` (some winner PnL is still unclaimed). With `totalPosPnl = 0` the handler also
    runs the dust and orphan sweep of `sweepResolvedDust`. That branch is NOT proved here.
  * `startWindDown_witness`, `closeAccount_witness`, `resolveMarket_witness`: the three theorems instantiated on
    a concrete `witChain` each, real successful runs.
  `Op 10`, `Op 13`, `Op 17` (`PromiseCoreCranksFwd`) and the crank chain are NOT proved in this file.
-/
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.ConstructiveExitAuto
import Percolator.Verify.RefineWindDown
namespace Percolator.Verify.PromiseCoreWindDownCranksFwd
open LeanSVM.Verify.ExitViewAuto (Funded)

open LeanSVM LeanSVM.Verify TxForward ConstructiveChainAuto TxCommitFrame Percolator Percolator.TypedAccounts
open Percolator.Verify.TypedChainComposition

local notation "dp₀" S => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 0)

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- Op 19 accounts: the portfolio (writable), its owner (signer), a distinct rent recipient (writable). -/
def closeMetas (pfl owner dest : Pubkey) : List TxAccMeta := [⟨pfl, true⟩, ⟨owner, false⟩, ⟨dest, true⟩]

section Op19

open Percolator.Core.Kernels

variable {pfl owner dest : Pubkey} {a : ChainAcct}

local notation "M₃" => closeMetas pfl owner dest
local macro "slot!" : term => `(by simp [closeMetas])

/-- **Op 19, forward.** On any chain holding a flat, emptied portfolio whose owner signs, compiled
`Core.dispatch` succeeds on a `CloseAccount` transaction, the transaction is a `ProgramAgaveStep`, and the
commit deletes the portfolio and credits the exact sum to the recipient. -/
theorem op19_closeAccount_constructive {P : AgavePolicy} (S : LocalTxSetup c M₃ [owner] ix pid)
    (signed : P.Signed [owner]) (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.closeAccount)
    (ha : c.accts pfl = some a) (ho : a.owner = pid) (hs : a.data.size = PflOff.size.toNat)
    (hm : (PortfolioHeader.readBytes a.data).magic = MAGIC_PORTFOLIO)
    (hown : (PortfolioHeader.readBytes a.data).owner = owner)
    (cap : (PortfolioHeader.readBytes a.data).capital = 0)
    (locked : (PortfolioHeader.readBytes a.data).totalLockedMm = 0)
    (mm : (PortfolioHeader.readBytes a.data).totalMm = 0) (im : (PortfolioHeader.readBytes a.data).totalIm = 0)
    (flat : ∀ j < 8, (portfolioLayout.readSlotBytes a.data j).active = 0 ∧
      (portfolioLayout.readSlotBytes a.data j).side = SIDE_FLAT)
    (lam : a.lamports.toNat + (c.acctOrEmpty dest).lamports.toNat < 2 ^ 64) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c M₃ [owner] ix pid) = .ok () t ∧
      P.Step pid Core.dispatch c (commitTx c M₃ [owner] t) [owner] ∧
      AbstractSimpleSpecs.CloseCommit c (commitTx c M₃ [owner] t) pfl dest := by
  have ⟨f₀, f₁, f₂⟩ := (⟨S.facts 0 slot!, S.facts 1 slot!, S.facts 2 slot!⟩ : _ ∧ _ ∧ _)
  have acct : S.slots.acct ⟨0, slot!⟩ = a := acct_of_lookup ha
  have sz : (S.slots.acct ⟨0, slot!⟩).data.size = PflOff.size.toNat := acct ▸ hs
  have mk₀ : (S.slots.sPre.readU8 (S.slots.slotPtr 0) == ABI.nonDupMarker) = true := beq_iff_eq.mpr f₀.marker
  have mk₁ : (S.slots.sPre.readU8 (S.slots.slotPtr 1) == ABI.nonDupMarker) = true := beq_iff_eq.mpr f₁.marker
  have mk₂ : (S.slots.sPre.readU8 (S.slots.slotPtr 2) == ABI.nonDupMarker) = true := beq_iff_eq.mpr f₂.marker
  have sg := f₁.signer_ne (List.mem_singleton_self _)
  have w₀ := f₀.writable_ne (S.metaWritable ⟨0, slot!⟩ rfl)
  have w₂ := f₂.writable_ne (S.metaWritable ⟨2, slot!⟩ rfl)
  have own := f₀.owned (acct ▸ ho)
  have len : (S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) == PflOff.size) = true :=
    beq_iff_eq.mpr (f₀.dataLen.trans (by rw [sz, UInt64.ofNat_toNat]))
  have lenOr : (S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) == PflOff.size ||
      S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) == Market.size) = true :=
    (Bool.true_or _).symm ▸ congrArg (· || _) len
  have kne : readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 0)) ≠
      readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 2)) := fun h =>
    S.key_ne (i := ⟨0, slot!⟩) (j := ⟨2, slot!⟩) (Fin.ne_of_val_ne (Nat.zero_ne_add_one 1))
      ((f₀.key.symm.trans h).trans f₂.key)
  have rd := (f₀.readStruct (svm_codec PortfolioHeader) (Nat.le_trans (by decide) (Nat.le_of_eq sz.symm))).trans
    (congrArg PortfolioHeader.readBytes (congrArg ChainAcct.data acct))
  have mg : (S.slots.sPre.readU32 ((dp₀ S) + PortfolioHeader.magicOff) == MAGIC_PORTFOLIO) = true :=
    beq_iff_eq.mpr ((congrArg PortfolioHeader.magic rd).trans hm)
  have ow : readPubkey S.slots.sPre ((dp₀ S) + PortfolioHeader.ownerOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 1)) :=
    (congrArg PortfolioHeader.owner rd).trans (hown.trans f₁.key.symm)
  have zz : (S.slots.sPre.readU64 ((dp₀ S) + PortfolioHeader.capitalOff) == 0 &&
      S.slots.sPre.readU64 ((dp₀ S) + PortfolioHeader.totalLockedMmOff) == 0 &&
      S.slots.sPre.readU64 ((dp₀ S) + PortfolioHeader.totalMmOff) == 0 &&
      S.slots.sPre.readU64 ((dp₀ S) + PortfolioHeader.totalImOff) == 0) = true := by
    rw [show S.slots.sPre.readU64 _ = _ from (congrArg PortfolioHeader.capital rd).trans cap,
      show S.slots.sPre.readU64 _ = _ from (congrArg PortfolioHeader.totalLockedMm rd).trans locked,
      show S.slots.sPre.readU64 _ = _ from (congrArg PortfolioHeader.totalMm rd).trans mm,
      show S.slots.sPre.readU64 _ = _ from (congrArg PortfolioHeader.totalIm rd).trans im]
    rfl
  have slots := (portfolioLayout.readBytes_pre S.slots (i := ⟨0, slot!⟩) rfl (Nat.le_of_eq sz.symm)).2.1
  have loop : TxExecState (fun _ => False) (checkAllLegsFlatLoop (dp₀ S) 0) S.slots.sPre () S.slots.sPre :=
    fwd_of_eq (Specs.checkAllLegsFlatLoop_succeeds _ 0 _ fun j _ h8 => by
      have e := slots j.toNat h8
      rw [UInt64.ofNat_toNat, acct] at e
      exact (show _ = Leg.read _ (legPtrAt _ j) from e) ▸ flat j.toNat h8)
  have hp := TxForward.fwd_parse3 S.slots (Nat.le_refl 3)
  have exec : ∃ t, Core.SimpleOps.handleCloseAccount ACC_MEM_LO S.slots.sPre = .ok () t := by
    open Core.Impl.SimpleOpsDsl in
    obtain ⟨⟨⟩, z, cert, -⟩ := fwd_zeroWords (dp₀ S) 0 (PflOff.size >>> 3) S.slots.sPre
      (f₀.spanValid (w := PflOff.size) (Nat.le_of_eq sz.symm)).2
    let idx : Slot3 → Fin (M₃).length := fun
      | .a0 => ⟨0, slot!⟩
      | .a1 => ⟨1, slot!⟩
      | .a2 => ⟨2, slot!⟩
    have full : ∀ i : Slot3, S.slots.nonDup (idx i) = true := fun i => by
      cases i
      all_goals exact S.nonDup _
    have hDec := Query.decodeSlots S.slots idx full (MemStackOr.refl _ _) tag.1
    have hReadValid := closeAccountHandler.read.valid hDec (AbstractSimpleSpecs.closeAccount_read_bounded _)
    have hEval : closeAccountHandler.read.eval (Query.inputs c M₃ [owner] ix pid idx) = .ok true := by
      simp only [closeAccountHandler, requireSpec, requireDistinct, queryIf,
        Query.query_bind, Query.exists_unit, VerifiedHandler.AccountSpec.check_eval_ok_iff,
        Query.size, Query.check, Query.same, Query.tag, Query.Key.get, Query.word, Query.byte,
        checkAllLegsFlat, checkLegFlat, Query.succeeds_test, Except.ok.injEq, exists_eq_left',
        Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        beq_iff_eq, and_true, Pure.pure, Query.pure]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine {
          writable := fun _ => S.metaWritable ⟨0, slot!⟩ rfl
          signer := fun h => nomatch h
          owner := ?_
          minSize := fun h => nomatch h
          magic := fun _ _ h => nomatch h
          tag := fun _ _ h => nomatch h }
        simp only [Query.inputs, idx, closeMetas, ownedWritableSpec, Chain.acctOrEmpty,
          List.getElem_cons_zero, ha]
        exact ho
      · refine {
          writable := fun h => nomatch h
          signer := fun _ => ?_
          owner := trivial
          minSize := fun h => nomatch h
          magic := fun _ _ h => nomatch h
          tag := fun _ _ h => nomatch h }
        simp only [Query.inputs, idx, closeMetas, List.getElem_cons_succ, List.getElem_cons_zero,
          List.mem_singleton]
        rfl
      · exact {
          writable := fun _ => S.metaWritable ⟨2, slot!⟩ rfl
          signer := fun h => nomatch h
          owner := trivial
          minSize := fun h => nomatch h
          magic := fun _ _ h => nomatch h
          tag := fun _ _ h => nomatch h }
      · simp only [Query.inputs, idx, closeMetas, List.getElem_cons_succ, List.getElem_cons_zero]
        exact decide_eq_false (S.key_ne (i := ⟨0, slot!⟩) (j := ⟨2, slot!⟩)
          (Fin.ne_of_val_ne (Nat.zero_ne_add_one 1)))
      · left
        simp only [Query.inputs, idx, closeMetas, Chain.acctOrEmpty, List.getElem_cons_zero, ha, hs]
        rfl
      · simp only [Query.inputs, idx, closeMetas, Chain.acctOrEmpty, List.getElem_cons_zero, ha]
        have hmB : byteArrayReadU32 a.data PortfolioHeader.magicOff.toNat = MAGIC_PORTFOLIO := hm
        rw [ite_eq_left hmB]
        simp only [Query.query_bind, Query.exists_unit, Query.succeeds_test,
          Except.ok.injEq, exists_eq_left', and_true, idx,
          List.getElem_cons_succ, List.getElem_cons_zero, ha]
        have hSzA : UInt64.ofNat a.data.size = PflOff.size := by
          rw [hs]
          rfl
        have hOwnA : byteArrayReadPubkey a.data PortfolioHeader.ownerOff.toNat = owner := hown
        refine ⟨by simp [hSzA], decide_eq_true hOwnA, ⟨⟨⟨cap, locked⟩, mm⟩, im⟩, ?_⟩
        have hLeg (j : Nat) (hj : j < 8) :
            byteArrayRead a.data (PortfolioHeader.size + UInt64.ofNat j * Leg.size + Leg.activeOff).toNat = 0 ∧
            byteArrayRead a.data (PortfolioHeader.size + UInt64.ofNat j * Leg.size + Leg.sideOff).toNat =
              SIDE_FLAT := by
          have hFlat := flat j hj
          dsimp only [portfolioLayout, TypedStructArray.readSlotBytes, TypedStructArray.slotOffNat,
            Leg.readBytes, PortfolioHeader.size, Leg.size, Leg.activeOff, Leg.sideOff] at hFlat
          change byteArrayRead (sliceBytes a.data (144 + j * 104) 104) 0 = 0 ∧
            byteArrayRead (sliceBytes a.data (144 + j * 104) 104) 1 = SIDE_FLAT at hFlat
          rw [byteArrayRead_sliceBytes a.data _ 104 0 (by decide),
            byteArrayRead_sliceBytes a.data _ 104 1 (by decide), Nat.add_zero] at hFlat
          have hOff : (PortfolioHeader.size + UInt64.ofNat j * Leg.size).toNat = 144 + j * 104 := by
            have hj8 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
            rcases hj8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals decide
          have hAOff : (PortfolioHeader.size + UInt64.ofNat j * Leg.size + Leg.activeOff).toNat = 144 + j * 104 := by
            rw [show Leg.activeOff = 0 from rfl, u64_add_0, hOff]
          have hSOff : (PortfolioHeader.size + UInt64.ofNat j * Leg.size + Leg.sideOff).toNat = 144 + j * 104 + 1 := by
            have h1 : Leg.sideOff.toNat = 1 := rfl
            rw [u64_add_toNat_noWrap (by omega), hOff, h1]
          rw [hAOff, hSOff]
          exact hFlat
        exact ⟨hLeg 0 (by decide), hLeg 1 (by decide), hLeg 2 (by decide), hLeg 3 (by decide),
          hLeg 4 (by decide), hLeg 5 (by decide), hLeg 6 (by decide), hLeg 7 (by decide)⟩
    have hIxGe : decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 1) = true := by
      apply decide_eq_true
      apply UInt64.le_iff_toNat_le.mpr
      have hSm := S.bounds.2.2
      dsimp only [TxBuilderAuto.ixSlice]
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact tag.1
    have hLamSum : (S.slots.sPre.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset)).toNat +
        (S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset)).toNat < 2 ^ 64 := by
      rw [f₂.lamports, f₀.lamports, acct, S.acct_eq ⟨2, slot!⟩ dest]
      omega
    have hRdAt (f : Slot3 → AccountView) (h0 : f .a0 = S.slots.slotPtr 0)
        (h1 : f .a1 = S.slots.slotPtr 1) (h2 : f .a2 = S.slots.slotPtr 2) :
        closeAccountHandler.read.run
          ⟨f, ⟨(TxBuilderAuto.ixSlice S.slots).ptr, (TxBuilderAuto.ixSlice S.slots).len⟩,
            (TxBuilderAuto.ixSlice S.slots).ptr + (TxBuilderAuto.ixSlice S.slots).len⟩ S.slots.sPre =
        .ok true S.slots.sPre := by
      have hCur : (⟨f, ⟨(TxBuilderAuto.ixSlice S.slots).ptr, (TxBuilderAuto.ixSlice S.slots).len⟩,
          (TxBuilderAuto.ixSlice S.slots).ptr + (TxBuilderAuto.ixSlice S.slots).len⟩ : Query.Cursor Slot3) =
          Query.slotCursor S.slots idx :=
        congrArg (fun g => Query.Cursor.mk g (TxBuilderAuto.ixSlice S.slots) S.slots.progIdPtr)
          (funext fun | .a0 => h0 | .a1 => h1 | .a2 => h2)
      rw [hCur, hReadValid, hEval]
      rfl
    unfold Core.SimpleOps.handleCloseAccount Core.SimpleOps.CloseAccountAccs.unpack
    dsimp only [Bind.bind, SolanaM.bind]
    rw [hp.run]
    dsimp only [Pure.pure, SolanaM.pure, requireNonDup, AccountView.requireNonDup,
      AccountView.resolveDup, rawLoadU8, SolanaM.require, Bind.bind, SolanaM.bind]
    simp only [mk₀, mk₁, mk₂, ↓reduceIte, SolanaM.pure]
    unfold Core.SimpleOps.runCloseAccount runDirectClose Query.Close.run
    dsimp only [Bind.bind, SolanaM.bind, SolanaM.require, Pure.pure, SolanaM.pure]
    rw [ite_eq_left hIxGe]
    dsimp only [SolanaM.pure]
    rw [hRdAt _ rfl rfl rfl]
    dsimp only [closeAccountHandler, Pure.pure, Query.Scalar.pure, SolanaM.pure,
      AccountView.lamports, rawLoadU64, writesZeroWords, LeanSVM.Writes.put, LeanSVM.Writes.nil,
      Query.Close.tail, Query.Event.emit, Query.slotCursor, idx]
    have hAddOk : checkedAdd64 (S.slots.sPre.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset))
        (S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset)) S.slots.sPre =
        .ok (S.slots.sPre.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) +
          S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset)) S.slots.sPre :=
      (checkedAdd64_ok_iff ..).mpr ⟨hLamSum, rfl, u64_add_toNat_noWrap hLamSum, rfl⟩
    rw [hAddOk]
    rw [ite_eq_left rfl]
    dsimp only [Bind.bind, SolanaM.bind]
    rw [cert.run]
    dsimp only [Bind.bind, SolanaM.bind, storeU64, rawStoreU64, AccountView.setLamports,
      log64, sysLog64]
    exact ⟨_, rfl⟩
  obtain ⟨t, handler⟩ := exec
  have run : Core.dispatch ACC_MEM_LO S.slots.sPre = .ok () t :=
    ((dispatch_route S tag.1).trans (congrArg (route · ACC_MEM_LO S.slots.sPre) tag.2)).trans handler
  obtain ⟨_, -, -, -, effect, -⟩ := AbstractSimpleSpecs.handleCloseAccount_spec S.bounds handler
  exact ⟨t, run, AgaveConstructiveStep.target_of_ok S.slots signed run, effect⟩

end Op19

/-! ## Non-vacuity: one concrete chain on which both cranks run -/

/-- A program-owned active market: magic `MKTP`, every other byte zero. -/
def witMkt : ChainAcct := ⟨⟨5, 6, 7, 8⟩, ⟨1, 2, 3, 4⟩, 1, ⟨#[0x4D, 0x4B, 0x54, 0x50] ++ Array.replicate 460 0⟩, false⟩

/-- A program-owned flat, empty portfolio: magic `PFLO`, every other byte zero (owner is the zero key). -/
def witPfl : ChainAcct := ⟨⟨9, 9, 9, 9⟩, ⟨1, 2, 3, 4⟩, 1, ⟨#[0x50, 0x46, 0x4C, 0x4F] ++ Array.replicate 972 0⟩, false⟩

/-- The two accounts at slot `1`. The market's oracle slot and staleness bound are both `0`. -/
def witChain : Chain := WitnessAuto.mkChain 1 [witMkt, witPfl]

/-- Witness kit shared by the Core forward files: the permissive policy (every key may sign, none is a PDA),
    the key `n`, and `n` zero bytes with the listed single-byte fields set. -/
def witPolicy : AgavePolicy := ⟨fun _ => False, fun _ => False, fun _ => True, fun _ => False, fun _ => True⟩
def wk (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
def wb (n : Nat) (sets : List (Nat × UInt8)) : ByteArray :=
  ⟨sets.foldl (fun a p => a.setIfInBounds p.1 p.2) (Array.replicate n 0)⟩

/-- `op14_startWindDown_constructive` applies to `witChain`: the crank is a real successful run. -/
theorem startWindDown_witness : ∃ t, Core.dispatch ACC_MEM_LO
    (serializeTx witChain (windDownMetas witMkt.key) [] ⟨#[14]⟩ witMkt.owner) = .ok () t := by
  obtain ⟨t, _, run, -⟩ := op14_startWindDown_constructive (P := witPolicy) (c := witChain) (mktKey := witMkt.key)
    (ix := ⟨#[14]⟩) (pid := witMkt.owner) (a := witMkt) ⟨by decide +kernel, by decide, by decide, by decide⟩
    (by
      unfold Funded
      decide +kernel) ⟨by decide, rfl⟩ rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  exact ⟨t, run⟩

/-- `witPfl` is a flat, empty portfolio owned by the zero key. -/
theorem witPfl_flat : witPfl.data.size = PflOff.size.toNat ∧
    (PortfolioHeader.readBytes witPfl.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes witPfl.data).owner = ⟨0, 0, 0, 0⟩ ∧
    (PortfolioHeader.readBytes witPfl.data).capital = 0 ∧ (PortfolioHeader.readBytes witPfl.data).totalLockedMm = 0 ∧
    (PortfolioHeader.readBytes witPfl.data).totalMm = 0 ∧ (PortfolioHeader.readBytes witPfl.data).totalIm = 0 ∧
    ∀ j < 8, (portfolioLayout.readSlotBytes witPfl.data j).active = 0 ∧
      (portfolioLayout.readSlotBytes witPfl.data j).side = SIDE_FLAT := by decide +kernel

/-- `op19_closeAccount_constructive` applies to `witChain` with the zero key signing. -/
theorem closeAccount_witness : ∃ t, Core.dispatch ACC_MEM_LO (serializeTx witChain
    (closeMetas witPfl.key ⟨0, 0, 0, 0⟩ ⟨7, 7, 7, 7⟩) [⟨0, 0, 0, 0⟩] ⟨#[19]⟩ witPfl.owner) = .ok () t := by
  obtain ⟨size, magic, owner, cap, locked, mm, im, flat⟩ := witPfl_flat
  obtain ⟨t, run, -⟩ := op19_closeAccount_constructive (P := witPolicy) (c := witChain) (pfl := witPfl.key)
    (owner := ⟨0, 0, 0, 0⟩) (dest := ⟨7, 7, 7, 7⟩) (ix := ⟨#[19]⟩) (pid := witPfl.owner) (a := witPfl)
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩ (fun _ _ => ⟨trivial, id⟩) ⟨by decide, rfl⟩
    rfl rfl size magic owner cap locked mm im flat (by decide +kernel)
  exact ⟨t, run⟩

end Percolator.Verify.PromiseCoreWindDownCranksFwd

/-! ## Op 16 `ResolveMarket` -/
namespace Percolator.Verify.PromiseCoreWindDownOpsFwd

open LeanSVM.Verify.ExitViewAuto

open LeanSVM LeanSVM.Verify TxForward ConstructiveChainAuto ConstructiveExitAuto TxCommitFrame
open Percolator Percolator.TypedAccounts Percolator.Verify.TypedChainComposition
open PromiseCoreWindDownCranksFwd (dispatch_route witPolicy)

variable {c : Chain} {ix : ByteArray} {pid : Pubkey}

/-- No-wrap address facts of a field inside a valid span, and inclusion of its bytes in the span. -/
theorem fieldIn {m sz : UInt64} (v : SpanValid m sz) (off w : UInt64) (fit : off.toNat + w.toNat ≤ sz.toNat) :
    ((m + off).toNat = m.toNat + off.toNat ∧ (m + off).toNat + w.toNat ≤ 2 ^ 64 ∧
      STACK_MEM_HI.toNat ≤ (m + off).toNat) ∧ ∀ x, inSpan (m + off) w x → inSpan m sz x :=
  ⟨v.field_noWrap fit, fun _ => v.inSpan_sub fit⟩

/-- The market record after Op 16: resolved, with the payout ratio frozen and fronted debt cancelled. -/
def resolved (b : Market) : Market :=
  { b with status := STATUS_RESOLVED, insFronted := 0, resolvedDen := b.totalPosPnl
           resolvedNum := if b.realizedPool < b.totalPosPnl then b.realizedPool else b.totalPosPnl }

/-- Op 16 accounts: the DEX and the market, both writable. No signer is listed. -/
def resolveMetas (dex mkt : Pubkey) : List TxAccMeta := [⟨dex, true⟩, ⟨mkt, true⟩]

section Op16
variable {dex mkt : Pubkey} {d m : ChainAcct}
local notation "M₂" => resolveMetas dex mkt
local macro "slot!" : term => `(by simp [resolveMetas])
local notation "dd" S => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 0)
local notation "md" S => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 1)

/-- **Op 16, forward.** On any chain holding a program-owned DEX and a wind-down market linked to it, with
    zero open interest, raw basis and active legs on both sides and `totalPosPnl ≠ 0`, compiled `Core.dispatch`
    succeeds on a `ResolveMarket` transaction with an empty signer list. The step commits only the market,
    whose record becomes `resolved before`. There is no oracle, clock or authority premise. -/
theorem op16_resolveMarket_constructive {P : AgavePolicy} (S : LocalTxSetup c M₂ [] ix pid)
    (funded : Funded c M₂)
    (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.resolveMarket)
    (hd : c.accts dex = some d) (hdo : d.owner = pid) (hds : d.data.size = Dex.size.toNat)
    (hdm : byteArrayReadU32 d.data 0 = MAGIC_DEX)
    (hm : c.accts mkt = some m) (hmo : m.owner = pid) (hms : m.data.size = Market.size.toNat)
    (hmm : byteArrayReadU32 m.data 0 = MAGIC_MARKET)
    (link : (Market.readBytes m.data).dex = dex)
    (wd : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (z1 : (Market.readBytes m.data).oiLong = 0) (z2 : (Market.readBytes m.data).oiShort = 0)
    (z3 : (Market.readBytes m.data).rawBasisLong = 0) (z4 : (Market.readBytes m.data).rawBasisShort = 0)
    (z5 : (Market.readBytes m.data).activeLegs = 0)
    (pnl : (Market.readBytes m.data).totalPosPnl ≠ 0) :
    ∃ t m', ExitStep P pid Core.dispatch S [⟨1, slot!⟩] t ∧ (commitTx c M₂ [] t).accts mkt = some m' ∧
      Market.readBytes m'.data = resolved (Market.readBytes m.data) := by
  have f₀ := S.facts 0 slot!
  have f₁ := S.facts 1 slot!
  have a₀ : S.slots.acct ⟨0, slot!⟩ = d := acct_of_lookup hd
  have a₁ : S.slots.acct ⟨1, slot!⟩ = m := acct_of_lookup hm
  have s₀ : (S.slots.acct ⟨0, slot!⟩).data.size = Dex.size.toNat := a₀ ▸ hds
  have s₁ : (S.slots.acct ⟨1, slot!⟩).data.size = Market.size.toNat := a₁ ▸ hms
  have w₀ := f₀.writable_ne (S.metaWritable ⟨0, slot!⟩ rfl)
  have w₁ := f₁.writable_ne (S.metaWritable ⟨1, slot!⟩ rfl)
  have o₀ := f₀.owned (a₀ ▸ hdo)
  have o₁ := f₁.owned (a₁ ▸ hmo)
  have l₀ := f₀.dataLen.trans (by rw [s₀, UInt64.ofNat_toNat])
  have l₁ := f₁.dataLen.trans (by rw [s₁, UInt64.ofNat_toNat])
  have rd := (f₁.readStruct (svm_codec Market) (Nat.le_of_eq s₁.symm)).trans
    (congrArg Market.readBytes (congrArg ChainAcct.data a₁))
  have g₀ : S.slots.sPre.readU32 (dd S) = MAGIC_DEX := by
    have h := f₀.readU32 0 (Nat.le_trans (by decide) (Nat.le_of_eq s₀.symm))
    rw [u64_add_0, a₀] at h
    exact h.trans hdm
  have g₁ : S.slots.sPre.readU32 (md S) = MAGIC_MARKET := by
    rw [← u64_add_0 (md S)]
    exact (congrArg Market.magic rd).trans hmm
  have lk : readPubkey S.slots.sPre ((md S) + Market.dexOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 0)) :=
    (congrArg Market.dex rd).trans (link.trans f₀.key.symm)
  have st := beq_iff_eq.mpr ((congrArg Market.status rd).trans wd)
  have zz : (S.slots.sPre.readU64 ((md S) + Market.oiLongOff) == 0 &&
      S.slots.sPre.readU64 ((md S) + Market.oiShortOff) == 0 &&
      S.slots.sPre.readU64 ((md S) + Market.rawBasisLongOff) == 0 &&
      S.slots.sPre.readU64 ((md S) + Market.rawBasisShortOff) == 0 &&
      S.slots.sPre.readU64 ((md S) + Market.activeLegsOff) == 0) = true := by
    rw [show S.slots.sPre.readU64 _ = _ from (congrArg Market.oiLong rd).trans z1,
      show S.slots.sPre.readU64 _ = _ from (congrArg Market.oiShort rd).trans z2,
      show S.slots.sPre.readU64 _ = _ from (congrArg Market.rawBasisLong rd).trans z3,
      show S.slots.sPre.readU64 _ = _ from (congrArg Market.rawBasisShort rd).trans z4,
      show S.slots.sPre.readU64 _ = _ from (congrArg Market.activeLegs rd).trans z5]
    rfl
  have tp : ¬ (S.slots.sPre.readU64 ((md S) + Market.totalPosPnlOff) == 0) = true :=
    fun h => pnl ((congrArg Market.totalPosPnl rd).symm.trans (beq_iff_eq.mp h))
  have hp := TxForward.fwd_unpack2 S.slots PErr.aliasedAccounts (Nat.le_refl 2) (fun _ _ => rfl)
  have writeU64_readU64_mem (st : SvmState) (p : Ptr) (nw : p.toNat + 8 ≤ 2 ^ 64) :
      (st.writeU64 p (st.readU64 p)).mem = st.mem := by
    have hEq := memReadBytes_8_eq_u64ToLeBytes st.mem p
    have ha : ∀ k : UInt64, p + k + 1 = p + (k + 1) := fun k => u64_add_assoc p k 1
    simp only [memReadBytes, u64ToLeBytes, ha, List.cons.injEq, and_true] at hEq
    funext a
    by_cases hIn : inSpan p 8 a
    · unfold inSpan at hIn
      have hLe : p ≤ a := UInt64.le_iff_toNat_le.mpr hIn.1
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hSub : (a - p).toNat = a.toNat - p.toNat := UInt64.toNat_sub_of_le _ _ hLe
      have hOff : (a - p).toNat < 8 := by omega
      have haEq : a = p + (a - p) := by
        apply UInt64.toNat_inj.mp
        rw [u64_add_toNat_noWrap (by omega), hSub]
        omega
      have hCases : a = p ∨ a = p + 1 ∨ a = p + 2 ∨ a = p + 3 ∨ a = p + 4 ∨ a = p + 5 ∨ a = p + 6 ∨ a = p + 7 := by
        rw [haEq]
        have hd : (a - p).toNat = 0 ∨ (a - p).toNat = 1 ∨ (a - p).toNat = 2 ∨ (a - p).toNat = 3 ∨
            (a - p).toNat = 4 ∨ (a - p).toNat = 5 ∨ (a - p).toNat = 6 ∨ (a - p).toNat = 7 := by omega
        have hEqU : a - p = UInt64.ofNat (a - p).toNat := UInt64.ofNat_toNat.symm
        rw [hEqU]
        rcases hd with h | h | h | h | h | h | h | h
        · rw [h]
          exact Or.inl (u64_add_0 p)
        · rw [h]
          exact Or.inr (Or.inl rfl)
        · rw [h]
          exact Or.inr (Or.inr (Or.inl rfl))
        · rw [h]
          exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · rw [h]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · rw [h]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · rw [h]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · rw [h]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      have hNe (i j : UInt64) (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : i.toNat ≠ j.toNat) : p + i ≠ p + j := by
        intro h
        have hTo := congrArg UInt64.toNat h
        rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)] at hTo
        omega
      have hNe0 (j : UInt64) (hj : j.toNat < 8) (hne : 0 ≠ j.toNat) : p ≠ p + j := by
        have h := hNe 0 j (by decide) hj hne
        rwa [u64_add_0] at h
      rw [← memWriteU64_eq_writeU64_mem]
      unfold memWriteU64 memWriteU8
      rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [beq_false_of_ne (hNe0 1 (by decide) (by decide)), beq_false_of_ne (hNe0 2 (by decide) (by decide)),
          beq_false_of_ne (hNe0 3 (by decide) (by decide)), beq_false_of_ne (hNe0 4 (by decide) (by decide)),
          beq_false_of_ne (hNe0 5 (by decide) (by decide)), beq_false_of_ne (hNe0 6 (by decide) (by decide)),
          beq_false_of_ne (hNe0 7 (by decide) (by decide)), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        exact hEq.1.symm
      · simp only [beq_false_of_ne (hNe 1 2 (by decide) (by decide) (by decide)),
          beq_false_of_ne (hNe 1 3 (by decide) (by decide) (by decide)),
          beq_false_of_ne (hNe 1 4 (by decide) (by decide) (by decide)),
          beq_false_of_ne (hNe 1 5 (by decide) (by decide) (by decide)),
          beq_false_of_ne (hNe 1 6 (by decide) (by decide) (by decide)),
          beq_false_of_ne (hNe 1 7 (by decide) (by decide) (by decide)),
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        exact hEq.2.1.symm
      · simp only [beq_false_of_ne (hNe 2 3 (by decide) (by decide) (by decide)),
          beq_false_of_ne (hNe 2 4 (by decide) (by decide) (by decide)),
          beq_false_of_ne (hNe 2 5 (by decide) (by decide) (by decide)),
          beq_false_of_ne (hNe 2 6 (by decide) (by decide) (by decide)),
          beq_false_of_ne (hNe 2 7 (by decide) (by decide) (by decide)),
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        exact hEq.2.2.1.symm
      · simp only [beq_false_of_ne (hNe 3 4 (by decide) (by decide) (by decide)),
          beq_false_of_ne (hNe 3 5 (by decide) (by decide) (by decide)),
          beq_false_of_ne (hNe 3 6 (by decide) (by decide) (by decide)),
          beq_false_of_ne (hNe 3 7 (by decide) (by decide) (by decide)),
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        exact hEq.2.2.2.1.symm
      · simp only [beq_false_of_ne (hNe 4 5 (by decide) (by decide) (by decide)),
          beq_false_of_ne (hNe 4 6 (by decide) (by decide) (by decide)),
          beq_false_of_ne (hNe 4 7 (by decide) (by decide) (by decide)),
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        exact hEq.2.2.2.2.1.symm
      · simp only [beq_false_of_ne (hNe 5 6 (by decide) (by decide) (by decide)),
          beq_false_of_ne (hNe 5 7 (by decide) (by decide) (by decide)),
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        exact hEq.2.2.2.2.2.1.symm
      · simp only [beq_false_of_ne (hNe 6 7 (by decide) (by decide) (by decide)),
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        exact hEq.2.2.2.2.2.2.1.symm
      · simp only [beq_self_eq_true, ↓reduceIte]
        exact hEq.2.2.2.2.2.2.2.symm
    · exact mem_writeU64_outside_span st p a _ nw hIn
  have exec : ∃ t, Core.SimpleOps.handleResolveMarket ACC_MEM_LO S.slots.sPre = .ok () t ∧
      MemStackOr S.slots.sPre t (dirtyData S.slots [⟨1, slot!⟩]) ∧
      Market.read t (md S) = resolved (Market.read S.slots.sPre (md S)) := by
    open Core.Impl.SimpleOpsDsl in
    let idx : Slot2 → Fin (M₂).length := fun
      | .a0 => ⟨0, slot!⟩
      | .a1 => ⟨1, slot!⟩
    have full : ∀ i : Slot2, S.slots.nonDup (idx i) = true := fun i => by
      cases i
      all_goals exact S.nonDup _
    have hDec := Query.decodeSlots S.slots idx full (MemStackOr.refl _ _) tag.1
    have hReadValid := resolveMarketHandler.read.valid hDec (AbstractSimpleSpecs.resolveMarket_read_bounded _)
    let rVal : ResolveRead :=
      ⟨byteArrayReadU64 m.data Market.magicOff.toNat,
       (Market.readBytes m.data).realizedPool, (Market.readBytes m.data).totalPosPnl,
       (Market.readBytes m.data).insurance, (Market.readBytes m.data).rewardAccrued,
       (Market.readBytes m.data).buffer,
       ((byteArrayReadU64 m.data Market.insuranceAuthOff.toNat |||
         byteArrayReadU64 m.data (Market.insuranceAuthOff + 8).toNat |||
         byteArrayReadU64 m.data (Market.insuranceAuthOff + 16).toNat |||
         byteArrayReadU64 m.data (Market.insuranceAuthOff + 24).toNat) != 0),
       ((byteArrayReadU64 m.data Market.rewardRecipientOff.toNat |||
         byteArrayReadU64 m.data (Market.rewardRecipientOff + 8).toNat |||
         byteArrayReadU64 m.data (Market.rewardRecipientOff + 16).toNat |||
         byteArrayReadU64 m.data (Market.rewardRecipientOff + 24).toNat) != 0),
       ((byteArrayReadU64 m.data Market.bufferAuthOff.toNat |||
         byteArrayReadU64 m.data (Market.bufferAuthOff + 8).toNat |||
         byteArrayReadU64 m.data (Market.bufferAuthOff + 16).toNat |||
         byteArrayReadU64 m.data (Market.bufferAuthOff + 24).toNat) != 0),
       (Dex.readBytes d.data).totalResidual, (Dex.readBytes d.data).totalInsurance,
       (Dex.readBytes d.data).totalRewards, (Dex.readBytes d.data).totalBuffer⟩
    have hEval : resolveMarketHandler.read.eval (Query.inputs c M₂ [] ix pid idx) = .ok rVal := by
      simp only [resolveMarketHandler, requireSpec, requireDistinct, fieldPubkeyNonZero,
        Query.query_bind, Query.exists_unit, VerifiedHandler.AccountSpec.check_eval_ok_iff,
        Query.size, Query.check, Query.same, Query.byte, Query.word, Query.Key.get,
        Query.succeeds_test, Except.ok.injEq, exists_eq_left',
        Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
        and_true, Pure.pure, Query.pure]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · refine {
          writable := fun _ => S.metaWritable ⟨0, slot!⟩ rfl
          signer := fun h => nomatch h
          owner := ?_
          minSize := ?_
          magic := fun _ _ h => nomatch h
          tag := fun o tg h => ?_ }
        · simp only [Query.inputs, idx, resolveMetas, dexWrSpec, Chain.acctOrEmpty,
            List.getElem_cons_zero, hd]
          exact hdo
        · intro _
          simp only [Query.inputs, idx, resolveMetas, dexWrSpec, Chain.acctOrEmpty,
            List.getElem_cons_zero, hd, hds]
          decide
        · simp only [dexWrSpec, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Query.inputs, idx, resolveMetas, Chain.acctOrEmpty, List.getElem_cons_zero, hd]
          exact hdm
      · refine {
          writable := fun _ => S.metaWritable ⟨1, slot!⟩ rfl
          signer := fun h => nomatch h
          owner := ?_
          minSize := ?_
          magic := fun _ _ h => nomatch h
          tag := fun o tg h => ?_ }
        · simp only [Query.inputs, idx, resolveMetas, marketWrSpec, Chain.acctOrEmpty,
            List.getElem_cons_succ, List.getElem_cons_zero, hm]
          exact hmo
        · intro _
          simp only [Query.inputs, idx, resolveMetas, marketWrSpec, Chain.acctOrEmpty,
            List.getElem_cons_succ, List.getElem_cons_zero, hm, hms]
          decide
        · simp only [marketWrSpec, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Query.inputs, idx, resolveMetas, Chain.acctOrEmpty,
            List.getElem_cons_succ, List.getElem_cons_zero, hm]
          exact hmm
      · simp only [Query.inputs, idx, resolveMetas, List.getElem_cons_succ, List.getElem_cons_zero]
        exact decide_eq_false (S.key_ne (i := ⟨0, slot!⟩) (j := ⟨1, slot!⟩)
          (Fin.ne_of_val_ne (Nat.zero_ne_add_one 0)))
      · simp only [Query.inputs, idx, resolveMetas, Chain.acctOrEmpty, List.getElem_cons_zero, hd, hds]
        rfl
      · simp only [Query.inputs, idx, resolveMetas, Chain.acctOrEmpty,
          List.getElem_cons_succ, List.getElem_cons_zero, hm, hms]
        rfl
      · simp only [Query.inputs, idx, resolveMetas, Chain.acctOrEmpty,
          List.getElem_cons_succ, List.getElem_cons_zero, hm]
        exact decide_eq_true link
      · simp only [Query.inputs, idx, resolveMetas, Chain.acctOrEmpty,
          List.getElem_cons_succ, List.getElem_cons_zero, hm]
        exact wd
      · simp only [Query.inputs, idx, resolveMetas, Chain.acctOrEmpty,
          List.getElem_cons_succ, List.getElem_cons_zero, hm]
        exact z1
      · simp only [Query.inputs, idx, resolveMetas, Chain.acctOrEmpty,
          List.getElem_cons_succ, List.getElem_cons_zero, hm]
        exact z2
      · simp only [Query.inputs, idx, resolveMetas, Chain.acctOrEmpty,
          List.getElem_cons_succ, List.getElem_cons_zero, hm]
        exact z3
      · simp only [Query.inputs, idx, resolveMetas, Chain.acctOrEmpty,
          List.getElem_cons_succ, List.getElem_cons_zero, hm]
        exact z4
      · simp only [Query.inputs, idx, resolveMetas, Chain.acctOrEmpty,
          List.getElem_cons_succ, List.getElem_cons_zero, hm]
        exact z5
      · simp only [Query.inputs, idx, resolveMetas, Chain.acctOrEmpty,
          List.getElem_cons_succ, List.getElem_cons_zero, hd, hm]
        rfl
    have hIxGe : decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 1) = true := by
      apply decide_eq_true
      apply UInt64.le_iff_toNat_le.mpr
      have hSm := S.bounds.2.2
      dsimp only [TxBuilderAuto.ixSlice]
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact tag.1
    have hBne : (rVal.totPnl != 0) = true := bne_iff_ne.mpr pnl
    let outVal : ResolveOut :=
      ⟨patchMarketStatus rVal.w0 STATUS_RESOLVED,
       if rVal.rPool < rVal.totPnl then rVal.rPool else rVal.totPnl,
       rVal.rPool, rVal.ins, rVal.rew, rVal.buf, rVal.dRes, rVal.dIns, rVal.dRew, rVal.dBuf⟩
    have hComp : resolveComputeRun rVal S.slots.sPre = .ok outVal S.slots.sPre := by
      have hCv := (resolveMarketHandler.compute rVal 0).valid S.slots.sPre
      change resolveComputeRun rVal S.slots.sPre = Query.result S.slots.sPre (resolveComputeSpec rVal) at hCv
      rw [hCv]
      unfold resolveComputeSpec Query.result
      dsimp only
      rw [ite_eq_left hBne]
      rfl
    have vd := f₀.spanValid (w := Dex.size) (Nat.le_of_eq s₀.symm)
    have vm := f₁.spanValid (w := Market.size) (Nat.le_of_eq s₁.symm)
    have hD0 : S.slots.sPre.readU64 ((dd S) + Dex.totalResidualOff) = rVal.dRes := by
      have h := f₀.readU64 Dex.totalResidualOff (Nat.le_trans (by decide) (Nat.le_of_eq s₀.symm))
      rw [a₀] at h
      exact h
    have hD1 : S.slots.sPre.readU64 ((dd S) + Dex.totalInsuranceOff) = rVal.dIns := by
      have h := f₀.readU64 Dex.totalInsuranceOff (Nat.le_trans (by decide) (Nat.le_of_eq s₀.symm))
      rw [a₀] at h
      exact h
    have hD2 : S.slots.sPre.readU64 ((dd S) + Dex.totalRewardsOff) = rVal.dRew := by
      have h := f₀.readU64 Dex.totalRewardsOff (Nat.le_trans (by decide) (Nat.le_of_eq s₀.symm))
      rw [a₀] at h
      exact h
    have hD3 : S.slots.sPre.readU64 ((dd S) + Dex.totalBufferOff) = rVal.dBuf := by
      have h := f₀.readU64 Dex.totalBufferOff (Nat.le_trans (by decide) (Nat.le_of_eq s₀.symm))
      rw [a₀] at h
      exact h
    have hNoOp (st : SvmState) (off : UInt64) (hf : off.toNat + 8 ≤ Dex.size.toNat)
        (hMemEq : st.mem = S.slots.sPre.mem) (v : UInt64) (hv : S.slots.sPre.readU64 ((dd S) + off) = v) :
        (st.writeU64 ((dd S) + off) v).mem = S.slots.sPre.mem := by
      have hStRd : st.readU64 ((dd S) + off) = v := by
        change memReadU64 st.mem ((dd S) + off) = v
        rw [hMemEq]
        exact hv
      rw [← hStRd, writeU64_readU64_mem st ((dd S) + off) (vd.field_noWrap (off := off) (w := 8) hf).2.1, hMemEq]
    have hpStrict : Input.parseStrict2 ACC_MEM_LO PErr.aliasedAccounts S.slots.sPre =
        .ok (S.slots.slotPtr 0, S.slots.slotPtr 1, TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr) S.slots.sPre := by
      have h := hp.run
      unfold LeanSVM.Verify.unpack2 at h
      exact h
    have hRdAt (f : Slot2 → AccountView) (h0 : f .a0 = S.slots.slotPtr 0)
        (h1 : f .a1 = S.slots.slotPtr 1) :
        resolveMarketHandler.read.run ⟨f, TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr⟩ S.slots.sPre =
        .ok rVal S.slots.sPre := by
      have hCur : (⟨f, TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr⟩ : Query.Cursor Slot2) =
          Query.slotCursor S.slots idx :=
        congrArg (fun g => Query.Cursor.mk g (TxBuilderAuto.ixSlice S.slots) S.slots.progIdPtr)
          (funext fun | .a0 => h0 | .a1 => h1)
      rw [hCur, hReadValid, hEval]
      rfl
    have hRunStep : Core.SimpleOps.handleResolveMarket ACC_MEM_LO S.slots.sPre =
        (resolveMarketHandler.fields₁ rVal 0 outVal).emit (dd S)
          ((resolveMarketHandler.fields₂ rVal 0 outVal).emit (md S)
            (resolveMarketHandler.event rVal 0 outVal).emit) S.slots.sPre := by
      unfold Core.SimpleOps.handleResolveMarket runStrict2 runDirect2 Query.Update2.run
      dsimp only [Bind.bind, SolanaM.bind, SolanaM.require, Pure.pure, SolanaM.pure]
      rw [hpStrict]
      dsimp only
      rw [ite_eq_left hIxGe]
      dsimp only [SolanaM.pure]
      rw [hRdAt _ rfl rfl]
      dsimp only [resolveMarketHandler]
      rw [show resolveComputeRun rVal S.slots.sPre = SvmStep.ok outVal S.slots.sPre from hComp]
    dsimp only [resolveMarketHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil, Query.Event.emit,
      Bind.bind, SolanaM.bind, storeU64, rawStoreU64, log64, sysLog64] at hRunStep
    have hExecMem : ∃ t, Core.SimpleOps.handleResolveMarket ACC_MEM_LO S.slots.sPre = .ok () t ∧
        MemStackOr S.slots.sPre t (dirtyData S.slots [⟨1, slot!⟩]) := by
      refine ⟨_, hRunStep, ?_⟩
      have hmD1 := hNoOp S.slots.sPre Dex.totalResidualOff (by decide) rfl rVal.dRes hD0
      have hmD2 := hNoOp _ Dex.totalInsuranceOff (by decide) hmD1 rVal.dIns hD1
      have hmD3 := hNoOp _ Dex.totalRewardsOff (by decide) hmD2 rVal.dRew hD2
      have hmD4 := hNoOp _ Dex.totalBufferOff (by decide) hmD3 rVal.dBuf hD3
      intro x hx
      have hNotM : ¬ inSpan (md S) Market.size x := fun h =>
        hx (Or.inr (S.dataFootprint (i := ⟨1, slot!⟩) List.mem_cons_self (Nat.le_of_eq s₁.symm) x h))
      have hOut (off : UInt64) (hf : off.toNat + 8 ≤ Market.size.toNat) :
          ¬ inSpan ((md S) + off) 8 x := fun h => hNotM (by
        unfold inSpan at h ⊢
        have hNoW := vm.2
        have hOff : ((md S) + off).toNat = (md S).toNat + off.toNat := u64_add_toNat_noWrap (by omega)
        have h8 : (8 : UInt64).toNat = 8 := rfl
        exact ⟨by omega, by omega⟩)
      change _ = S.slots.sPre.mem x
      rw [mem_writeU64_outside_span _ _ x _ (vm.field_noWrap (off := Market.bufferOff) (w := 8) (by decide)).2.1
            (hOut Market.bufferOff (by decide)),
          mem_writeU64_outside_span _ _ x _ (vm.field_noWrap (off := Market.rewardAccruedOff) (w := 8) (by decide)).2.1
            (hOut Market.rewardAccruedOff (by decide)),
          mem_writeU64_outside_span _ _ x _ (vm.field_noWrap (off := Market.insuranceOff) (w := 8) (by decide)).2.1
            (hOut Market.insuranceOff (by decide)),
          mem_writeU64_outside_span _ _ x _ (vm.field_noWrap (off := Market.realizedPoolOff) (w := 8) (by decide)).2.1
            (hOut Market.realizedPoolOff (by decide)),
          mem_writeU64_outside_span _ _ x _ (vm.field_noWrap (off := Market.insFrontedOff) (w := 8) (by decide)).2.1
            (hOut Market.insFrontedOff (by decide)),
          mem_writeU64_outside_span _ _ x _ (vm.field_noWrap (off := Market.magicOff) (w := 8) (by decide)).2.1
            (hOut Market.magicOff (by decide)),
          mem_writeU64_outside_span _ _ x _ (vm.field_noWrap (off := Market.resolvedDenOff) (w := 8) (by decide)).2.1
            (hOut Market.resolvedDenOff (by decide)),
          mem_writeU64_outside_span _ _ x _ (vm.field_noWrap (off := Market.resolvedNumOff) (w := 8) (by decide)).2.1
            (hOut Market.resolvedNumOff (by decide))]
      exact congrFun hmD4 x
    obtain ⟨t, hRunT, hMem1⟩ := hExecMem
    obtain ⟨b', d', m', _, hM', _, _, _, _, _, _, _, _, _, _, _, hMktT, _, _, _⟩ :=
      (AbstractSimpleSpecs.resolveMarket_effect S.bounds funded.existing hRunT).2
    have hmEq : m' = m := Option.some.inj (hM'.symm.trans hm)
    rw [hmEq] at hMktT
    have hMktPost : Market.read t (md S) = resolved (Market.read S.slots.sPre (md S)) := by
      have hPair : AbstractSimpleSpecs.resolvePostPair (dexOf d') (mktOf m) =
          (dexOf d', resolved (Market.readBytes m.data)) := by
        unfold AbstractSimpleSpecs.resolvePostPair resolved
        dsimp only
        have hPnlM : (mktOf m).totalPosPnl ≠ 0 := pnl
        rw [ite_eq_right hPnlM]
        have hMin : min (Market.readBytes m.data).realizedPool (Market.readBytes m.data).totalPosPnl =
            if (Market.readBytes m.data).realizedPool < (Market.readBytes m.data).totalPosPnl
            then (Market.readBytes m.data).realizedPool else (Market.readBytes m.data).totalPosPnl :=
          (UInt64.toNat_inj.mp ((Core.Kernels.Specs.minU_toNat _ _).trans (UInt64ArithAuto.toNat_min _ _).symm)).symm
        simp only [mktOf, hMin]
      have hRdM : Market.read S.slots.sPre (md S) = Market.readBytes m.data := rd
      rw [hRdM, show (md S) = b'.mktData from rfl, hMktT, hPair]
    exact ⟨t, hRunT, hMem1, hMktPost⟩
  obtain ⟨t, hRunT, hMem1, post⟩ := exec
  have run : Core.dispatch ACC_MEM_LO S.slots.sPre = .ok () t :=
    ((dispatch_route S tag.1).trans (congrArg (route · ACC_MEM_LO S.slots.sPre) tag.2)).trans hRunT
  have p : ExitStep P pid Core.dispatch S [⟨1, slot!⟩] t :=
    ⟨constructive_local_step S (fun _ h => nomatch h) run hMem1 (by svm_slots_writable) funded, run⟩
  obtain ⟨m', found, read⟩ := p.readStruct (S.metaWritable ⟨1, slot!⟩ rfl) mkt (svm_codec Market)
    (Nat.le_of_eq s₁.symm)
  exact ⟨t, m', p, found, read.trans (post.trans (congrArg resolved rd))⟩

end Op16

/-! ## Non-vacuity: one concrete chain on which the crank runs -/

/-- A program-owned DEX under the zero key: magic `PDEX`, every other byte zero. -/
def witDex : ChainAcct := ⟨⟨0, 0, 0, 0⟩, ⟨1, 2, 3, 4⟩, 1, ⟨#[0x50, 0x44, 0x45, 0x58] ++ Array.replicate 132 0⟩, false⟩

/-- A drained wind-down market of `witDex`: magic `MKTP`, `status = 1`, `totalPosPnl = 1`, all else zero. -/
def witMkt : ChainAcct := ⟨⟨5, 6, 7, 8⟩, ⟨1, 2, 3, 4⟩, 1,
  ⟨#[0x4D, 0x4B, 0x54, 0x50, 1] ++ Array.replicate 187 0 ++ #[1] ++ Array.replicate 271 0⟩, false⟩

/-- The two accounts at slot `1`. -/
def witChain : Chain := WitnessAuto.mkChain 1 [witDex, witMkt]

/-- `witMkt` meets every market premise of `op16_resolveMarket_constructive`. -/
theorem witMkt_drained : witMkt.data.size = Market.size.toNat ∧ byteArrayReadU32 witMkt.data 0 = MAGIC_MARKET ∧
    (Market.readBytes witMkt.data).dex = witDex.key ∧ (Market.readBytes witMkt.data).status = STATUS_WINDDOWN ∧
    (Market.readBytes witMkt.data).oiLong = 0 ∧ (Market.readBytes witMkt.data).oiShort = 0 ∧
    (Market.readBytes witMkt.data).rawBasisLong = 0 ∧ (Market.readBytes witMkt.data).rawBasisShort = 0 ∧
    (Market.readBytes witMkt.data).activeLegs = 0 ∧ (Market.readBytes witMkt.data).totalPosPnl ≠ 0 := by
  decide +kernel

/-- `op16_resolveMarket_constructive` applies to `witChain`: the crank is a real successful run that commits
    `status = STATUS_RESOLVED` with the payout ratio `0 / 1` (the pool is empty). -/
theorem resolveMarket_witness : ∃ t m', Core.dispatch ACC_MEM_LO
    (serializeTx witChain (resolveMetas witDex.key witMkt.key) [] ⟨#[16]⟩ witMkt.owner) = .ok () t ∧
    (commitTx witChain (resolveMetas witDex.key witMkt.key) [] t).accts witMkt.key = some m' ∧
    (Market.readBytes m'.data).status = STATUS_RESOLVED ∧ (Market.readBytes m'.data).resolvedDen = 1 := by
  obtain ⟨size, magic, link, wd, z1, z2, z3, z4, z5, pnl⟩ := witMkt_drained
  obtain ⟨t, m', p, found, read⟩ := op16_resolveMarket_constructive (P := witPolicy) (c := witChain)
    (dex := witDex.key) (mkt := witMkt.key) (ix := ⟨#[16]⟩) (pid := witMkt.owner) (d := witDex) (m := witMkt)
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩ (by
      unfold Funded
      decide +kernel) ⟨by decide, rfl⟩ rfl rfl
    (by decide +kernel) (by decide +kernel) rfl rfl size magic link wd z1 z2 z3
    z4 z5 pnl
  exact ⟨t, m', p.run, found, read ▸ rfl, read ▸ by decide +kernel⟩

end Percolator.Verify.PromiseCoreWindDownOpsFwd
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespaces ["Percolator.Verify.PromiseCoreWindDownCranksFwd.",
    "Percolator.Verify.PromiseCoreWindDownOpsFwd."]
