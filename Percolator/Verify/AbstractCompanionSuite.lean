import Percolator.Verify.PromiseLimitBook
import Percolator.Core.Dispatch
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedEwmaAndOcoSpecs
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.Hygiene
/-!
# Compiled companion handler specifications
-/

-- Keep `readU8` opaque to `simp`; the SDK tags `readU8 = mem` as `@[simp]`.
attribute [-simp] LeanSVM.Verify.MemBytes.readU8_mem_byte
namespace Percolator.Verify.AbstractCompanionSuite
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep
open LeanSVM.Verify.SvmPeel LeanSVM.Verify.PeelFrameAuto LeanSVM.Verify.MathAuto LeanSVM.Math LeanSVM.Verify.MathSpecs
local macro "pure_auto" : tactic => `(tactic| repeat (first
  | exact PureM.pure _ | exact PureM.require _ _ | exact PureM.rawLoadU8 _ | exact PureM.rawLoadU64 _
  | exact PureM.loadU32 _ _ | exact PureM.loadU64 _ _ | exact PureM.pubkeyEq _ _ | exact PureM.dataLen _
  | exact PureM.isWritable _ | exact PureM.numAccounts _ | exact PureM.skipAccounts _ _
  | exact PureM.parseStrict7 _ _ | exact PureM.nextCursor _ | exact PureM.isExecutable _
  | exact PureM.requireNonDup _ _ | exact PureM.requireKeyEq _ _ _ | refine PureM.bind ?_ fun _ => ?_))
instance (i e : Ptr) : PureOp (parseStrict7Trail i e) := ⟨by pure_auto⟩
instance (t : AccountView) : PureOp (Core.Kernels.checkTokenProg t) := ⟨by pure_auto⟩
instance (p : Ptr) : PureOp (Core.Kernels.pubkeyIsZero p) := ⟨by pure_auto⟩
instance (i : Ptr) : PureOp (Core.VaultOps.VaultTransferAccs.unpack i) := ⟨by pure_auto⟩
instance (i : Ptr) : PureOp (Core.VaultOps.RewardTransferAccs.unpack i) := ⟨by pure_auto⟩
local macro "skipStep " h:ident : tactic => `(tactic| obtain ⟨_, _, _, $h⟩ := (bind_ok_iff ..).mp $h)

section Limit
open Percolator.LimitBook Percolator.LimitBook.Audit Percolator.Verify.PromiseLimitBook
open Percolator.LimitBook.Proofs (onlyIf effects)

/-- Only the book's owner, who signs, places an order, into one of the eight slots. -/
theorem limitMatcher_place_requires_owner_signer (d : Place) (ok : d.ok) :
    ByOwner d.pid d.book d.owner ∧ d.req.slot.toNat < 8 :=
  have allowed := onlyIf.2.1 d ok
  ⟨allowed.2.2.2.1, allowed.2.2.2.2.1⟩

/-- A fill needs a book, a portfolio of its owner that names it, and Percolator's `TradeWithMatcher` running. -/
theorem limitMatcher_match_checks_lpPfl_and_caller (d : Quoting) (ok : d.ok) :
    IsBook d.book.old d.pid ∧ d.FromPercolator :=
  have allowed := onlyIf.2.2.1 d ok
  ⟨allowed.2.2.2.2.2.2.1, allowed.2.2.2.2.2.2.2.1⟩

/-- Every answered offer trades at the price of the order that answered it: for an order without a limit, the mark
moved by its slippage within the market's band, and not past its limit. (`PromiseLimitBook.answered`: every offer of
a successful quote has such an order.) -/
theorem limitMatcher_trigger_price_sound (d : Quoting) (j : Nat) (before : Orders) (i : Nat) (a : MatcherRow)
    (is : Answered d j before i a) :
    Price d.c.slot (before i) a.mark a.bandBps ((view d.book.new.data).quote j).price.toNat :=
  is.2.2.2.1.2.2.2.2.2.2.2.2.1

/-- An untriggered stop or take-profit order answers an offer only at a mark on its side of the trigger. -/
theorem limitMatcher_stop_trigger_direction (d : Quoting) (j : Nat) (before : Orders) (i : Nat) (a : MatcherRow)
    (is : Answered d j before i a) :
    let r := before i
    r.flags &&& FIRED = 0 →
      (r.kind = STOP → (r.buys ≠ 0 → r.trigger ≤ a.mark) ∧ (¬r.buys ≠ 0 → a.mark ≤ r.trigger)) ∧
      (r.kind = TAKE → (r.buys ≠ 0 → a.mark ≤ r.trigger) ∧ (¬r.buys ≠ 0 → r.trigger ≤ a.mark)) :=
  eligible_stop d.c.slot _ a _ is.2.2.2.1

/-- An untriggered trailing order answers an offer only after the mark moved back by its share of the watermark. -/
theorem limitMatcher_trailing_trigger_direction (d : Quoting) (j : Nat) (before : Orders) (i : Nat) (a : MatcherRow)
    (is : Answered d j before i a) :
    let r := before i
    r.flags &&& FIRED = 0 → r.kind = TRAILING →
      let step := (r.trigger.toNat * r.param.toNat + 9999) / 10000
      (r.buys ≠ 0 → r.trigger.toNat + step ≤ a.mark.toNat) ∧
        (¬r.buys ≠ 0 → step < r.trigger.toNat ∧ a.mark.toNat ≤ r.trigger.toNat - step) :=
  eligible_trailing d.c.slot _ a _ is.2.2.2.1

/-- The trigger conditions together. -/
theorem tryFillOrderSlot_untriggered_stop_requires_trigger (d : Quoting) (j : Nat) (before : Orders) (i : Nat)
    (a : MatcherRow)
    (is : Answered d j before i a) :
    let r := before i
    r.flags &&& FIRED = 0 →
      (r.kind = STOP → (r.buys ≠ 0 → r.trigger ≤ a.mark) ∧ (¬r.buys ≠ 0 → a.mark ≤ r.trigger)) ∧
      (r.kind = TAKE → (r.buys ≠ 0 → a.mark ≤ r.trigger) ∧ (¬r.buys ≠ 0 → r.trigger ≤ a.mark)) ∧
      (r.kind = TRAILING →
        let step := (r.trigger.toNat * r.param.toNat + 9999) / 10000
        (r.buys ≠ 0 → r.trigger.toNat + step ≤ a.mark.toNat) ∧
          (¬r.buys ≠ 0 → step < r.trigger.toNat ∧ a.mark.toNat ≤ r.trigger.toNat - step)) := by
  intro r unfired
  have stops := eligible_stop d.c.slot _ a _ is.2.2.2.1 unfired
  exact ⟨stops.1, stops.2, eligible_trailing d.c.slot _ a _ is.2.2.2.1 unfired⟩

end Limit

section Core
open Percolator.Core Percolator.Core.VaultOps Percolator.Core.Kernels Percolator.Verify.TypedChainComposition
private theorem signedTail {rd gb : SolanaM UInt8} {f : UInt8 → UInt8 → SolanaM Unit} {s t : SvmState}
    (h : (rd >>= fun dec => gb >>= f dec) s = .ok () t) : ∃ dec bump st, f dec bump st = .ok () t :=
  let ⟨dec, _, _, h⟩ := (bind_ok_iff ..).mp h
  let ⟨bump, st, _, h⟩ := (bind_ok_iff ..).mp h
  ⟨dec, bump, st, h⟩
def SignedVaultTransfer (dex vault mint dest tok : AccountView) (amount : UInt64) (t : SvmState) : Prop :=
  ∃ (dec bump : UInt8) (beforeCpi : SvmState),
    LeanSVM.CPI.tokenTransferCheckedSigned tok vault mint dest vault amount dec
      TAG_DEX_VAULT dex.keyPtr bump beforeCpi = .ok () t
def CollateralSigner (input : Ptr) (s t : SvmState) : Prop :=
    ∃ (dex subject auth dest mint vault tok : AccountView) (trail : Ptr)
        (count : UInt64) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseStrict7Trail input PErr.aliasedAccounts s =
        .ok (dex, subject, auth, dest, mint, vault, tok, trail, count, ix, prog) s ∧
      s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s auth = readPubkey s (PortfolioHeader.ptr_owner subject.dataPtr) ∧
      accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
      let amount := s.readU64 (ix.ptr + 1)
      0 < amount ∧ SignedVaultTransfer dex vault mint dest tok amount t
def MarketVaultSigner (authPtr : Ptr → Ptr) (cashOff : Ptr) (input : Ptr) (s t : SvmState) : Prop :=
  ∃ (dex subject auth dest mint vault tok : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
    VaultTransferAccs.unpack input s = .ok (dex, subject, auth, dest, mint, vault, tok, ix, prog) s ∧
    s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
    accKey s auth = readPubkey s (authPtr subject.dataPtr) ∧
    accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
    let amount := s.readU64 (ix.ptr + 1)
    0 < amount ∧ amount ≤ s.readU64 (subject.dataPtr + cashOff) ∧ SignedVaultTransfer dex vault mint dest tok amount t
abbrev InsuranceSigner := MarketVaultSigner Market.ptr_insuranceAuth Market.insuranceOff
def RewardSigner (input : Ptr) (s t : SvmState) : Prop :=
    ∃ (dex subject auth dest mint vault tok : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      RewardTransferAccs.unpack input s = .ok (dex, subject, auth, mint, vault, dest, tok, ix, prog) s ∧
      s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s auth = readPubkey s (Market.ptr_rewardRecipient subject.dataPtr) ∧
      accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
      let requested := s.readU64 (ix.ptr + 1)
      let available := s.readU64 (subject.dataPtr + Market.rewardAccruedOff)
      let amount := if (requested == 0) = true then available else requested
      0 < amount ∧ amount ≤ available ∧ SignedVaultTransfer dex vault mint dest tok amount t
abbrev BufferSigner := MarketVaultSigner Market.ptr_bufferAuth Market.bufferOff
local macro "peel_core" n:num pat:rcasesPat hp:ident h:ident : tactic => `(tactic| (
  obtain ⟨$pat, $hp, $h⟩ := bind_pureM_ok $h
  dsimp only at *
  svm_peel_ext_all $h
  (iterate $n skipStep $h)))
private theorem withdraw_read_ok {dex subject auth dest mint vault tok : AccountView}
    {ix : LeanSVM.ByteSlice} {prog : Ptr} {s wRd : SvmState} {rRead : Percolator.Core.Impl.WithdrawRead}
    (hRd : Percolator.Core.Impl.withdrawAction.read.run
      (LeanSVM.Verify.Query.Cursor.fixed (fun i => match i with
        | .dex => dex | .pfl => subject | .owner => auth | .dest => dest
        | .mint => mint | .vault => vault | .tok => tok) ix prog) s = .ok rRead wRd) :
    s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
    accKey s auth = readPubkey s (PortfolioHeader.ptr_owner subject.dataPtr) ∧
    accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
    0 < s.readU64 (ix.ptr + 1) ∧ rRead.amount = s.readU64 (ix.ptr + 1) ∧ wRd = s := by
  have hQBind : ∀ {α β}
      (q : LeanSVM.Verify.Query Percolator.Core.Impl.WithdrawSlot 9 α)
      (f : α → LeanSVM.Verify.Query Percolator.Core.Impl.WithdrawSlot 9 β) p,
      (q >>= f).run p = (q.run p >>= fun a => (f a).run p) :=
    fun _ _ _ => rfl
  have hQPure : ∀ {α} (a : α) p,
      (Pure.pure a : LeanSVM.Verify.Query Percolator.Core.Impl.WithdrawSlot 9 α).run p = Pure.pure a :=
    fun _ _ => rfl
  dsimp only [Percolator.Core.Impl.withdrawAction, Percolator.Core.Impl.withdrawCollateralHandler] at hRd
  simp only [hQBind, hQPure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.signer,
    LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.size,
    LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.arg, LeanSVM.Verify.Query.word,
    LeanSVM.Verify.Query.byte, LeanSVM.Verify.Query.Key.ptr, Percolator.Core.Impl.checkTokenProgQuery] at hRd
  have hWrSt : ∀ {a : AccountView} {b : Bool} {s0 s' : SvmState},
      AccountView.isWritable a s0 = .ok b s' → s' = s0 := by
    intro a b s0 s' hw
    unfold AccountView.isWritable at hw
    obtain ⟨_, _, hR0, hP⟩ := (bind_ok_iff ..).mp hw
    obtain ⟨_, rfl⟩ := (rawLoadU8_ok_iff ..).mp hR0
    exact (pure_ok_iff ..).mp hP |>.2
  obtain ⟨bSg, sSg, hSg, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hSgT, hRd⟩ := SvmPeel.bind_require_ok hRd
  have hAuthSg : s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧ sSg = s := by
    unfold AccountView.isSigner at hSg
    obtain ⟨b0, _, hR0, hP⟩ := (bind_ok_iff ..).mp hSg
    obtain ⟨rfl, rfl⟩ := (rawLoadU8_ok_iff ..).mp hR0
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hP
    exact ⟨by simpa using hSgT, rfl⟩
  rw [hAuthSg.2] at hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [hWrSt hEq] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [hWrSt hEq] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((pubkeyEq_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((rawLoadU64_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((loadU32_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((pubkeyEq_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((rawLoadU64_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((loadU32_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((pubkeyEq_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨bOwn, _, hOwnP, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hOwnEqB, hOwnSt⟩ := (pubkeyEq_ok_iff ..).mp hOwnP
  rw [hOwnSt] at hRd
  obtain ⟨hOwnT, hRd⟩ := SvmPeel.bind_require_ok hRd
  have hOwnEq : accKey s auth = readPubkey s (PortfolioHeader.ptr_owner subject.dataPtr) :=
    (of_decide_eq_true (hOwnEqB.symm.trans hOwnT)).symm
  obtain ⟨_, _, hTok, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mp hTok).1] at hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((pubkeyEq_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨bV, _, hVP, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hVEqB, hVSt⟩ := (pubkeyEq_ok_iff ..).mp hVP
  rw [hVSt] at hRd
  obtain ⟨hVT, hRd⟩ := SvmPeel.bind_require_ok hRd
  have hVEq : accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) :=
    (of_decide_eq_true (hVEqB.symm.trans hVT)).symm
  iterate 3
    obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
    rw [((pubkeyEq_ok_iff ..).mp hEq).2] at hRd
    obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨amt, _, hAmt, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hAmtEq, hAmtSt⟩ := (loadU64_ok_iff ..).mp hAmt
  rw [hAmtSt] at hRd
  obtain ⟨hPos, hRd⟩ := SvmPeel.bind_require_ok hRd
  have hPos' : 0 < s.readU64 (ix.ptr + 1) := by
    apply of_decide_eq_true
    rw [← hAmtEq]
    exact hPos
  iterate 5
    obtain ⟨_, _, hR1, hRd⟩ := (bind_ok_iff ..).mp hRd
    rw [((loadU64_ok_iff ..).mp hR1).2] at hRd
  iterate 2
    obtain ⟨_, _, hR2, hRd⟩ := (bind_ok_iff ..).mp hRd
    rw [((loadU8_ok_iff ..).mp hR2).2] at hRd
  obtain ⟨hReadEq, hRdSt⟩ := (pure_ok_iff ..).mp hRd
  exact ⟨hAuthSg.1, hOwnEq, hVEq, hPos', by
    rw [hReadEq]
    exact hAmtEq, hRdSt⟩

private theorem withdraw_collateral_signer {input : Ptr} {s t : SvmState}
    (h : handleWithdrawCollateral input s = .ok () t) : CollateralSigner input s t := by
  unfold handleWithdrawCollateral at h
  obtain ⟨⟨dex, subject, auth, dest, mint, vault, tok, trail, count, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
  unfold LeanSVM.Verify.Query.CpiUpdate2.run at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨rRead, wRd, hRd, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hAuthSg', hOwnEq, hVEq, hPos', hAmtEq, hRdSt⟩ := withdraw_read_ok hRd
  rw [hRdSt] at h
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  dsimp only [Percolator.Core.Impl.withdrawAction, Percolator.Core.Impl.withdrawCollateralHandler,
    LeanSVM.Writes.put, LeanSVM.Writes.nil, LeanSVM.Writes.emit,
    LeanSVM.Verify.VerifiedCpiHandler.splAfter, LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.after,
    Percolator.Core.Impl.withdrawTransferCall] at h
  iterate 3
    obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  replace h := (LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.run_ok_iff ..).mp h |>.2
  dsimp only [LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.send] at h
  rw [hAmtEq] at h
  exact ⟨dex, subject, auth, dest, mint, vault, tok, trail, count, ix, prog, hp, hAuthSg', hOwnEq, hVEq, hPos',
    ⟨_, _, _, h⟩⟩

private theorem payout_read_ok {authOff cashOff dexOff : UInt64} {allowZeroAll : Bool}
    {dex subject auth dest mint vault tok : AccountView}
    {ix : LeanSVM.ByteSlice} {prog : Ptr} {s wRd : SvmState} {rRead : Percolator.Core.Impl.PayoutRead}
    (hRd : (Percolator.Core.Impl.payoutHandler authOff cashOff dexOff allowZeroAll).read.run
      (LeanSVM.Verify.Query.Cursor.fixed (fun i => match i with
        | .dex => dex | .state => subject | .auth => auth | .tok => dest
        | .mint => mint | .vault => vault | .tokProg => tok) ix prog) s = .ok rRead wRd) :
    s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
    accKey s auth = readPubkey s (subject.dataPtr + authOff) ∧
    accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
    let reqAmt := s.readU64 (ix.ptr + 1)
    let avail := s.readU64 (subject.dataPtr + cashOff)
    let amt := if allowZeroAll && reqAmt == 0 then avail else reqAmt
    0 < amt ∧ amt ≤ avail ∧ rRead.amt = amt ∧ wRd = s := by
  have hQBind : ∀ {α β}
      (q : LeanSVM.Verify.Query Percolator.Core.Impl.VaultSlot 9 α)
      (f : α → LeanSVM.Verify.Query Percolator.Core.Impl.VaultSlot 9 β) p,
      (q >>= f).run p = (q.run p >>= fun a => (f a).run p) :=
    fun _ _ _ => rfl
  have hQPure : ∀ {α} (a : α) p,
      (Pure.pure a : LeanSVM.Verify.Query Percolator.Core.Impl.VaultSlot 9 α).run p = Pure.pure a :=
    fun _ _ => rfl
  dsimp only [Percolator.Core.Impl.payoutHandler, Percolator.Core.Impl.checkOwnedMagicQuery,
    Percolator.Core.Impl.checkDexVaultAndMintQuery, Percolator.Core.Impl.readKey] at hRd
  simp only [hQBind, hQPure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.signer,
    LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.size,
    LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.arg, LeanSVM.Verify.Query.word,
    LeanSVM.Verify.Query.byte, LeanSVM.Verify.Query.Key.ptr, bind_assoc] at hRd
  have hWrSt : ∀ {a : AccountView} {b : Bool} {s0 s' : SvmState},
      AccountView.isWritable a s0 = .ok b s' → s' = s0 := by
    intro a b s0 s' hw
    unfold AccountView.isWritable at hw
    obtain ⟨_, _, hR0, hP⟩ := (bind_ok_iff ..).mp hw
    obtain ⟨_, rfl⟩ := (rawLoadU8_ok_iff ..).mp hR0
    exact (pure_ok_iff ..).mp hP |>.2
  obtain ⟨bSg, sSg, hSg, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hSgT, hRd⟩ := SvmPeel.bind_require_ok hRd
  have hAuthSg : s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧ sSg = s := by
    unfold AccountView.isSigner at hSg
    obtain ⟨b0, _, hR0, hP⟩ := (bind_ok_iff ..).mp hSg
    obtain ⟨rfl, rfl⟩ := (rawLoadU8_ok_iff ..).mp hR0
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hP
    exact ⟨by simpa using hSgT, rfl⟩
  rw [hAuthSg.2] at hRd
  iterate 4
    obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
    rw [hWrSt hEq] at hRd
    obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  iterate 2
    obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
    rw [((pubkeyEq_ok_iff ..).mp hEq).2] at hRd
    obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
    obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
    rw [((rawLoadU64_ok_iff ..).mp hEq).2] at hRd
    obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
    obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
    rw [((loadU32_ok_iff ..).mp hEq).2] at hRd
    obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((pubkeyEq_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((loadPubkeyAt_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨bAuth, _, hAuthP, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hAuthEqB, hAuthSt⟩ := (pubkeyEq_ok_iff ..).mp hAuthP
  rw [hAuthSt] at hRd
  obtain ⟨hAuthT, hRd⟩ := SvmPeel.bind_require_ok hRd
  have hAuthEq : accKey s auth = readPubkey s (subject.dataPtr + authOff) :=
    (of_decide_eq_true (hAuthEqB.symm.trans hAuthT)).symm
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((loadPubkeyAt_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((pubkeyEq_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨bV, _, hVP, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hVEqB, hVSt⟩ := (pubkeyEq_ok_iff ..).mp hVP
  rw [hVSt] at hRd
  obtain ⟨hVT, hRd⟩ := SvmPeel.bind_require_ok hRd
  have hVEq : accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) :=
    (of_decide_eq_true (hVEqB.symm.trans hVT)).symm
  iterate 3
    obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
    rw [((pubkeyEq_ok_iff ..).mp hEq).2] at hRd
    obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨reqAmt, _, hReq, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hReqEq, hReqSt⟩ := (loadU64_ok_iff ..).mp hReq
  rw [hReqSt] at hRd
  obtain ⟨avail, _, hAv, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hAvEq, hAvSt⟩ := (loadU64_ok_iff ..).mp hAv
  rw [hAvSt] at hRd
  obtain ⟨hPos, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨hLe, hRd⟩ := SvmPeel.bind_require_ok hRd
  subst hReqEq hAvEq
  iterate 2
    obtain ⟨_, _, hR1, hRd⟩ := (bind_ok_iff ..).mp hRd
    rw [((loadU64_ok_iff ..).mp hR1).2] at hRd
  iterate 2
    obtain ⟨_, _, hR2, hRd⟩ := (bind_ok_iff ..).mp hRd
    rw [((loadU8_ok_iff ..).mp hR2).2] at hRd
  obtain ⟨hReadEq, hRdSt⟩ := (pure_ok_iff ..).mp hRd
  exact ⟨hAuthSg.1, hAuthEq, hVEq, of_decide_eq_true hPos, of_decide_eq_true hLe,
    by rw [hReadEq], hRdSt⟩

private theorem payout_run_ok {authOff cashOff dexOff : UInt64} {allowZeroAll : Bool}
    {dex subject auth dest mint vault tok : AccountView}
    {ix : LeanSVM.ByteSlice} {prog : Ptr} {s t : SvmState}
    (h : (Percolator.Core.Impl.payoutHandler authOff cashOff dexOff allowZeroAll).run (pure 0)
      (LeanSVM.Verify.Query.Cursor.fixed (fun i => match i with
        | .dex => dex | .state => subject | .auth => auth | .tok => dest
        | .mint => mint | .vault => vault | .tokProg => tok) ix prog) s = .ok () t) :
    s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
    accKey s auth = readPubkey s (subject.dataPtr + authOff) ∧
    accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
    let reqAmt := s.readU64 (ix.ptr + 1)
    let avail := s.readU64 (subject.dataPtr + cashOff)
    let amt := if allowZeroAll && reqAmt == 0 then avail else reqAmt
    0 < amt ∧ amt ≤ avail ∧ SignedVaultTransfer dex vault mint dest tok amt t := by
  unfold LeanSVM.Verify.Query.CpiUpdate2.run at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨rRead, wRd, hRd, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hSg, hAuth, hV, hPos, hLe, hAmt, hRdSt⟩ := payout_read_ok hRd
  rw [hRdSt] at h
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  dsimp only [Percolator.Core.Impl.payoutHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil,
    LeanSVM.Writes.emit, LeanSVM.Verify.VerifiedCpiHandler.splAfter,
    LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.after,
    Percolator.Core.Impl.payoutSplCall] at h
  iterate 3
    obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  replace h := (LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.run_ok_iff ..).mp h |>.2
  dsimp only [LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.send] at h
  rw [hAmt] at h
  exact ⟨hSg, hAuth, hV, hPos, hLe, _, _, _, h⟩

theorem core_outflow_ops_exhaustive {input : Ptr} {s t : SvmState} :
    (∀ {w : TypedWorld} (_handlers : WaveHandlers w) {log : List StepRec} {c c' : AccountDb},
      TypedChainTrace w log c c' → w.Inv c →
      ∀ r ∈ log, w.splBal r.post < w.splBal r.pre →
        ∃ o : LiveOp, r.kind = .live o ∧
          (o.code = 7 ∨ o.code = 9 ∨ o.code = 12 ∨ o.code = 21 ∨ o.code = 25)) ∧
    (Core.dispatch input s = .ok () t →
      ∃ (o : LiveOp) (n : UInt64) (firstAcc : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
        parseIxOnly input s = .ok (n, firstAcc, ix, prog) s ∧
        s.readU8 ix.ptr = o.code ∧ o.handler input s = .ok () t ∧
        (o = .withdrawCollateral → CollateralSigner input s t) ∧ (o = .withdrawInsurance → InsuranceSigner input s t) ∧
        (o = .claimReward → RewardSigner input s t) ∧ (o = .withdrawBuffer → BufferSigner input s t)) := by
  refine ⟨fun {_} H {_ _ _} tr hi => typedChainTrace_no_unauthorized_outflow H tr hi, fun h => ?_⟩
  obtain ⟨o, n, firstAcc, ix, prog, st, hp, _, hop, hRun⟩ := dispatch_ok_exists_op h
  have hs := PureM.parseIxOnly input s _ st hp
  subst st
  have run (o' : LiveOp) (e : o = o') : o'.handler input s = .ok () t := e ▸ hRun
  refine ⟨o, n, firstAcc, ix, prog, hp, hop, hRun, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · exact withdraw_collateral_signer (run _ e)
  · have h : handleWithdrawInsurance input s = .ok () t := run _ e
    unfold handleWithdrawInsurance runVault7 Percolator.Core.Impl.withdrawInsuranceHandler at h
    obtain ⟨⟨dex, subject, auth, dest, mint, vault, tok, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
    obtain ⟨hSg, hAuth, hV, hPos, hLe, hXfer⟩ := payout_run_ok h
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hPos hLe hXfer
    exact ⟨dex, subject, auth, dest, mint, vault, tok, ix, prog, hp, hSg, hAuth, hV, hPos, hLe, hXfer⟩
  · have h : handleClaimReward input s = .ok () t := run _ e
    unfold handleClaimReward runReward7 Percolator.Core.Impl.claimRewardHandler at h
    obtain ⟨⟨dex, subject, auth, mint, vault, dest, tok, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
    dsimp only at h
    have hSlotEq :
        (fun i : Percolator.Core.Impl.VaultSlot => match i with
          | .dex => dex | .state => subject | .auth => auth | .mint => mint
          | .vault => vault | .tok => dest | .tokProg => tok) =
        (fun i : Percolator.Core.Impl.VaultSlot => match i with
          | .dex => dex | .state => subject | .auth => auth | .tok => dest
          | .mint => mint | .vault => vault | .tokProg => tok) := by
      funext i
      cases i
      all_goals rfl
    have hCur :
        ((LeanSVM.Verify.Query.Cursor.fixed (fun i : Percolator.Core.Impl.VaultSlot => match i with
            | .dex => dex | .state => subject | .auth => auth | .mint => mint
            | .vault => vault | .tok => dest | .tokProg => tok) ix prog) :
          LeanSVM.Verify.Query.Cursor Percolator.Core.Impl.VaultSlot) =
        (LeanSVM.Verify.Query.Cursor.fixed (fun i : Percolator.Core.Impl.VaultSlot => match i with
            | .dex => dex | .state => subject | .auth => auth | .tok => dest
            | .mint => mint | .vault => vault | .tokProg => tok) ix prog) :=
      congrArg (fun f => LeanSVM.Verify.Query.Cursor.fixed f ix prog) hSlotEq
    have h' : (Percolator.Core.Impl.payoutHandler Market.rewardRecipientOff Market.rewardAccruedOff
          Dex.totalRewardsOff true).run (pure 0)
        (LeanSVM.Verify.Query.Cursor.fixed (fun i : Percolator.Core.Impl.VaultSlot => match i with
            | .dex => dex | .state => subject | .auth => auth | .tok => dest
            | .mint => mint | .vault => vault | .tokProg => tok) ix prog) s = .ok () t :=
      (congrArg (fun cur => (Percolator.Core.Impl.payoutHandler Market.rewardRecipientOff
          Market.rewardAccruedOff Dex.totalRewardsOff true).run (pure 0) cur s) hCur).symm.trans h
    obtain ⟨hSg, hAuth, hV, hPos, hLe, hXfer⟩ := payout_run_ok h'
    simp only [Bool.true_and] at hPos hLe hXfer
    exact ⟨dex, subject, auth, dest, mint, vault, tok, ix, prog, hp, hSg, hAuth, hV, hPos, hLe, hXfer⟩
  · have h : handleWithdrawBuffer input s = .ok () t := run _ e
    unfold handleWithdrawBuffer runVault7 Percolator.Core.Impl.withdrawBufferHandler at h
    obtain ⟨⟨dex, subject, auth, dest, mint, vault, tok, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
    obtain ⟨hSg, hAuth, hV, hPos, hLe, hXfer⟩ := payout_run_ok h
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hPos hLe hXfer
    exact ⟨dex, subject, auth, dest, mint, vault, tok, ix, prog, hp, hSg, hAuth, hV, hPos, hLe, hXfer⟩

end Core

end Percolator.Verify.AbstractCompanionSuite
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCompanionSuite."
