import LeanSVM.Verify.UInt64ArithAuto
import Percolator.EwmaOracle
import Percolator.LimitMatcher
import Percolator.Oracles.Proofs.EwmaDslEq
import Percolator.Oracles.Proofs.EwmaCrankPlan
import Percolator.Oracles.Proofs.EwmaCrankProgram
import Percolator.Oracles.Proofs.EwmaLatch
import Percolator.Matchers.Proofs.LimitMatcherDslRefine
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec LeanSVM.Input LeanSVM.CPI LeanSVM.Math
open Percolator Percolator.LimitMatcher Percolator.EwmaOracle Percolator.OracleAdapter
open Percolator.Oracles.Audit
namespace Percolator.Verify.TypedEwmaAndOcoSpecs
private theorem zeroed {op : UInt64} {s s' : SvmState} (hNW : op.toNat + 80 < 2 ^ 64)
    (h : zeroWords op 0 (BookOff.orderStride >>> 3) s = .ok () s') :
    (∀ x : UInt64, op.toNat ≤ x.toNat → x.toNat < op.toNat + 80 → s'.mem x = 0) ∧
      s'.readU8 (op + OrdOff.active) = 0 ∧ s'.readU64 (op + OrdOff.remainingQty) = 0 := by
  have hz := (zeroWords_exact op 0 10 s s' (show op.toNat + 0 + 10 * 8 < 2 ^ 64 by omega) h).2.1
  change ∀ x : Ptr, op.toNat + 0 ≤ x.toNat → x.toNat < op.toNat + 80 → s'.mem x = 0 at hz
  have a : (op + OrdOff.active).toNat = op.toNat + 0 := u64_add_toNat_noWrap (show op.toNat + 0 < _ by omega)
  have r : (op + OrdOff.remainingQty).toNat = op.toNat + 32 := u64_add_toNat_noWrap (show _ + 32 < _ by omega)
  exact ⟨hz, hz _ (by omega) (by omega), readU64_of_mem_zero s' _ (by omega) fun x _ _ => hz x (by omega) (by omega)⟩
theorem limitMatcher_oco_cancel_clears_slot (input : Ptr) (s s' : SvmState)
    (h : handleCancelOrder input s = .ok () s') :
    ∃ (ctx owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slot : UInt64),
      Input.parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, owner, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ readPubkey s (keyPtr owner) =
        readPubkey s (dataPtr ctx + BookOff.owner) ∧ slot = (s.readU8 (ix.ptr + 1)).toUInt64 ∧
      slot < MAX_ORDERS ∧ ((orderPtrAt (dataPtr ctx) slot).toNat + 80 < 2 ^ 64 →
        let op := orderPtrAt (dataPtr ctx) slot
        (∀ x : UInt64, op.toNat ≤ x.toNat → x.toNat < op.toNat + 80 → s'.mem x = 0) ∧
        s'.readU8 (op + OrdOff.active) = 0 ∧ s'.readU64 (op + OrdOff.remainingQty) = 0) := by
  rw [Percolator.LimitMatcher.DslEq.handleCancelOrder_eq] at h
  unfold Percolator.LimitMatcher.Ref.handleCancelOrder at h
  svm_symexec h
  refine ⟨_, _, _, _, _, hparse, hreq_1, hreq_7, rfl, hreq_8, fun hNW => ?_⟩
  unfold clearOrderSlot at h
  svm_symexec +split h
  all_goals exact zeroed hNW hzero
theorem ite_bind_solana {α β : Type} (c : Prop) [Decidable c] (a b : SolanaM α) (f : α → SolanaM β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by
  split <;> rfl
/-- One accepted price decision, in a market with a price and open positions, moves the mark by at most
`allowed`. -/
def CrankStepBounded : Prop :=
  ∀ i o, i.state = STATE_LIVE ∨ i.state = STATE_SETTLING → i.mkt.empty = false → i.mkt.mark ≠ 0 →
    (crankPlan i).eval = .ok o →
    o.mark.toNat ≤ i.mkt.mark.toNat + EwmaCrank.allowedNat i ∧
      i.mkt.mark.toNat ≤ o.mark.toNat + EwmaCrank.allowedNat i

private theorem toward_near (mark target a : Nat) :
    EwmaCrank.toward mark target a ≤ mark + a ∧ mark ≤ EwmaCrank.toward mark target a + a := by
  unfold EwmaCrank.toward
  split <;> omega

private theorem crankStepBounded : CrankStepBounded := by
  intro i o state open_ priced accepted
  have promises := Percolator.Oracles.Proofs.EwmaCrankPlan.crankPromises
  have stepped : ∀ target, EwmaCrank.Steps i target o.mark →
      o.mark.toNat ≤ i.mkt.mark.toNat + EwmaCrank.allowedNat i ∧
        i.mkt.mark.toNat ≤ o.mark.toNat + EwmaCrank.allowedNat i := by
    intro target steps
    unfold EwmaCrank.Steps at steps
    rw [ite_eq_right (by simp [open_, priced])] at steps
    rw [steps]
    exact toward_near _ _ _
  rcases state with live | settling
  · by_cases usable : EwmaCrank.Usable i
    · exact stepped _ (promises.usable i o live usable accepted).2.2.2
    · have down : EwmaCrank.FeedDown i := ⟨live, usable⟩
      obtain ⟨set_, unset, up, dn⟩ := promises.drift i o down accepted
      have near : EwmaCrank.nudge i ≤ EwmaCrank.allowedNat i := Nat.min_le_left _ _
      rcases UInt64.lt_or_lt_of_ne unset with below | above
      · rw [dn below]
        omega
      · rw [up above]
        omega
  · exact stepped _ (promises.settling i o settling accepted).1

/-- **The crank of the oracle: what it did, and how far the price can move.** -/
theorem ewmaOracle_crank_price_clamp_and_horizon :
    EwmaCrankProgram.CrankProgram ∧ CrankStepBounded :=
  ⟨Percolator.Oracles.Proofs.EwmaCrankProgram.crankProgram, crankStepBounded⟩

/-- An empty live market rejects a missing or wide quote before the Core CPI. -/
theorem empty_crank_candidate_rejects (i : CrankIn) (live : i.state = STATE_LIVE)
    (bad : ¬ EwmaCrank.Usable i) (empty : i.mkt.empty = true) (o : CrankOut) :
    (crankPlan i).eval ≠ .ok o := by
  intro accepted
  have h := (Percolator.Oracles.Proofs.EwmaCrankPlan.crankPromises.noRepeat i o ⟨live, bad⟩ accepted).1
  rw [empty] at h
  cases h

theorem ewmaOracle_init_pins_authorities (input : Ptr) (s s' : SvmState)
    (h : handleInitEwmaOracle input s = .ok () s') :
    ∃ (cfg ewo perc mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : UInt64) (mode : UInt8) (s1 : SvmState),
      (∃ n, Input.parseIxOnly input s = .ok (n, cfg, ix, progId) s) ∧ AccountView.nextCursor cfg s = .ok ewo s ∧
      AccountView.nextCursor ewo s = .ok perc s ∧ AccountView.nextCursor perc s = .ok mkt s ∧
      s.readU8 (cfg + ABI.accIsSignerOffset) ≠ 0 ∧ s.readU8 (cfg + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey s (ownerPtr cfg) = readPubkey s progId ∧
      s.readU64 (cfg + ABI.accDataLenOffset) = EwoOff.size ∧ s.readU32 (dataPtr cfg + EwoOff.magic) = 0 ∧
      s.readU8 (perc + ABI.accIsExecutableOffset) ≠ 0 ∧ readPubkey s (keyPtr perc) ≠ readPubkey s progId ∧
      mode = s.readU8 (ix.ptr + 2) ∧ verifyEwoPda cfg ewo (s.readU8 (ix.ptr + 1)) progId s = .ok () s1 ∧
      readPubkey s1 (ownerPtr mkt) = readPubkey s1 (keyPtr perc) ∧
      s1.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s1.readU32 (dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
      s1.readU8 (dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
      readPubkey s1 (dataPtr mkt + MktOff.oracleAuth) =
        readPubkey s1 (keyPtr ewo) ∧ (mode == MODE_AFTER_HOURS || mode == MODE_TERMINAL) = true := by
  rw [handleInitEwmaOracle_eq_ref] at h
  unfold initRef at h
  svm_symexec h
  obtain ⟨_, s1, hV, h⟩ := step_bind h
  svm_symexec h
  exact ⟨_, _, _, _, _, _, _, s1, ⟨_, hparse⟩, hcursor, hcursor_1, hcursor_2,
    hreq_3, hreq_4, hreq_5, hreq_8, hreq_9, hreq_10, hreq_11, rfl, hV, hreq_14,
    hreq_15, hreq_16, hreq_17, hreq_18, by simpa using hreq_21⟩
/-- **A settle price is final**: no history of the program changes it or returns to live. -/
theorem ewmaOracle_terminal_monotonic : EwmaLatch.SettlePriceIsFinal :=
  Percolator.Oracles.Proofs.EwmaLatch.settlePriceIsFinal

theorem limitMatcher_oco_fill_cancels_sibling (d oPtr : UInt64) (qOff slot cur : UInt64) (s s' : SvmState) (b : Bool)
    (hAct : s.readU8 (orderPtrAt d slot + OrdOff.active) = 0)
    (h : tryFillOrderSlot d oPtr qOff slot cur s = .ok b s') : b = false ∧ s' = s := by
  unfold tryFillOrderSlot at h
  svm_symexec h
  exact ⟨hret, hpost⟩

/-- With no band width left the clamp keeps a mark that is already at the edge. -/
private def bandHi (lastLive d : UInt64) : UInt64 :=
  if d ≤ MAX_PRICE && lastLive ≤ MAX_PRICE - d then lastLive + d else MAX_PRICE

private def bandLo (lastLive d : UInt64) : UInt64 :=
  if lastLive > d && lastLive - d > BPS_DEN then lastLive - d else BPS_DEN

private theorem clamp_eq (mark cand lastLive d : UInt64) (up : Bool) :
    clampToBand mark cand lastLive d up =
      if up then (if mark ≥ bandHi lastLive d then mark
        else if cand ≤ bandHi lastLive d then cand else bandHi lastLive d)
      else (if mark ≤ bandLo lastLive d then mark
        else if cand ≥ bandLo lastLive d then cand else bandLo lastLive d) := by
  unfold clampToBand bandHi bandLo
  rfl

/-- **The after-hours band holds.** A mark inside the band around the last live price stays inside
it when it is clamped. -/
theorem clampAfterHoursBandU64_within_band {mark cand lastLive d : UInt64} {up : Bool}
    (lo : (if lastLive > d && lastLive - d > BPS_DEN then lastLive - d else BPS_DEN) ≤ mark)
    (hi : mark ≤ (if d ≤ MAX_PRICE && lastLive ≤ MAX_PRICE - d then lastLive + d else MAX_PRICE))
    (upward : up = true → mark ≤ cand) (downward : up = false → cand ≤ mark) :
    (if lastLive > d && lastLive - d > BPS_DEN then lastLive - d else BPS_DEN) ≤
        clampToBand mark cand lastLive d up ∧
      clampToBand mark cand lastLive d up ≤
        (if d ≤ MAX_PRICE && lastLive ≤ MAX_PRICE - d then lastLive + d else MAX_PRICE) := by
  change bandLo lastLive d ≤ mark at lo
  change mark ≤ bandHi lastLive d at hi
  change bandLo lastLive d ≤ _ ∧ _ ≤ bandHi lastLive d
  rw [clamp_eq]
  generalize bandLo lastLive d = l at lo ⊢
  generalize bandHi lastLive d = h at hi ⊢
  simp only [UInt64.le_iff_toNat_le, ge_iff_le] at *
  cases up
  · have dn := downward rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · omega
    · split <;> omega
  · have u := upward rfl
    simp only [↓reduceIte]
    split
    · omega
    · split <;> omega

/-- A mark at the edge of the band, pushed further out, stays where it is; the crank then refuses
(`EwmaCrank.FeedDownNeverRepeatsThePrice`). -/
theorem clampAfterHoursBandU64_edge_stalls {mark cand lastLive d : UInt64} {up : Bool}
    (edge : (up = true ∧
        (if d ≤ MAX_PRICE && lastLive ≤ MAX_PRICE - d then lastLive + d else MAX_PRICE) ≤ mark) ∨
      (up = false ∧ mark ≤ (if lastLive > d && lastLive - d > BPS_DEN then lastLive - d else BPS_DEN))) :
    clampToBand mark cand lastLive d up = mark := by
  change (up = true ∧ bandHi lastLive d ≤ mark) ∨ (up = false ∧ mark ≤ bandLo lastLive d) at edge
  rw [clamp_eq]
  rcases edge with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · simp [h]
  · simp [h]

/-- The band never lengthens a step. -/
theorem clampAfterHoursBandU64_step_le (mark cand lastLive d : UInt64) (up : Bool)
    (upward : up = true → mark ≤ cand) (downward : up = false → cand ≤ mark) :
    (up = true → mark ≤ clampToBand mark cand lastLive d up ∧ clampToBand mark cand lastLive d up ≤ cand) ∧
    (up = false → cand ≤ clampToBand mark cand lastLive d up ∧ clampToBand mark cand lastLive d up ≤ mark) := by
  rw [clamp_eq]
  generalize bandLo lastLive d = l
  generalize bandHi lastLive d = h
  cases up
  · refine ⟨fun e => (by cases e), fun _ => ?_⟩
    have dn := downward rfl
    simp only [UInt64.le_iff_toNat_le, ge_iff_le, Bool.false_eq_true, ↓reduceIte] at dn ⊢
    split
    · omega
    · split <;> omega
  · refine ⟨fun _ => ?_, fun e => (by cases e)⟩
    have u := upward rfl
    simp only [UInt64.le_iff_toNat_le, ge_iff_le, ↓reduceIte] at u ⊢
    split
    · omega
    · split <;> omega

end Percolator.Verify.TypedEwmaAndOcoSpecs
