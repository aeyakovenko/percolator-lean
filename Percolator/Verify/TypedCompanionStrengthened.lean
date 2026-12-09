import Percolator.Verify.TypedEwmaAndOcoSpecs
import Percolator.Verify.TypedOracleAmmSpecs
import Percolator.Verify.TypedMatcherSpecs
import Percolator.Verify.TypedCompanionFixes
import Percolator.Verify.TypedCompanionSuite
import LeanSVM.Verify.FrameAuto
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedCompanionStrengthened

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open LeanSVM.CPI LeanSVM.Math Percolator

private theorem nextIndex (i k : UInt64) (h : i < k) : (i + 1).toNat = i.toNat + 1 := by
  have := UInt64.lt_iff_toNat_lt.mp h
  have := k.toNat_lt
  exact MathAuto.toNat_add_eq (show i.toNat + 1 < 2 ^ 64 by omega)

private theorem minWord (a b : UInt64) : (if a < b then a else b).toNat = min a.toNat b.toNat := by
  split <;> simp_all [UInt64.lt_iff_toNat_lt, Nat.min_def] <;> omega

section Limit
open LimitMatcher

private def OrderBytes (d x : Ptr) : Prop :=
  d.toNat + 256 ≤ x.toNat ∧ x.toNat < d.toNat + 896

private theorem orderAddr {d j : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS) :
    (orderPtrAt d j).toNat = d.toNat + 256 + j.toNat * 80 ∧ j.toNat < 8 := by
  have h := UInt64.lt_iff_toNat_lt.mp hj
  change j.toNat < 8 at h
  unfold orderPtrAt BookOff.ordersBase BookOff.orderStride
  simp only [UInt64.toNat_add, UInt64.toNat_mul, show (256 : UInt64).toNat = 256 from rfl,
    show (80 : UInt64).toNat = 80 from rfl]
  omega

private theorem orderIn {d j off w : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS)
    (ho : off.toNat + w.toNat ≤ 80) (hw : 0 < w.toNat) :
    (orderPtrAt d j + off).toNat + w.toNat ≤ 2 ^ 64 ∧
      ∀ x, inSpan (orderPtrAt d j + off) w x → OrderBytes d x := by
  obtain ⟨a, n⟩ := orderAddr hd hj
  have e : (orderPtrAt d j + off).toNat = d.toNat + 256 + j.toNat * 80 + off.toNat := by
    rw [UInt64.toNat_add, a, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, fun x hx => ?_⟩
  unfold inSpan at hx
  unfold OrderBytes
  omega

private theorem orderByte {d j off : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS)
    (ho : off.toNat < 80) (v : UInt8) : WritesWithin (OrderBytes d) (storeU8 (orderPtrAt d j) off v) :=
  (WritesWithin.storeU8 _ _ v).weaken (orderIn hd hj (w := 1) ho (by decide)).2

private theorem orderWord {d j off : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS)
    (ho : off.toNat + 8 ≤ 80) (v : UInt64) : WritesWithin (OrderBytes d) (storeU64 (orderPtrAt d j) off v) :=
  have o := orderIn hd hj (w := 8) ho (by decide)
  (WritesWithin.storeU64 _ _ v o.1).weaken o.2

private theorem guardFrame {m : SolanaM Unit} {R : UInt64 → Prop} {c : Bool} {e : UInt64}
    (h : c = true → WritesWithin R m) : WritesWithin R (SolanaM.require c e >>= fun _ => m) :=
  fun s _ t run => h (bind_require_ok run).1 s () t (bind_require_ok run).2

private theorem readFrame {α : Type} {R : UInt64 → Prop} {m : SolanaM α} [SvmPeel.PureOp m] :
    WritesWithin R m :=
  WritesWithin.of_pureM_any _ (SvmPeel.PureOp.pureM (m := m))

/-- Peel reads, guards and branches of an order-book write sequence into `OrderBytes` frames. -/
local macro "orderFrame " hd:term:max ext:tactic : tactic => `(tactic| (
  repeat' first
    | ($ext:tactic)
    | with_reducible exact WritesWithin.pure _ _
    | (with_reducible apply WritesWithin.ite) <;> intro _
    | (with_reducible apply guardFrame) <;> intro _
    | with_reducible apply WritesWithin.seqRight (orderByte $hd ?_ ?_ _)
    | with_reducible apply WritesWithin.seqRight (orderWord $hd ?_ ?_ _)
    | with_reducible apply orderByte $hd ?_ ?_ _
    | with_reducible apply orderWord $hd ?_ ?_ _
    | (with_reducible apply WritesWithin.bind readFrame) <;> intro _
  all_goals first | decide | assumption | simp_all))

private theorem clearSlotFrame {d j : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64)
    (hj : j < MAX_ORDERS) : WritesWithin (OrderBytes d) (clearOrderSlot d j) := by
  obtain ⟨a, n⟩ := orderAddr hd hj
  have zero : WritesWithin (OrderBytes d) (zeroWords (orderPtrAt d j) 0 10) := by
    have nw : (orderPtrAt d j + 0).toNat + (10 : UInt64).toNat * 8 ≤ 2 ^ 64 := by
      rw [UInt64.add_zero]
      change _ + 80 ≤ _
      omega
    refine (WritesWithin.zeroWords _ _ _ nw (by decide)).weaken fun x hx => ?_
    unfold inSpanNat at hx
    rw [UInt64.add_zero, a] at hx
    change _ ∧ x.toNat < _ + 80 at hx
    unfold OrderBytes
    omega
  unfold clearOrderSlot
  orderFrame hd (first | with_reducible exact zero | with_reducible apply WritesWithin.seqRight _ zero)

private theorem clearAllFrame {d : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (i : UInt64) :
    WritesWithin (OrderBytes d) (clearAllOrdersLoop d i) := by
  rw [clearAllOrdersLoop]
  refine WritesWithin.dite _ (fun hi => WritesWithin.seqRight (clearSlotFrame hd hi) (clearAllFrame hd (i + 1)))
    fun _ => WritesWithin.pure _ _
termination_by 8 - i.toNat
decreasing_by
  have h := UInt64.lt_iff_toNat_lt.mp hi
  change i.toNat < 8 at h
  rw [nextIndex i MAX_ORDERS hi]
  omega

/-- The three owner operations share the same authentication and preserve all three
    pinned book keys as well as the owner key in the account header. -/
theorem limitMatcher_place_and_cancel_require_owner_signer
    {input : Ptr} {s t : SvmState} {ctx owner : AccountView} {ix : LeanSVM.ByteSlice}
    {prog : Ptr} (parsed : parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, owner, ix, prog) s)
    (hd : ctx.dataPtr.toNat + 896 ≤ 2 ^ 64)
    (run : handlePlaceOrder input s = .ok () t ∨ handleCancelOrder input s = .ok () t ∨
      handleCancelAll input s = .ok () t) :
    s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
    readPubkey s owner.keyPtr = readPubkey s (ctx.dataPtr + BookOff.owner) ∧
    (∀ x, x.toNat < ctx.dataPtr.toNat + 256 → t.mem x = s.mem x) ∧
    readPubkey t (ctx.dataPtr + BookOff.owner) = readPubkey s (ctx.dataPtr + BookOff.owner) ∧
    readPubkey t (ctx.dataPtr + BookOff.percolatorProg) = readPubkey s (ctx.dataPtr + BookOff.percolatorProg) ∧
    readPubkey t (ctx.dataPtr + BookOff.dex) = readPubkey s (ctx.dataPtr + BookOff.dex) := by
  suffices out : s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s owner.keyPtr = readPubkey s (ctx.dataPtr + BookOff.owner) ∧
      memEqOutside t.mem s.mem (OrderBytes ctx.dataPtr) by
    have key (off : Ptr) (ho : off.toNat + 32 ≤ 256) :
        readPubkey t (ctx.dataPtr + off) = readPubkey s (ctx.dataPtr + off) := by
      have hn := u64_add_toNat_noWrap (a := ctx.dataPtr) (b := off) (by omega)
      refine readPubkey_eq_of_mem_eq_outside (by omega) out.2.2 fun x hx h => ?_
      unfold inSpan at hx
      change _ ∧ x.toNat < _ + 32 at hx
      unfold OrderBytes at h
      omega
    exact ⟨out.1, out.2.1, fun x hx => out.2.2 x (fun h => absurd h.1 (Nat.not_le.mpr hx)),
      key _ (by decide), key _ (by decide), key _ (by decide)⟩
  rcases run with h | h | h
  all_goals
    first | unfold handlePlaceOrder at h | unfold handleCancelOrder at h | unfold handleCancelAll at h
    svm_symexec h
    rw [parsed] at hparse
    obtain ⟨⟩ := hparse
    refine ⟨by assumption, by assumption, ?_⟩
  · refine (?_ : WritesWithin (OrderBytes ctx.dataPtr) _) s () t h
    clear h
    dsimp only
    orderFrame hd (with_reducible apply WritesWithin.seqRight (clearSlotFrame hd ?_))
  · exact clearSlotFrame hd hreq_7 s () t h
  · exact clearAllFrame hd 0 s () t h

end Limit

private theorem svmBindAssoc {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β)
    (g : β → SolanaM γ) : ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  funext s
  change SolanaM.bind (SolanaM.bind m f) g s = SolanaM.bind m (fun a => SolanaM.bind (f a) g) s
  unfold SolanaM.bind
  cases m s <;> rfl

private theorem iteBind {α β : Type} (c : Prop) [Decidable c] (a b : SolanaM α)
    (f : α → SolanaM β) : ((if c then a else b) >>= f) =
      (if c then a >>= f else b >>= f) := by
  split <;> rfl

private theorem conditionalMapBind {α β γ : Type} (c : Prop) [Decidable c]
    (m : SolanaM α) (g : α → β) (b : β) (f : β → SolanaM γ) :
    ((if c then m >>= fun x => pure (g x) else pure b) >>= f) =
      (if c then m >>= fun x => pure (g x) >>= f else pure b >>= f) := by
  split <;> first | rw [svmBindAssoc] | rfl

section Ewma
open EwmaOracle OracleAdapter

/-- The two divisions and two clamps used in the after-hours crank. -/
def ewmaAfterHoursPrice (mark last now move maxStep premium decay horizon : UInt64) :
    SolanaM UInt64 := do
  let up := premium > PREM_ZERO
  let mag := if up then premium - PREM_ZERO else PREM_ZERO - premium
  let capped := if mag < move * 100 then mag else move * 100
  let elapsed := if now > last then now - last else 0
  let dt := if elapsed < decay then elapsed else decay
  let step ← mulDiv64 mark capped POS_SCALE
  let raw ← mulDiv64 step dt horizon
  let nudge := if raw < maxStep then raw else maxStep
  if up then
    return if mark + nudge ≤ MAX_PRICE then mark + nudge else MAX_PRICE
  else
    return if mark > nudge + BPS_DEN then mark - nudge else BPS_DEN

theorem ewmaAfterHoursPrice_exact {mark last now move maxStep premium decay horizon price : UInt64}
    {s t : SvmState} (room : 16 ≤ s.stackSp.toNat)
    (h : ewmaAfterHoursPrice mark last now move maxStep premium decay horizon s = .ok price t) :
    let mag := if premium > PREM_ZERO then premium - PREM_ZERO else PREM_ZERO - premium
    let step := mark.toNat * min mag.toNat (move * 100).toNat / POS_SCALE.toNat
    let raw := step * min (now.toNat - last.toNat) decay.toNat / horizon.toNat
    let nudge := UInt64.ofNat (min raw maxStep.toNat)
    0 < horizon.toNat ∧ price =
      if premium > PREM_ZERO then
        if mark + nudge ≤ MAX_PRICE then mark + nudge else MAX_PRICE
      else if mark > nudge + BPS_DEN then mark - nudge else BPS_DEN := by
  unfold ewmaAfterHoursPrice at h
  svm_symexec +split h
  all_goals
    have el : (if now > last then now - last else 0).toNat = now.toNat - last.toNat := by
      split <;> u64_arith
    simp only [minWord, el] at hmulDiv_2 hmulDiv_2_1
    refine ⟨hmulDiv_1_1, ?_⟩
    rw [← hmulDiv_2, ← hmulDiv_2_1, ← minWord raw maxStep, UInt64.ofNat_toNat, hret]
    simp only [hc, ↓reduceIte]

/-- The CPI builder writes the selected price at byte 1 of the 18-byte
    UpdateOracle payload and successfully invokes the signed CPI. -/
theorem ewmaOracle_updateOracle_cpi_builder
    {cfg mkt pda prog : AccountView} {price : UInt64} {bump : UInt8} {s t : SvmState}
    (h : cpiUpdateOracle cfg mkt pda prog price bump s = .ok () t) :
    ∃ buf allocated afterOpcode afterPrice beforeInstruction afterInstruction signers ready,
      stackAlloc 280 s = .ok buf allocated ∧
      storeU8 (buf + 184) 0 IxOp.updateOracle allocated = .ok () afterOpcode ∧
      storeU64 (buf + 184) 1 price afterOpcode = .ok () afterPrice ∧
      writeInstruction buf prog.keyPtr (buf + 40) 2 (buf + 184) 18 beforeInstruction =
        .ok () afterInstruction ∧
      writeEwoPdaSeeds (buf + 208) cfg.keyPtr bump afterInstruction = .ok signers ready ∧
      sysInvokeSignedC buf (buf + 72) 2 signers 1 ready = .ok 0 t ∧
      t.cpiTrace = ready.cpiTrace ++
        [decodeCpiInvocation ready.mem buf (buf + 72) 2 signers 1 ready.callerProgramId ready.txDataAllocated] := by
  unfold cpiUpdateOracle at h
  obtain ⟨buf, allocated, hAlloc, h⟩ := step_bind h
  obtain ⟨_, afterOpcode, hOp, h⟩ := step_bind h
  obtain ⟨_, afterPrice, hPrice, h⟩ := step_bind h
  iterate 5 obtain ⟨_, _, _, h⟩ := step_bind h
  obtain ⟨_, beforeInstruction, _, h⟩ := step_bind h
  obtain ⟨_, afterInstruction, hIx, h⟩ := step_bind h
  obtain ⟨signers, ready, hSeeds, h⟩ := step_bind h
  obtain ⟨rc, post, hInvoke, h⟩ := step_bind h
  obtain ⟨hr, rfl⟩ := (require_ok_iff ..).mp h
  obtain rfl := beq_iff_eq.mp hr
  exact ⟨buf, allocated, afterOpcode, afterPrice, beforeInstruction, afterInstruction, signers, ready,
    hAlloc, hOp, hPrice, hIx, hSeeds, hInvoke, (sysInvokeSignedC_cpiTrace_spec _ _ _ _ _ _ _ _ hInvoke).1 rfl⟩

def CrankReturn (cfg mkt pda prog : AccountView) (next curSlot : UInt64)
    (bump : UInt8) (t : SvmState) : Prop :=
  ∃ beforeCpi afterCpi afterPrice afterSlot,
    cpiUpdateOracle cfg mkt pda prog next bump beforeCpi = .ok () afterCpi ∧
    storeU64 cfg.dataPtr EwoOff.ewmaPrice next afterCpi = .ok () afterPrice ∧
    storeU64 cfg.dataPtr EwoOff.lastCrankSlot curSlot afterPrice = .ok () afterSlot ∧
    (t = afterSlot ∨ storeU8 cfg.dataPtr EwoOff.state STATE_TERMINATED afterSlot = .ok () t)

def LiveCrankPrice (d m mark last now move maxStep rawP : UInt64)
    (empty confOk : Bool) (ready : SvmState) (next : UInt64) : Prop :=
  let prem := ready.readU64 (m + MktOff.premiumEwma)
  if rawP > 0 && confOk then
    next = computeSettleStepU64 mark (if rawP < BPS_DEN then BPS_DEN else rawP) maxStep empty
  else if empty then next = mark
  else if prem == 0 || prem == PREM_ZERO then next = mark
  else ∃ after, ewmaAfterHoursPrice mark last now move maxStep prem
    (ready.readU64 (d + EwoOff.decaySlots)) (ready.readU64 (d + EwoOff.markHorizonSlots))
    ready = .ok next after

/-- The compiled crank passes the computed step to the Core CPI builder and persists that
    price. The fallback reads the two time parameters from the config at the fallback. -/
theorem ewmaOracle_crank_binds_horizon_and_cpi_price
    {input : Ptr} {s t : SvmState} (h : EwmaOracle.handleCrank input s = .ok () t) :
    ∃ (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (mkt live pda prog : AccountView) (now : UInt64) (ts : UInt64)
      (clockState boundState : SvmState) (maxStep next : UInt64),
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok live s ∧
      AccountView.nextCursor live s = .ok pda s ∧
      AccountView.nextCursor pda s = .ok prog s ∧
      getClockSlotAndTs s = .ok (now, ts) clockState ∧
      let d := cfg.dataPtr
      let m := AccountView.dataPtr mkt
      let mark := clockState.readU64 (m + MktOff.markPrice)
      let last := clockState.readU64 (m + MktOff.lastOracleSlot)
      let move := clockState.readU64 (m + MktOff.maxMoveBps)
      let empty := clockState.readU64 (m + MktOff.oiLong) == 0 &&
        clockState.readU64 (m + MktOff.oiShort) == 0 &&
        clockState.readU64 (m + MktOff.rawBasisLong) == 0 &&
        clockState.readU64 (m + MktOff.rawBasisShort) == 0
      mulDiv64 mark (if now == last + 1 && move > 1 then move >>> 1 else move)
        BPS_DEN clockState = .ok maxStep boundState ∧
      CrankReturn cfg mkt pda prog next now (boundState.readU8 (d + EwoOff.pdaBump)) t ∧
      (if s.readU8 (d + EwoOff.state) == STATE_SETTLING then
        next = computeSettleStepU64 mark (boundState.readU64 (d + EwoOff.settledPrice)) maxStep empty
      else
        ∃ rawP rawC feedState ready confOk,
          parseOracleFeed live (d + EwoOff.liveFeed) (d + EwoOff.liveFeedOwner) (d + EwoOff.liveFeedId)
            (boundState.readU8 (d + EwoOff.feedKind))
            ((boundState.readU8 (d + EwoOff.flags) &&& FLAG_PIN_LIVE_FID) != 0)
            true (boundState.readU64 (d + EwoOff.maxFeedAge)) now ts boundState =
              .ok (rawP, rawC) feedState ∧
          (rawP > 0 || !empty) = true ∧
          (if rawP > 0 then do
            let maxC ← mulDiv64 rawP (boundState.readU64 (d + EwoOff.maxConfBps)) BPS_DEN
            return decide (rawC ≤ maxC)
          else pure false : SolanaM Bool) feedState = .ok confOk ready ∧
          LiveCrankPrice d m mark last now move maxStep rawP empty confOk ready next) := by
  unfold EwmaOracle.handleCrank at h
  obtain ⟨⟨n, cfg, ix, progId⟩, hparse, h⟩ := step_parseIxOnly h
  svm_symexec h
  obtain ⟨⟨now, ts⟩, clockState, hc, h⟩ := step_bind h
  svm_symexec h 7
  obtain ⟨maxStep, boundState, hb, h⟩ := step_bind h
  svm_symexec h
  have finish {st : SvmState} {next : UInt64} (h : (cpiUpdateOracle cfg mkt ewoPda percProg next
      (boundState.readU8 (cfg.dataPtr + EwoOff.pdaBump)) >>= fun _ =>
      storeU64 cfg.dataPtr EwoOff.ewmaPrice next >>= fun _ =>
      storeU64 cfg.dataPtr EwoOff.lastCrankSlot now) st = .ok () t) :
      CrankReturn cfg mkt ewoPda percProg next now (boundState.readU8 (cfg.dataPtr + EwoOff.pdaBump)) t := by
    obtain ⟨_, s1, h1, h⟩ := step_bind h
    obtain ⟨_, s2, h2, h⟩ := step_bind h
    exact ⟨st, s1, s2, t, h1, h2, h, Or.inl rfl⟩
  refine ⟨n, cfg, ix, progId, mkt, liveFeed, ewoPda, percProg, now, ts, clockState, boundState, maxStep, ?_⟩
  by_cases hs : (s.readU8 (cfg.dataPtr + EwoOff.state) == STATE_SETTLING) = true
  · rw [ite_eq_left hs] at h
    svm_symexec h
    obtain ⟨_, s1, h1, h⟩ := step_bind h
    obtain ⟨_, s2, h2, h⟩ := step_bind h
    obtain ⟨_, s3, h3, h⟩ := step_bind h
    refine ⟨_, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hc, hb, ⟨_, s1, s2, s3, h1, h2, h3, ?_⟩, ?_⟩
    · rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inr h
      · exact Or.inl ((pure_ok_iff ..).mp h).2
    · simp only [hs, ↓reduceIte]
  · rw [ite_eq_right hs] at h
    svm_symexec h
    obtain ⟨⟨rawP, rawC⟩, feedState, hf, h⟩ := step_bind h
    dsimp only at h
    obtain ⟨hDead, h⟩ := step_require h
    rw [← conditionalMapBind] at h
    obtain ⟨confOk, ready, hConf, h⟩ := step_bind h
    suffices ∃ next, CrankReturn cfg mkt ewoPda percProg next now
        (boundState.readU8 (cfg.dataPtr + EwoOff.pdaBump)) t ∧ LiveCrankPrice cfg.dataPtr (AccountView.dataPtr mkt)
        _ _ now _ maxStep rawP _ confOk ready next by
      obtain ⟨next, ret, price⟩ := this
      exact ⟨next, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hc, hb, ret, by
        rw [ite_eq_right hs]
        exact ⟨rawP, rawC, feedState, ready, confOk, hf, hDead, hConf, price⟩⟩
    unfold LiveCrankPrice
    split at h <;> rename_i live
    · simp only [live, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true] at h ⊢
      exact ⟨_, finish (step_pure h), rfl⟩
    rw [Bool.not_eq_true] at live
    split at h <;> rename_i he
    · simp only [live, he, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true] at h ⊢
      exact ⟨_, finish (step_pure h), rfl⟩
    rw [Bool.not_eq_true] at he
    simp only [live, he, ↓reduceIte, Bool.not_false, Bool.and_self, Bool.false_eq_true] at h ⊢
    have h := step_loadU64 h
    split at h <;> rename_i hz
    · simpa using (step_require (step_pure h)).1
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    svm_symexec h 2
    obtain ⟨first, intermediate, hFirst, h⟩ := step_bind h
    obtain ⟨raw, after, hRaw, h⟩ := step_bind h
    rw [← iteBind] at h
    obtain ⟨next, nextState, hNext, h⟩ := step_bind h
    refine ⟨next, finish (step_require h).2, nextState, ?_⟩
    unfold ewmaAfterHoursPrice
    exact (bind_ok_iff ..).mpr ⟨first, intermediate, hFirst, (bind_ok_iff ..).mpr ⟨raw, after, hRaw, hNext⟩⟩

end Ewma

private theorem mulSmall {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat :=
  (UInt64.toNat_mul a b).trans (Nat.mod_eq_of_lt h)

private theorem minGt (a b : UInt64) : (if a > b then b else a).toNat = min a.toNat b.toNat :=
  (minWord b a).trans (Nat.min_comm _ _)

private theorem subOrOne (m d : UInt64) : (if m > d then m - d else 1).toNat = max 1 (m.toNat - d.toNat) := by
  split <;> rename_i hc
  · have := UInt64.lt_iff_toNat_lt.mp hc
    rw [MathAuto.toNat_sub_eq (by omega)]
    omega
  · have : ¬ d.toNat < m.toNat := fun h => hc (UInt64.lt_iff_toNat_lt.mpr h)
    change 1 = _
    omega

section Matcher
open Matcher

/-- The runtime spread for an offer, before adding the impact term. -/
def matcherLegSpread (mode side : UInt8) (buy sell : UInt64) : UInt64 :=
  if offerIsBuying mode side then buy else sell

/-- The exact price written by an accepted leg, with unsigned flooring as in the program. -/
def matcherLegPrice (mode side : UInt8) (requested mark maxMove maxFill impact buy sell : UInt64) :
    Nat :=
  let qty := (cappedFill requested maxFill).toNat
  let rawBps := (matcherLegSpread mode side buy sell).toNat + qty * impact.toNat / POS_SCALE.toNat
  let delta := mark.toNat * min rawBps maxMove.toNat / BPS_DEN.toNat
  if offerIsBuying mode side then mark.toNat + delta else max 1 (mark.toNat - delta)

def ExactLeg (s t : SvmState) (d ix j nAllowed maxFill buy sell : UInt64) : Prop :=
  let o := ix + 32 + j * 48
  let mid := s.readU64 (o + 8)
  let qty := s.readU64 (o + 16)
  let mark := s.readU64 (o + 32)
  let move := s.readU64 (o + 40)
  let impact := s.readU64 (d + PropOff.impactBps)
  checkMarketAllowedLoop d mid 0 nAllowed s = .ok () s ∧
  (∃ a, a < nAllowed ∧ mid = s.readU64 (d + (PropOff.allowedMarkets + a * 8))) ∧
  (t.readU64 (d + (PropOff.quotesBase + j * 16))).toNat =
    matcherLegPrice (s.readU8 (o + 0)) (s.readU8 (o + 1)) qty mark move maxFill impact buy sell

/-- The allowlist loop is read-only, and it succeeds on any state agreeing on the allowlist. -/
private theorem allowedLoop {d mid i count : UInt64} {s t u : SvmState}
    (hw : ∀ j, j < count → s.readU64 (d + (PropOff.allowedMarkets + j * 8)) =
      u.readU64 (d + (PropOff.allowedMarkets + j * 8)))
    (h : checkMarketAllowedLoop d mid i count s = .ok () t) :
    t = s ∧ checkMarketAllowedLoop d mid i count u = .ok () u ∧
      ∃ a, a < count ∧ mid = u.readU64 (d + (PropOff.allowedMarkets + a * 8)) := by
  rw [checkMarketAllowedLoop] at h
  by_cases hi : i < count
  · rw [dite_eq_left hi] at h
    replace h := step_loadU64 h
    rw [hw i hi] at h
    have run : checkMarketAllowedLoop d mid i count u = (if (u.readU64 (d + (PropOff.allowedMarkets + i * 8)) ==
        mid) = true then pure () else checkMarketAllowedLoop d mid (i + 1) count) u := by
      rw [checkMarketAllowedLoop, dite_eq_left hi]
      rfl
    rw [run]
    by_cases he : (u.readU64 (d + (PropOff.allowedMarkets + i * 8)) == mid) = true
    · rw [ite_eq_left he] at h ⊢
      exact ⟨((pure_ok_iff ..).mp h).2, rfl, i, hi, (beq_iff_eq.mp he).symm⟩
    · rw [ite_eq_right he] at h ⊢
      exact allowedLoop hw h
  · rw [dite_eq_right hi] at h
    exact False.elim (do_fail_ne_ok _ _ _ _ h)
termination_by count.toNat - i.toNat
decreasing_by
  rw [nextIndex i count hi]
  have := UInt64.lt_iff_toNat_lt.mp hi
  omega

private theorem exactQuoteLoop {d ix buy sell maxFill count i k : UInt64} {origin s t : SvmState}
    (hd : d.toNat + 272 ≤ 2 ^ 64) (ha : STACK_MEM_HI.toNat ≤ d.toNat) (hk : k.toNat ≤ 8) (hc : count.toNat ≤ 8)
    (hl : 16 * (k.toNat - i.toNat) ≤ s.stackSp.toNat) (hh : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (sep : ∀ j : UInt64, j < k → STACK_MEM_HI.toNat ≤ (ix + 32 + j * 48).toNat ∧
      (ix + 32 + j * 48).toNat + 48 ≤ 2 ^ 64 ∧
      ((ix + 32 + j * 48).toNat + 48 ≤ d.toNat ∨ d.toNat + 272 ≤ (ix + 32 + j * 48).toNat))
    (prior : MemBelowBoundOr STACK_MEM_HI.toNat origin s
      (fun x => d.toNat + 16 ≤ x.toNat ∧ x.toNat < d.toNat + 16 + k.toNat * 16))
    (h : quoteBatchOffersLoop d ix buy sell maxFill count i k s = .ok () t) :
    MemBelowBoundOr STACK_MEM_HI.toNat s t
      (fun x => d.toNat + 16 + i.toNat * 16 ≤ x.toNat ∧ x.toNat < d.toNat + 16 + k.toNat * 16) ∧
      ∀ j, i ≤ j → j < k → ExactLeg origin t d ix j count maxFill buy sell := by
  rw [quoteBatchOffersLoop] at h
  by_cases hi : i < k
  · rw [dite_eq_left hi] at h
    have hin := UInt64.lt_iff_toNat_lt.mp hi
    have hinc := nextIndex i k hi
    have m16 : (i * 16).toNat = i.toNat * 16 := mulSmall (show i.toNat * 16 < 2 ^ 64 by omega)
    svm_symexec +split h
    all_goals
      have room := hstack.1
      obtain ⟨ihF, ihL⟩ := exactQuoteLoop hd ha hk hc (origin := origin) (s := s₄) (i := i + 1)
        (by omega) (Nat.le_trans hframe.spLe hh) sep
        (by svm_frame_close) h
      refine ⟨by svm_frame_close, fun j hij hjk => ?_⟩
      by_cases hj : j = i
      · subst hj
        have eqs : ∀ off : UInt64, off.toNat + 8 ≤ 48 →
            s.readU64 (ix + 32 + j * 48 + off) = origin.readU64 (ix + 32 + j * 48 + off) ∧
              s.readU8 (ix + 32 + j * 48 + off) = origin.readU8 (ix + 32 + j * 48 + off) := by
          have := sep j hi
          exact fun off hoff => ⟨by svm_frame_close, by svm_frame_close⟩
        have eqI : s.readU64 (d + PropOff.impactBps) = origin.readU64 (d + PropOff.impactBps) := by
          svm_frame_close
        obtain ⟨-, run, allowed⟩ := allowedLoop (u := origin) (fun a ha => by
          have := UInt64.lt_iff_toNat_lt.mp ha
          have : (a * 8).toNat = a.toNat * 8 := mulSmall (show a.toNat * 8 < 2 ^ 64 by omega)
          svm_frame_close) hcheckMarketAllowedLoop
        unfold ExactLeg
        dsimp only
        rw [← (eqs 8 (by decide)).1, ← (eqs 16 (by decide)).1, ← (eqs 32 (by decide)).1,
          ← (eqs 40 (by decide)).1, ← (eqs 0 (by decide)).2, ← (eqs 1 (by decide)).2, ← eqI]
        refine ⟨run, allowed, ?_⟩
        rw [show t.readU64 (d + (PropOff.quotesBase + j * 16)) =
          s₃.readU64 (d + (PropOff.quotesBase + j * 16)) by svm_frame_close, hs₃, readU64_writeU64_same']
        simp only [matcherLegPrice, matcherLegSpread, ← hmulDiv_2, ← MathAuto.toNat_add_eq hadd]
        rw [← minGt, ← hmulDiv_2_1]
        simp only [hc_1, ↓reduceIte, Bool.false_eq_true]
        first
          | exact MathAuto.toNat_add_eq hadd_1
          | exact subOrOne _ _
      · have hle := UInt64.le_iff_toNat_le.mp hij
        have hne : j.toNat ≠ i.toNat := fun e => hj (UInt64.toNat_inj.mp e)
        exact ihL j (UInt64.le_iff_toNat_le.mpr (by omega)) hjk
  · rw [dite_eq_right hi] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    refine ⟨fun _ _ => rfl, fun j hij hjk => absurd (UInt64.lt_of_le_of_lt hij hjk) hi⟩
termination_by k.toNat - i.toNat
decreasing_by
  all_goals
    rw [hinc]
    omega

/-- The two limbs of the executable notional accumulator, interpreted as a natural. -/
def matcherNotional (n : Notional) : Nat := n.hi.toNat * 2 ^ 64 + n.lo.toNat

private theorem notionalHighStep (n : Notional) (qty mark : UInt64) (hp : mark ≤ MAX_PRICE) :
    (n.addProduct qty mark).hi.toNat ≤ n.hi.toNat + 1_000_000_000_001 := by
  have hm : mark.toNat ≤ 1_000_000_000_000 := UInt64.le_iff_toNat_le.mp hp
  have prod := Nat.mul_le_mul (Nat.le_of_lt qty.toNat_lt) hm
  have wide : (Core.Kernels.mulHi64 qty mark).toNat ≤ 1_000_000_000_000 := by
    rw [Core.Kernels.Specs.mulHi64_spec]
    exact (Nat.div_le_iff_le_mul (by decide)).2 (by omega)
  have carry : (if n.lo + qty * mark < n.lo then (1 : UInt64) else 0).toNat ≤ 1 := by
    split <;> decide
  change (n.hi + Core.Kernels.mulHi64 qty mark + (if n.lo + qty * mark < n.lo then 1 else 0)).toNat ≤ _
  rw [UInt64.toNat_add, UInt64.toNat_add]
  omega

private theorem scanHigh {ix i k maxFill : UInt64} {b a outB outA : Notional} {s : SvmState}
    (h : scanBatchNotionals ix i k maxFill b a s = .ok (outB, outA) s) :
    outB.hi.toNat ≤ b.hi.toNat + (k.toNat - i.toNat) * 1_000_000_000_001 ∧
    outA.hi.toNat ≤ a.hi.toNat + (k.toNat - i.toNat) * 1_000_000_000_001 := by
  rw [scanBatchNotionals] at h
  by_cases hi : i < k
  · rw [dite_eq_left hi] at h
    have inc := nextIndex i k hi
    have il := UInt64.lt_iff_toNat_lt.mp hi
    svm_symexec +split h
    all_goals
      obtain ⟨hb, ha⟩ := scanHigh h
      have nb := notionalHighStep b (cappedFill (s.readU64 (ix + 32 + i * 48 + 16)) maxFill) _ hreq
      have na := notionalHighStep a (cappedFill (s.readU64 (ix + 32 + i * 48 + 16)) maxFill) _ hreq
      omega
  · rw [dite_eq_right hi] at h
    obtain ⟨⟨⟩, -⟩ := (pure_ok_iff ..).mp h
    omega
termination_by k.toNat - i.toNat
decreasing_by
  all_goals
    rw [inc]
    omega

private theorem scanFits {ix k maxFill : UInt64} {outB outA : Notional} {s : SvmState} (hk : k.toNat ≤ 8)
    (h : scanBatchNotionals ix 0 k maxFill ⟨0, 0⟩ ⟨0, 0⟩ s = .ok (outB, outA) s) :
    matcherNotional outB * 5000 < 2 ^ 128 ∧ matcherNotional outA * 5000 < 2 ^ 128 := by
  have hs := scanHigh h
  have := outB.lo.toNat_lt
  have := outA.lo.toNat_lt
  unfold matcherNotional
  change _ ≤ 0 + (k.toNat - 0) * _ ∧ _ ≤ 0 + (k.toNat - 0) * _ at hs
  omega

private theorem notionalLe (a b : Notional) :
    a.le b = true ↔ matcherNotional a ≤ matcherNotional b := by
  unfold Notional.le matcherNotional
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
  have := a.lo.toNat_lt
  have := b.lo.toNat_lt
  omega

private theorem notionalZero (a : Notional) :
    (a.hi ||| a.lo) == 0 ↔ matcherNotional a = 0 := by
  simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_or, show (0 : UInt64).toNat = 0 from rfl,
    Nat.or_eq_zero_iff, matcherNotional]
  omega

/-- A positive batch: the smaller side keeps half the spread, the larger side gets the search. -/
private theorem spreadSides {half : UInt64} {lo hi : Notional} (hh : half.toNat ≤ 10000)
    (pos : 0 < matcherNotional lo) (le : matcherNotional lo ≤ matcherNotional hi)
    (fit : matcherNotional hi * 5000 < 2 ^ 128) :
    (half - half / 2).toNat = half.toNat - notionalDiscountNat half.toNat (matcherNotional lo) (matcherNotional lo) ∧
    (half - searchDiscount hi (lo.scale (half / 2)) (half / 2) 0 4096).toNat =
      half.toNat - notionalDiscountNat half.toNat (matcherNotional lo) (matcherNotional hi) := by
  have search : (searchDiscount hi (lo.scale (half / 2)) (half / 2) 0 4096).toNat =
      half.toNat / 2 * matcherNotional lo / matcherNotional hi :=
    TypedCompanionFixes.matcher_searchDiscount_exact hi lo half (Nat.lt_of_lt_of_le pos le) le hh fit
  have hd : half.toNat / 2 * matcherNotional lo / matcherNotional hi ≤ half.toNat / 2 :=
    Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul_left _ le) (Nat.le_of_eq (Nat.mul_comm _ _)))
  have h2 : (half / 2).toNat = half.toNat / 2 := rfl
  unfold notionalDiscountNat
  rw [MathAuto.toNat_sub_eq (by omega), MathAuto.toNat_sub_eq (by omega), search, h2, Nat.mul_div_cancel _ pos]
  exact ⟨rfl, rfl⟩

private theorem batchSpreadExact (half : UInt64) (buy sell : Notional) (side : Bool)
    (hh : half.toNat ≤ 10000) (hb : matcherNotional buy * 5000 < 2 ^ 128)
    (hs : matcherNotional sell * 5000 < 2 ^ 128) :
    let sideTotal := if side then matcherNotional buy else matcherNotional sell
    let discount := notionalDiscountNat half.toNat (min (matcherNotional buy) (matcherNotional sell)) sideTotal
    let actual := if side then (batchHalfSpreads half buy sell).1 else (batchHalfSpreads half buy sell).2
    actual.toNat = half.toNat - discount ∧ discount ≤ half.toNat / 2 ∧
      discount * sideTotal ≤ (half.toNat / 2) * min (matcherNotional buy) (matcherNotional sell) := by
  have bounds := TypedCompanionFixes.matcher_notional_weighted_discount_bound
    (matcherNotional buy) (matcherNotional sell) half.toNat side
  refine ⟨?_, bounds.1, bounds.2.2⟩
  unfold batchHalfSpreads
  by_cases hzero : (((buy.hi ||| buy.lo) == 0) || ((sell.hi ||| sell.lo) == 0)) = true
  · rw [ite_eq_left hzero]
    simp only [Bool.or_eq_true, notionalZero] at hzero
    rcases hzero with hz | hz <;> cases side <;> simp [hz, notionalDiscountNat]
  · rw [ite_eq_right hzero]
    simp only [Bool.or_eq_true, notionalZero, not_or] at hzero
    by_cases hc : buy.le sell = true
    · have hle := (notionalLe ..).mp hc
      have P := spreadSides hh (Nat.pos_of_ne_zero hzero.1) hle hs
      rw [ite_eq_left hc, Nat.min_eq_left hle]
      cases side
      · exact P.2
      · exact P.1
    · have hle := Nat.le_of_lt (Nat.lt_of_not_ge (fun h => hc ((notionalLe ..).mpr h)))
      have P := spreadSides hh (Nat.pos_of_ne_zero hzero.2) hle hb
      rw [ite_eq_right hc, Nat.min_eq_right hle]
      cases side
      · exact P.1
      · exact P.2

/-- On a successful compiled quote, every offer passes the executable allowlist check
    and its stored price uses the exact half-spread selected for that side of the batch. -/
theorem matcher_match_binds_allowed_and_notional_spread
    {input : Ptr} {s t : SvmState} {n : UInt64} {ctx : AccountView}
    {ix : LeanSVM.ByteSlice} {prog : Ptr}
    (parsed : parseIxOnly input s = .ok (n, ctx, ix, prog) s)
    (hd : ctx.dataPtr.toNat + 272 ≤ 2 ^ 64)
    (ha : STACK_MEM_HI.toNat ≤ ctx.dataPtr.toNat)
    (hlo : 128 ≤ s.stackSp.toNat) (hhi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (ixNW : ∀ j : UInt64, j < (s.readU8 (ix.ptr + 1)).toUInt64 →
      (ix.ptr + 32 + j * 48).toNat + 48 ≤ 2 ^ 64)
    (ixSeparate : ∀ j : UInt64, j < (s.readU8 (ix.ptr + 1)).toUInt64 →
      ∀ x : UInt64, (ix.ptr + 32 + j * 48).toNat ≤ x.toNat →
        x.toNat < (ix.ptr + 32 + j * 48).toNat + 48 →
        STACK_MEM_HI.toNat ≤ x.toNat ∧
          (x.toNat < ctx.dataPtr.toNat ∨ ctx.dataPtr.toNat + 272 ≤ x.toNat))
    (h : handlePropAmmQuote input s = .ok () t) :
    let d := ctx.dataPtr
    let k := (s.readU8 (ix.ptr + 1)).toUInt64
    let count := (s.readU8 (d + PropOff.allowedCount)).toUInt64
    let half := s.readU64 (d + PropOff.halfSpreadBps)
    let maxFill := s.readU64 (d + PropOff.maxFillQty)
    ∃ buy sell,
      ((k = 1 ∧ (buy, sell) = (half, half)) ∨
        (k ≠ 1 ∧ ∃ b a, scanBatchNotionals ix.ptr 0 k maxFill ⟨0, 0⟩ ⟨0, 0⟩ s = .ok (b, a) s ∧
          (buy, sell) = batchHalfSpreads half b a ∧
          (∀ side : Bool,
              let total := if side then matcherNotional b else matcherNotional a
              let discount := notionalDiscountNat half.toNat (min (matcherNotional b) (matcherNotional a)) total
              (if side then buy else sell).toNat = half.toNat - discount ∧
              discount ≤ half.toNat / 2 ∧
              discount * total ≤ (half.toNat / 2) * min (matcherNotional b) (matcherNotional a)))) ∧
      ∀ j, j < k → ExactLeg s t d ix.ptr j count maxFill buy sell := by
  have sep : ∀ j : UInt64, j < (s.readU8 (ix.ptr + 1)).toUInt64 →
      STACK_MEM_HI.toNat ≤ (ix.ptr + 32 + j * 48).toNat ∧ (ix.ptr + 32 + j * 48).toNat + 48 ≤ 2 ^ 64 ∧
      ((ix.ptr + 32 + j * 48).toNat + 48 ≤ ctx.dataPtr.toNat ∨
        ctx.dataPtr.toNat + 272 ≤ (ix.ptr + 32 + j * 48).toNat) := fun j hj => by
    have nw := ixNW j hj
    have e := UInt64.toNat_ofNat_of_lt' (n := (ix.ptr + 32 + j * 48).toNat + 47) (show _ < 2 ^ 64 by omega)
    obtain ⟨lo, s1⟩ := ixSeparate j hj _ (Nat.le_refl _) (by omega)
    obtain ⟨_, s2⟩ := ixSeparate j hj (UInt64.ofNat ((ix.ptr + 32 + j * 48).toNat + 47)) (by omega) (by omega)
    rw [e] at s2
    omega
  unfold handlePropAmmQuote at h
  svm_symexec +split h
  all_goals
    cases parsed.symm.trans hparse
    have hkn : (s.readU8 (ix.ptr + 1)).toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_6.1.2
    obtain ⟨_, q, hq, h⟩ := step_bind h
    have h0 : (0 : UInt64).toNat = 0 := rfl
    svm_symexec h
    obtain ⟨-, legs⟩ := exactQuoteLoop hd ha hkn (UInt64.le_iff_toNat_le.mp hreq_7.2)
      (by omega) hhi sep (fun _ _ => rfl) hq
    dsimp only
    first
      | refine ⟨_, _, Or.inl ⟨hc, rfl⟩, fun j hj => ?_⟩
      | refine ⟨_, _, Or.inr ⟨hc, _, _, hscanBatchNotionals, Prod.eta _, fun side => batchSpreadExact _ _ _ side
          (UInt64.le_iff_toNat_le.mp hreq_8) (scanFits hkn hscanBatchNotionals).1
          (scanFits hkn hscanBatchNotionals).2⟩, fun j hj => ?_⟩
    have leg := legs j (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hj
    have := UInt64.lt_iff_toNat_lt.mp hj
    have m16 : (j * 16).toNat = j.toNat * 16 := mulSmall (show j.toNat * 16 < 2 ^ 64 by omega)
    unfold ExactLeg at leg ⊢
    rw [show t.readU64 (ctx.dataPtr + (PropOff.quotesBase + j * 16)) =
      q.readU64 (ctx.dataPtr + (PropOff.quotesBase + j * 16)) by svm_frame_close]
    exact leg

end Matcher

private abbrev Reaches {α β : Type} (f : α → SolanaM β) (b : β) (t : SvmState) : Prop :=
  ∃ a s, f a s = .ok b t

private theorem reachBind {α β γ : Type} {m : SolanaM α} {f : α → SolanaM β} {g : γ → SolanaM β}
    {b : β} {s t : SvmState} (next : ∀ a u, f a u = .ok b t → Reaches g b t)
    (h : (m >>= f) s = .ok b t) : Reaches g b t :=
  let ⟨a, u, _, h⟩ := step_bind h
  next a u h

private theorem reachStep {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {b : β} {s t : SvmState}
    (h : (m >>= f) s = .ok b t) : Reaches f b t :=
  reachBind (fun a u h => ⟨a, u, h⟩) h

private theorem reachIf {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM β} {f : α → SolanaM β}
    {v : β} {s t : SvmState} (yes : a s = .ok v t → Reaches f v t) (no : b s = .ok v t → Reaches f v t)
    (h : (if c then a else b) s = .ok v t) : Reaches f v t := by
  split at h
  · exact yes h
  · exact no h

private theorem reachThen {α β γ : Type} {f : α → SolanaM β} {g : γ → SolanaM β} {b : β} {t : SvmState}
    (h : Reaches f b t) (next : ∀ a s, f a s = .ok b t → Reaches g b t) : Reaches g b t :=
  let ⟨a, s, h⟩ := h
  next a s h

private theorem readIf {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α} {x y : α}
    {f : α → SolanaM β} {s t : SvmState} {v : β} (ha : ∀ a' st, a s = .ok a' st → a' = x ∧ st = s)
    (hb : ∀ b' st, b s = .ok b' st → b' = y ∧ st = s)
    (h : (if c then a >>= f else b >>= f) s = .ok v t) : f (if c then x else y) s = .ok v t := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h ⊢
    obtain ⟨_, _, hr, ht⟩ := step_bind h
    obtain ⟨rfl, rfl⟩ := ha _ _ hr
    exact ht
  · rw [ite_eq_right hc] at h ⊢
    obtain ⟨_, _, hr, ht⟩ := step_bind h
    obtain ⟨rfl, rfl⟩ := hb _ _ hr
    exact ht

section Amm
open OracleAmmMatcher OracleAdapter
open TypedOracleAmmSpecs

private theorem ammAllow {d mid i count index : UInt64} {s : SvmState}
    (hbound : index < count) (h : findAmmMarketSlotLoop d mid i count s = .ok index s)
    (countBound : count ≤ MAX_LEGS) :
    s.readU64 (d + (AmmOff.allowedMarkets + index * 8)) = mid := by
  rw [findAmmMarketSlotLoop] at h
  by_cases hi : i < count
  · rw [dite_eq_left hi] at h
    svm_symexec +split h
    · exact hret ▸ hc
    · exact ammAllow hbound h countBound
  · rw [dite_eq_right hi] at h
    obtain ⟨rfl, -⟩ := (pure_ok_iff ..).mp h
    exact absurd (UInt64.lt_of_lt_of_le hbound countBound) (UInt64.lt_irrefl _)
termination_by count.toNat - i.toNat
decreasing_by
  rw [nextIndex i count hi]
  have := UInt64.lt_iff_toNat_lt.mp hi
  omega

private theorem skipAmmVolume {c stale prior : Prop} [Decidable c] [Decidable stale] [Decidable prior]
    {decay sample : SolanaM UInt64} {cap : UInt64 → UInt64} {combine : UInt64 → UInt64 → UInt64}
    {f : UInt64 → SolanaM Unit} {s t : SvmState}
    (h : (if c then
      let next := fun dec =>
        let finish := fun inst => pure (combine dec inst) >>= f
        if prior then sample >>= (fun x => pure (cap x) >>= finish) else pure 0 >>= finish
      if stale then pure 0 >>= next else decay >>= next
      else pure 0 >>= f) s = .ok () t) : Reaches f () t :=
  reachIf (fun h =>
    reachThen (reachIf reachStep reachStep h) fun _ _ h =>
      reachThen (reachIf (reachBind fun _ _ => reachStep) reachStep h) fun _ _ => reachStep)
    reachStep h

def AmmUtilization (post mark feed equity util count : UInt64) (capState : SvmState) : Prop :=
  if util > 0 then
    ∃ postNot maxNot midState endState,
      mulDiv64Ceil post (if mark > feed then mark else feed) POS_SCALE capState = .ok postNot midState ∧
      mulDiv64 equity util BPS_DEN midState = .ok maxNot endState ∧
      postNot ≤ maxNot / count
  else util = 0

def AmmRiskCaps (d slot portfolio : Ptr) (feed : AccountView) (mid maxQty mark count : UInt64)
    (mode takerLong ramp : UInt8) (s : SvmState) : Prop :=
  ∃ invSlot equity beforeClock now ts beforeFeed afterFeed feedP feedC maxC afterConf,
    findPflLegSlotLoop portfolio mid 0 s = .ok invSlot s ∧
    checkedAdd64 (s.readU64 (portfolio + PflOff.capital))
      (s.readU64 (portfolio + PflOff.totalLockedMm)) s = .ok equity beforeClock ∧
    getClockSlotAndTs beforeClock = .ok (now, ts) beforeFeed ∧
    parseOracleFeed feed (slot + AmmSlotOff.feedAccount) (slot + AmmSlotOff.feedOwner)
      (slot + AmmSlotOff.feedId) (beforeFeed.readU8 (slot + AmmSlotOff.feedType))
      ((beforeFeed.readU8 (slot + AmmSlotOff.flags) &&& 1) != 0) false
      (beforeFeed.readU64 (slot + AmmSlotOff.maxFeedAge)) now ts beforeFeed =
        .ok (feedP, feedC) afterFeed ∧
    mulDiv64 feedP (beforeFeed.readU64 (slot + AmmSlotOff.maxConfBps)) BPS_DEN afterFeed =
      .ok maxC afterConf ∧ feedC ≤ maxC ∧
    let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
    let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
    let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
    let buying := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
    let reducing := (buying && side == SIDE_LONG && inv > 0) ||
      (!buying && side == SIDE_SHORT && inv > 0)
    let raw := if maxQty < afterConf.readU64 (slot + AmmSlotOff.maxFillQty) then maxQty
      else afterConf.readU64 (slot + AmmSlotOff.maxFillQty)
    if reducing then
      (mode == 1 || (mode == 4 && (ramp &&& 2) == 0)) = true ∧
      0 < min raw.toNat inv.toNat ∧
      inv.toNat - min raw.toNat inv.toNat < inv.toNat
    else
      ∃ capState post,
        capState.readU8 (d + AmmOff.paused) = 0 ∧
        post.toNat = inv.toNat + raw.toNat ∧ post ≤ afterConf.readU64 (slot + AmmSlotOff.maxInvQty) ∧
        AmmUtilization post mark feedP equity (capState.readU64 (d + AmmOff.maxUtilBps)) count capState

private theorem ammCapsBody
    {d slot portfolio : Ptr} {feed : AccountView} {seq mid maxQty mark maxMove slotIdx count : UInt64}
    {mode takerLong ramp : UInt8} {s t : SvmState}
    (h : oracleAmmQuoteBody d slot portfolio feed seq mid maxQty mark maxMove slotIdx count
      mode takerLong ramp s = .ok () t) :
    AmmRiskCaps d slot portfolio feed mid maxQty mark count mode takerLong ramp s := by
  unfold oracleAmmQuoteBody at h
  obtain ⟨invSlot, hSlot, h⟩ := (do_bind_pure_ok_iff (pure_findPflLegSlotLoop _ _ _) ..).mp h
  have h := readIf (fun _ _ hr => do_readU8_ok hr) (fun _ _ hr => (pure_ok_iff ..).mp hr) h
  have h := readIf (fun _ _ hr => do_readU64_ok hr) (fun _ _ hr => (pure_ok_iff ..).mp hr) h
  svm_symexec h 2
  obtain ⟨equity, beforeClock, hEq, h⟩ := step_bind h
  obtain ⟨⟨now, ts⟩, beforeFeed, hClock, h⟩ := step_bind h
  svm_symexec h 4
  obtain ⟨⟨feedP, feedC⟩, afterFeed, hFeed, h⟩ := step_bind h
  obtain ⟨maxC, afterConf, hMax, h⟩ := step_bind h
  obtain ⟨hConf, h⟩ := step_require h
  refine ⟨invSlot, equity, beforeClock, now, ts, beforeFeed, afterFeed, feedP, feedC, maxC, afterConf,
    hSlot, hEq, hClock, hFeed, hMax, of_decide_eq_true hConf, ?_⟩
  svm_symexec h 4
  obtain ⟨_, _, h⟩ := reachIf reachStep reachStep h
  iterate 4 (obtain ⟨_, _, _, h⟩ := step_bind h)
  obtain ⟨_, _, h⟩ := reachIf
    (reachBind fun _ _ => reachBind fun _ _ => reachBind fun _ _ => reachBind fun _ _ => reachStep)
    (fun h => ⟨(), _, h⟩) h
  iterate 5 (obtain ⟨_, _, _, h⟩ := step_bind h)
  obtain ⟨_, _, h⟩ := skipAmmVolume
    (cap := fun x => if x < BPS_DEN * VOL_SUB_SCALE then x else BPS_DEN * VOL_SUB_SCALE)
    (combine := fun dec inst => if dec + inst < BPS_DEN * VOL_SUB_SCALE then dec + inst
      else BPS_DEN * VOL_SUB_SCALE) h
  obtain ⟨_, _, h⟩ := reachIf (fun h =>
    reachThen (reachIf reachStep
      (reachIf (reachBind fun _ _ => reachStep) (reachBind fun _ _ => reachStep)) h)
      fun _ _ => reachIf (reachBind fun _ _ => reachIf reachStep reachStep) reachStep)
    reachStep h
  let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
  let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
  let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
  let buying := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
  let reducing := (buying && side == SIDE_LONG && inv > 0) ||
    (!buying && side == SIDE_SHORT && inv > 0)
  let raw := if maxQty < afterConf.readU64 (slot + AmmSlotOff.maxFillQty) then maxQty
    else afterConf.readU64 (slot + AmmSlotOff.maxFillQty)
  change if reducing = true then _ else _
  dsimp only at h
  by_cases red : reducing = true
  · rw [ite_eq_left red]
    have hr := red
    dsimp only [reducing, buying, side, inv, leg] at hr
    rw [ite_eq_left hr] at h
    obtain ⟨hMode, h⟩ := step_require h
    obtain ⟨hQty, h⟩ := step_require h
    have hp := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hQty)
    change 0 < (if (reducing && decide (raw > inv)) = true then inv else raw).toNat at hp
    simp only [red, Bool.true_and, decide_eq_true_eq] at hp
    rw [minWord, Nat.min_comm] at hp
    exact ⟨hMode, hp, Nat.sub_lt (Nat.lt_of_lt_of_le hp (Nat.min_le_right ..)) hp⟩
  · rw [ite_eq_right red]
    have hr := red
    dsimp only [reducing, buying, side, inv, leg] at hr
    rw [ite_eq_right hr] at h
    obtain ⟨_, _, _, h⟩ := step_bind h
    replace h := step_loadU8 h
    obtain ⟨paused, h⟩ := step_require h
    obtain ⟨post, capState, hPost, h⟩ := step_bind h
    obtain ⟨hInv, h⟩ := step_require h
    have he := (checkedAdd64_ok_iff ..).mp hPost
    have hEq := he.2.2.1
    change post.toNat = inv.toNat +
      (if (reducing && decide (raw > inv)) = true then inv else raw).toNat at hEq
    simp only [Bool.eq_false_iff.mpr red, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hEq
    refine ⟨_, post, beq_iff_eq.mp paused, hEq, of_decide_eq_true hInv, ?_⟩
    unfold AmmUtilization
    rw [he.2.2.2] at h
    replace h := step_loadU64 h
    split <;> rename_i on
    · rw [ite_eq_left on] at h
      obtain ⟨postNot, midState, hNot, h⟩ := step_bind h
      obtain ⟨maxNot, endState, hTotal, h⟩ := step_bind h
      obtain ⟨hUtil, h⟩ := step_require h
      exact ⟨postNot, maxNot, midState, endState, hNot, hTotal, of_decide_eq_true hUtil⟩
    · exact UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos (fun p => on (UInt64.lt_iff_toNat_lt.mpr p)))

/-- Oracle AMM admits one allowlisted market per quote. The increasing branch enforces
    pause, inventory and configured utilization limits. The reducing branch decreases
    inventory and uses the executable close-mode authorization. The execution-price band
    for increasing trades is the Core offer's maxMove band in modes 0 and 4. -/
theorem oracleAmm_match_enforces_paused_allowed_and_caps
    {input : Ptr} {s t : SvmState} (h : handleOracleAmmQuote input s = .ok () t) :
    ∃ (ctx feed ply : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr) (index : UInt64),
      parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, feed, ply, ix, prog) s ∧
      let d := ctx.dataPtr
      let o := ix.ptr + 32
      let mid := s.readU64 (o + 8)
      let mark := s.readU64 (o + 32)
      let move := s.readU64 (o + 40)
      let qty := s.readU64 (o + 16)
      let count := (s.readU8 (d + AmmOff.allowedCount)).toUInt64
      let slot := d + AmmOff.slotsBase + index * AmmOff.slotStride
      (s.readU8 (ix.ptr + 1)).toUInt64 = 1 ∧
      index < count ∧ s.readU64 (d + (AmmOff.allowedMarkets + index * 8)) = mid ∧
      AmmRiskCaps d slot ply.dataPtr feed mid qty mark count (s.readU8 (o + 0))
        (s.readU8 (o + 1)) (s.readU8 (o + 2)) s ∧
      (d.toNat + 32 ≤ 2 ^ 64 → ∃ afterConfidence,
        TypedCompanionSuite.AmmFeedAccepted slot feed afterConfidence ∧
        TypedCompanionSuite.AmmQuoteBounds d slot ply.dataPtr mid qty mark move
          (s.readU8 (o + 0)) (s.readU8 (o + 1)) s t afterConfidence) := by
  unfold handleOracleAmmQuote at h
  svm_symexec h
  obtain ⟨index, hi, h⟩ := (do_bind_pure_ok_iff (pure_findAmmMarketSlotLoop _ _ _ _) ..).mp h
  svm_symexec h
  exact ⟨ctx, feedAcc, lpPfl, ix, progId, index, hparse, hreq_5, hreq_8, ammAllow hreq_8 hi hreq_7.2,
    ammCapsBody h, fun span => TypedCompanionSuite.oracleAmm_nonReducing_clamp_exact span hreq_6.2 h⟩

end Amm

section Oco
open LimitMatcher

def ocoCommit (d q slot mid rem fill price now : UInt64) (typ : UInt8) : SolanaM Bool := do
  let order := orderPtrAt d slot
  let link ← loadU8 order OrdOff.ocoLink
  let left := rem - fill
  storeU64 order OrdOff.remainingQty left
  if left == 0 then
    storeU8 order OrdOff.active 0
    storeU8 order OrdOff.ocoLink OCO_NONE
  if typ == OrdType.twap then
    storeU64 order OrdOff.lastFillSlot now
  let sibling := link.toUInt64
  if sibling < MAX_ORDERS && sibling != slot then
    let p := orderPtrAt d sibling
    if (← loadU8 p OrdOff.active) != 0 && (← loadU64 p OrdOff.marketId) == mid then
      let qty ← loadU64 p OrdOff.remainingQty
      let dec := if fill < qty then fill else qty
      let qty' := qty - dec
      storeU64 p OrdOff.remainingQty qty'
      if qty' == 0 then
        storeU8 p OrdOff.active 0
        storeU8 p OrdOff.ocoLink OCO_NONE
        storeU8 order OrdOff.ocoLink OCO_NONE
      else if left == 0 then
        storeU8 p OrdOff.ocoLink OCO_NONE
  storeU64 d q price
  storeU64 d (q + 8) fill
  return true

private theorem noEarlyFalse {c : Prop} [Decidable c] {m : SolanaM Bool} {s t : SvmState}
    (h : (if c then pure false else m) s = .ok true t) : ¬ c ∧ m s = .ok true t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | h
  · exact False.elim (Bool.noConfusion ((pure_ok_iff ..).mp h).1)
  · exact h

private theorem fillDone {d q j mid now rem fill price : UInt64} {typ : UInt8} {s before t : SvmState}
    (active : s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0)
    (h : (if (fill == 0) = true then pure false else ocoCommit d q j mid rem fill price now typ) before =
      .ok true t) :
    ∃ before rem fill price typ, s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0 ∧ fill ≠ 0 ∧
      ocoCommit d q j mid rem fill price now typ before = .ok true t :=
  ⟨before, rem, fill, price, typ, active, fun e => (noEarlyFalse h).1 (beq_iff_eq.mpr e), (noEarlyFalse h).2⟩

private theorem fillCommit {d o q j now : UInt64} {s t : SvmState}
    (h : tryFillOrderSlot d o q j now s = .ok true t) :
    ∃ before rem fill price typ,
      s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0 ∧ fill ≠ 0 ∧
      ocoCommit d q j (s.readU64 (o + 8)) rem fill price now typ before = .ok true t := by
  unfold tryFillOrderSlot at h
  svm_peel_fast_step h
  obtain ⟨active, h⟩ := noEarlyFalse h
  replace active := fun e => active (beq_iff_eq.mpr e)
  repeat first
    | svm_peel_fast_step h
    | replace h := (noEarlyFalse h).2
    | fail
  repeat' first
    | exact fillDone active h
    | exact False.elim (Bool.noConfusion ((pure_ok_iff ..).mp h).1)
    | replace h := (noEarlyFalse h).2
    | obtain ⟨_, _, _, h⟩ := step_bind h
    | obtain ⟨_, h⟩ | ⟨_, h⟩ := (do_ite_ok_iff ..).mp h
    | fail

private theorem subMin (r f : UInt64) :
    (r - (if f < r then f else r)).toNat = r.toNat - min f.toNat r.toNat := by
  split <;> rename_i h
  · have := UInt64.lt_iff_toNat_lt.mp h
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h), Nat.min_eq_left (by omega)]
  · rw [UInt64.sub_self, Nat.min_eq_right (Nat.le_of_not_lt fun x => h (UInt64.lt_iff_toNat_lt.mpr x)),
      Nat.sub_self]
    rfl

set_option hygiene false in
/-- Close one `ocoCommit` branch whose sibling block starts at state `st` (initial state `u`). -/
local macro "ocoAt " st:ident : tactic => `(tactic| first
  | exact absurd ⟨fun e => ha ((Eq.symm (by svm_frame_close)).trans e), (by svm_frame_close : _ = _).trans hm⟩
      hc_2
  | have eR : ($st).readU64 (ps + OrdOff.remainingQty) = u.readU64 (ps + OrdOff.remainingQty) := by
      svm_frame_close
    simp only [eR] at *
    generalize u.readU64 (ps + OrdOff.remainingQty) = r at *
    refine ⟨by svm_frame_close, ?_, fun hr => ?_⟩
    · rw [show t.readU64 (ps + OrdOff.remainingQty) = r - (if fill < r then fill else r) by svm_frame_close,
        subMin]
    · have z : r - (if fill < r then fill else r) = 0 := by
        rw [ite_eq_right (UInt64.not_lt.mpr hr), UInt64.sub_self]
      first
      | exact absurd z hc_3
      | exact ⟨(by svm_frame_close : _ = _).trans z, by svm_frame_close⟩)

/-- A successful fill reaches the actual OCO commit with a positive fill. An active,
    same-market sibling identified by the captured link loses the minimum of its
    remaining size and the published fill and becomes inactive on exhaustion. -/
theorem limitMatcher_oco_sync_reduces_sibling {d o q j now : UInt64} {s t : SvmState}
    (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS) (hq : q.toNat + 16 ≤ 144)
    (h : tryFillOrderSlot d o q j now s = .ok true t) :
    ∃ before rem fill price typ,
      ocoCommit d q j (s.readU64 (o + 8)) rem fill price now typ before = .ok true t ∧
      s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0 ∧ 0 < fill.toNat ∧
      let sib := (before.readU8 (orderPtrAt d j + OrdOff.ocoLink)).toUInt64
      let p := orderPtrAt d sib
      let r := before.readU64 (p + OrdOff.remainingQty)
      sib < MAX_ORDERS → sib ≠ j → before.readU8 (p + OrdOff.active) ≠ 0 →
        before.readU64 (p + OrdOff.marketId) = s.readU64 (o + 8) →
        t.readU64 (d + (q + 8)) = fill ∧
        (t.readU64 (p + OrdOff.remainingQty)).toNat = r.toNat - min fill.toNat r.toNat ∧
        (r ≤ fill → t.readU64 (p + OrdOff.remainingQty) = 0 ∧ t.readU8 (p + OrdOff.active) = 0) := by
  obtain ⟨u, rem, fill, price, typ, hu, hf, commit⟩ := fillCommit h
  refine ⟨u, rem, fill, price, typ, commit, hu, Nat.pos_of_ne_zero (fun hn => hf (UInt64.toNat_inj.mp hn)), ?_⟩
  dsimp only
  intro hs hn ha hm
  clear h
  have run := commit
  unfold ocoCommit at run
  svm_symexec +split run
  all_goals
    generalize (u.readU8 (orderPtrAt d j + OrdOff.ocoLink)).toUInt64 = sib at *
    obtain ⟨aJ, nJ⟩ := orderAddr hd hj
    obtain ⟨aS, nS⟩ := orderAddr hd hs
    have hne : sib.toNat ≠ j.toNat := fun e => hn (UInt64.toNat_inj.mp e)
    have sep : (orderPtrAt d sib).toNat + 80 ≤ (orderPtrAt d j).toNat ∨
        (orderPtrAt d j).toNat + 80 ≤ (orderPtrAt d sib).toNat := by omega
    have bJ : d.toNat + 256 ≤ (orderPtrAt d j).toNat ∧ (orderPtrAt d j).toNat + 80 ≤ d.toNat + 896 := by omega
    have bS : d.toNat + 256 ≤ (orderPtrAt d sib).toNat ∧ (orderPtrAt d sib).toNat + 80 ≤ d.toNat + 896 := by
      omega
    clear aJ aS nJ nS hne commit
    generalize orderPtrAt d j = pj at *
    generalize orderPtrAt d sib = ps at *
    first | ocoAt u₄ | ocoAt u₃ | ocoAt u₂ | ocoAt u₁

end Oco

section EwmaInit
open EwmaOracle OracleAdapter

def copyKeys (d : Ptr) : List (UInt64 × Ptr) → SolanaM Unit
  | [] => pure ()
  | (off, src) :: rest => do
    pubkeyCopy (d + off) src
    copyKeys d rest

def keySources (perc mkt live settle : AccountView) : List (UInt64 × Ptr) :=
  [(EwoOff.percProg, perc.keyPtr), (EwoOff.market, mkt.keyPtr),
    (EwoOff.liveFeed, live.keyPtr), (EwoOff.liveFeedOwner, live.ownerPtr),
    (EwoOff.settleFeed, settle.keyPtr), (EwoOff.settleFeedOwner, settle.ownerPtr)]

def SafeKeys (d : Ptr) (keys : List (UInt64 × Ptr)) : Prop :=
  ∀ off src, (off, src) ∈ keys → src.toNat + 32 ≤ 2 ^ 64 ∧
    (src.toNat + 32 ≤ d.toNat ∨ d.toNat + 368 ≤ src.toNat)

def initWords (d age conf horizon expiry lo hi settleAge settleConf mark now decay : UInt64) :
    SolanaM Unit := do
  storeU64 d EwoOff.maxFeedAge age
  storeU64 d EwoOff.maxConfBps conf
  storeU64 d EwoOff.markHorizonSlots horizon
  storeU64 d EwoOff.expirySlot expiry
  storeU64 d EwoOff.minSettlePrice lo
  storeU64 d EwoOff.maxSettlePrice hi
  storeU64 d EwoOff.settleMaxAge settleAge
  storeU64 d EwoOff.settleMaxConfBps settleConf
  storeU64 d EwoOff.ewmaPrice mark
  storeU64 d EwoOff.settledPrice 0
  storeU64 d EwoOff.lastCrankSlot now
  storeU64 d EwoOff.decaySlots decay

/-- The recorded CPI argument is also the final EWMA price field on both crank paths. -/
theorem ewmaOracle_crank_readback {cfg mkt pda prog : AccountView}
    {next curSlot : UInt64} {bump : UInt8} {t : SvmState}
    (hd : cfg.dataPtr.toNat + 368 ≤ 2 ^ 64)
    (h : CrankReturn cfg mkt pda prog next curSlot bump t) :
    t.readU64 (cfg.dataPtr + EwoOff.ewmaPrice) = next ∧
    t.readU64 (cfg.dataPtr + EwoOff.lastCrankSlot) = curSlot := by
  obtain ⟨_, _, _, _, _, hw, hc, he⟩ := h
  svm_symexec hw
  svm_symexec hc
  rcases he with rfl | he
  all_goals try svm_symexec he
  all_goals exact ⟨by svm_frame_close, by svm_frame_close⟩

private def writeEwmaConfig (d age conf horizon expiry lo hi sa sc mark now decay : UInt64)
    (flags bump mode kind settleKind : UInt8) (perc mkt live settle : AccountView) : SolanaM Unit := do
  storeU32 d EwoOff.magic MAGIC_EWMA_ORACLE
  storeU8 d EwoOff.state STATE_LIVE
  storeU8 d EwoOff.pdaBump bump
  storeU8 d EwoOff.feedKind kind
  storeU8 d EwoOff.settleFeedKind settleKind
  storeU8 d EwoOff.flags flags
  storeU8 d EwoOff.mode mode
  pubkeyCopy (d + EwoOff.percProg) perc.keyPtr
  pubkeyCopy (d + EwoOff.market) mkt.keyPtr
  pubkeyCopy (d + EwoOff.liveFeed) live.keyPtr
  pubkeyCopy (d + EwoOff.liveFeedOwner) live.ownerPtr
  pubkeyCopy (d + EwoOff.settleFeed) settle.keyPtr
  pubkeyCopy (d + EwoOff.settleFeedOwner) settle.ownerPtr
  initWords d age conf horizon expiry lo hi sa sc mark now decay

private theorem copyRead {d off src : Ptr} {a b : SvmState} (hd : d.toNat + 368 ≤ 2 ^ 64)
    (ho : off.toNat + 32 ≤ 368) (fs : src.toNat + 32 ≤ 2 ^ 64 ∧ (src.toNat + 32 ≤ d.toNat ∨ d.toNat + 368 ≤ src.toNat))
    (h : pubkeyCopy (d + off) src a = .ok () b) : b = writePubkey a (d + off) (readPubkey a src) := by
  have e : (d + off).toNat = d.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have e32 : (32 : UInt64).toNat = 32 := rfl
  exact (pubkeyCopy_ok_iff _ _ _ _ (show _ ∨ _ by omega) (by omega) fs.1).mp h

private theorem skipIf {c : Prop} [Decidable c] {g1 g2 : Bool} {e1 e2 : UInt64} {f : SolanaM Unit}
    {s t : SvmState} (h : (if c then SolanaM.require g1 e1 >>= fun _ => SolanaM.require g2 e2 >>= fun _ => f
      else f) s = .ok () t) : f s = .ok () t := by
  split at h
  · exact (step_require (step_require h).2).2
  · exact h

private theorem initWordsOut {d age conf horizon expiry lo hi sa sc mark now decay : UInt64} {s t : SvmState}
    (hd : d.toNat + 368 ≤ 2 ^ 64) (h : initWords d age conf horizon expiry lo hi sa sc mark now decay s = .ok () t) :
    t.readU64 (d + EwoOff.markHorizonSlots) = horizon ∧ t.readU64 (d + EwoOff.expirySlot) = expiry ∧
      t.readU64 (d + EwoOff.decaySlots) = decay ∧
      ∀ off : UInt64, off.toNat + 32 ≤ 272 → readPubkey t (d + off) = readPubkey s (d + off) := by
  unfold initWords at h
  svm_symexec h
  exact ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, fun off ho => by svm_frame_close⟩

private theorem initTail {d age conf horizon expiry lo hi sa sc mark now decay : UInt64}
    {flags bump mode kind settleKind : UInt8} {perc mkt live settle : AccountView} {s t : SvmState}
    (h : writeEwmaConfig d age conf horizon expiry lo hi sa sc mark now decay flags bump mode kind settleKind
      perc mkt live settle s = .ok () t) :
    ∃ keyState wordState, copyKeys d (keySources perc mkt live settle) keyState = .ok () wordState ∧
      initWords d age conf horizon expiry lo hi sa sc mark now decay wordState = .ok () t ∧
      (d.toNat + 368 ≤ 2 ^ 64 → t.readU64 (d + EwoOff.markHorizonSlots) = horizon ∧
        t.readU64 (d + EwoOff.expirySlot) = expiry ∧ t.readU64 (d + EwoOff.decaySlots) = decay ∧
        (SafeKeys d (keySources perc mkt live settle) →
          ∀ k ∈ keySources perc mkt live settle, readPubkey t (d + k.1) = readPubkey keyState k.2)) := by
  unfold writeEwmaConfig at h
  svm_symexec h
  refine ⟨s₇, s₁₃, ?_, h, fun hd => ?_⟩
  · simp only [keySources, copyKeys, bind_ok_iff]
    exact ⟨_, _, hcopy, _, _, hcopy_1, _, _, hcopy_2, _, _, hcopy_3, _, _, hcopy_4, _, _, hcopy_5, rfl⟩
  obtain ⟨w1, w2, w3, wk⟩ := initWordsOut hd h
  refine ⟨w1, w2, w3, fun safe k hk => ?_⟩
  replace hcopy := copyRead hd (by decide) (safe EwoOff.percProg _ (by simp [keySources])) hcopy
  replace hcopy_1 := copyRead hd (by decide) (safe EwoOff.market _ (by simp [keySources])) hcopy_1
  replace hcopy_2 := copyRead hd (by decide) (safe EwoOff.liveFeed _ (by simp [keySources])) hcopy_2
  replace hcopy_3 := copyRead hd (by decide) (safe EwoOff.liveFeedOwner _ (by simp [keySources])) hcopy_3
  replace hcopy_4 := copyRead hd (by decide) (safe EwoOff.settleFeed _ (by simp [keySources])) hcopy_4
  replace hcopy_5 := copyRead hd (by decide) (safe EwoOff.settleFeedOwner _ (by simp [keySources])) hcopy_5
  have := safe _ _ hk
  clear safe hF₈ hF₉ hF₁₀ hF₁₁ hF₁₂ hF₁₃ hframe h
  simp only [keySources, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
    exact (wk _ (by decide)).trans (Eq.trans (by svm_frame_close) (by svm_frame_close))

/-- Initialization checks the exact EV budget against the Core market configuration,
    caches the decay from fundingCfg, and writes the instruction horizon and expiry.
    Core's maxMoveBps is the budget input and remains a Core market field. -/
theorem ewmaOracle_init_binds_evBudget_and_state
    {input : Ptr} {s t : SvmState} (h : handleInitEwmaOracle input s = .ok () t) :
    ∃ (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (pda perc mkt live settle : AccountView) (marketState : SvmState),
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok pda s ∧
      AccountView.nextCursor pda s = .ok perc s ∧
      AccountView.nextCursor perc s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok live s ∧
      verifyEwoPda cfg pda (s.readU8 (ix.ptr + 1)) progId s = .ok () marketState ∧
      (if n ≥ 6 then AccountView.nextCursor live marketState = .ok settle marketState else settle = live) ∧
      let d := cfg.dataPtr
      let m := mkt.dataPtr
      let cfgFunding := marketState.readU64 (m + MktOff.fundingCfg)
      let decay := (cfgFunding >>> 48) &&& 0xFFFF
      let move := marketState.readU64 (m + MktOff.maxMoveBps)
      let horizon := s.readU64 (ix.ptr + 24)
      let expiry := s.readU64 (ix.ptr + 32)
      evBudgetOkU64 move ((cfgFunding >>> 32) &&& 0xFFFF) decay
        (marketState.readU64 (m + MktOff.tradeFeeBps)) horizon = true ∧
      readPubkey marketState (m + MktOff.oracleAuth) = readPubkey marketState pda.keyPtr ∧
      ∃ keyState wordState now,
        copyKeys d (keySources perc mkt live settle) keyState = .ok () wordState ∧
        initWords d (s.readU64 (ix.ptr + 8)) (s.readU64 (ix.ptr + 16)) horizon expiry
          (s.readU64 (ix.ptr + 40)) (s.readU64 (ix.ptr + 48)) (s.readU64 (ix.ptr + 56))
          (s.readU64 (ix.ptr + 64)) (marketState.readU64 (m + MktOff.markPrice)) now decay
          wordState = .ok () t ∧
        (d.toNat + 368 ≤ 2 ^ 64 →
          t.readU64 (d + EwoOff.markHorizonSlots) = horizon ∧
          t.readU64 (d + EwoOff.expirySlot) = expiry ∧ t.readU64 (d + EwoOff.decaySlots) = decay ∧
          (SafeKeys d (keySources perc mkt live settle) →
            ∀ k ∈ keySources perc mkt live settle, readPubkey t (d + k.1) = readPubkey keyState k.2)) := by
  unfold handleInitEwmaOracle at h
  simp (config := { zeta := false }) only [← initWords.eq_1, ← writeEwmaConfig.eq_1] at h
  obtain ⟨⟨n, cfg, ix, progId⟩, hp, h⟩ := step_parseIxOnly h
  svm_symexec h
  obtain ⟨_, marketState, hVerified, h⟩ := step_bind h
  svm_symexec h
  replace h := skipIf h
  svm_symexec +split h
  all_goals
    obtain ⟨⟨now, _⟩, _, -, h⟩ := step_bind h
    svm_symexec +split h
  all_goals
    obtain ⟨ks, ws, hk, hw, out⟩ := initTail h
    refine ⟨n, cfg, ix, progId, ewoPda, percProg, mkt, liveFeed, _, marketState, hp, hcursor, hcursor_1,
      hcursor_2, hcursor_3, hVerified, ?_, hreq_22, hreq_16, ks, ws, now, hk, hw, out⟩
    split <;> first | exact hcursor_4 | exact absurd ‹n ≥ 6› ‹¬n ≥ 6› | rfl

end EwmaInit

end Percolator.Verify.TypedCompanionStrengthened
