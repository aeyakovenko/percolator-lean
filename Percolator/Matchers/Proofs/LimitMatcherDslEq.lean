import Percolator.Matchers.Proofs.LimitMatcherDslRef
import Percolator.Matchers.Proofs.LimitMatcherDslBytes

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Percolator.LimitMatcher.DslEq

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI Percolator Percolator.LimitMatcher
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslSubWordAndSize LeanSVM.Verify.HandlerContract

theorem unlink_store (s : SvmState) (a : UInt64) :
    s.writeU64 a (patchWordU8 (s.readU64 a) OrdOff.ocoLink OCO_NONE) = s.writeU8 (a + OrdOff.ocoLink) OCO_NONE :=
  writeU64_patch4 s a OCO_NONE

theorem slot_words : BookOff.orderStride >>> 3 = UInt64.ofNat 10 := rfl

set_option maxHeartbeats 4000000 in
/-- `zeroWords` over one order slot succeeds and leaves the three pad bytes of word 0 zero. -/
theorem zero_slot (S : Ptr) (s : SvmState) :
    ∃ t, zeroWords S 0 (UInt64.ofNat 10) s = .ok () t ∧
      t.mem (S + 5) = 0 ∧ t.mem (S + 6) = 0 ∧ t.mem (S + 7) = 0 := by
  have h := Dsl.zeroWords_bind_eq S 0 (Pure.pure ()) 10 0 (by decide)
  rw [UInt64.add_zero, bind_pure_unit] at h
  refine ⟨Contract.writeWords S s (Dsl.zeroList 0 10 0), ?_, ?_⟩
  · rw [h, LeanSVM.Verify.DslPostStage.wordStores_eq]
    rfl
  have keep : ∀ (t : SvmState) (j : UInt64), j = 8 ∨ j = 16 ∨ j = 24 ∨ j = 32 ∨ j = 40 ∨ j = 48 ∨ j = 56 ∨
      j = 64 ∨ j = 72 → ∀ k : UInt64, k = 5 ∨ k = 6 ∨ k = 7 → (t.writeU64 (S + j) 0).mem (S + k) = t.mem (S + k) := by
    intro t j hj k hk
    apply mem_writeU64_apart
    intro i hi
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rcases hk with rfl | rfl | rfl
      all_goals
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals decide
  have first : ∀ k : UInt64, k = 5 ∨ k = 6 ∨ k = 7 → (s.writeU64 (S + 0) 0).mem (S + k) = 0 := by
    intro k hk
    rw [UInt64.add_zero]
    unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
    have e : S + 4 + 1 = S + 5 ∧ S + 4 + 2 = S + 6 ∧ S + 4 + 2 + 1 = S + 7 := by
      refine ⟨?_, ?_, ?_⟩
      all_goals
        simp only [UInt64.add_assoc]
        rfl
    rw [e.2.2, e.2.1, e.1]
    have ne : ∀ i j : UInt64, i ≠ j → (S + i == S + j) = false := fun i j h =>
      beq_eq_false_iff_ne.mpr fun e => h ((UInt64.add_right_inj S).mp e)
    rcases hk with rfl | rfl | rfl
    · simp only [ne 5 7 (by decide), ne 5 6 (by decide), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [ne 6 7 (by decide), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [beq_self_eq_true, ↓reduceIte]
      rfl
  have all : ∀ k : UInt64, k = 5 ∨ k = 6 ∨ k = 7 → (Contract.writeWords S s (Dsl.zeroList 0 10 0)).mem (S + k) = 0 := by
    intro k hk
    simp only [Dsl.zeroList, Contract.writeWords, List.foldl, UInt64.zero_add, UInt64.reduceAdd]
    rw [keep _ 72 (by simp) k hk, keep _ 64 (by simp) k hk, keep _ 56 (by simp) k hk, keep _ 48 (by simp) k hk,
      keep _ 40 (by simp) k hk, keep _ 32 (by simp) k hk, keep _ 24 (by simp) k hk, keep _ 16 (by simp) k hk,
      keep _ 8 (by simp) k hk]
    exact first k hk
  exact ⟨all 5 (by simp), all 6 (by simp), all 7 (by simp)⟩

/-- After zeroing a slot, the DSL's one-word header write is the reference's five byte stores. -/
theorem order_header {β : Type} (S : Ptr) (ot mib fl oco : UInt8) (k : SolanaM β) :
    (zeroWords S 0 (UInt64.ofNat 10) >>= fun _ => storeU64 S 0 (Dsl.orderWord0 ot mib fl oco) >>= fun _ => k) =
    (zeroWords S 0 (UInt64.ofNat 10) >>= fun _ => storeU8 S 0 1 >>= fun _ => storeU8 S 1 ot >>= fun _ =>
      storeU8 S 2 mib >>= fun _ => storeU8 S 3 fl >>= fun _ => storeU8 S 4 oco >>= fun _ => k) := by
  funext s
  obtain ⟨t, hz, h5, h6, h7⟩ := zero_slot S s
  show SolanaM.bind _ _ s = SolanaM.bind _ _ s
  unfold SolanaM.bind
  rw [hz]
  simp only [storeU8_bind_app, storeU64_bind_app, UInt64.add_zero]
  rw [writeU64_order t S ot mib fl oco h5 h6 h7]

/-- The pre-state reads that decide whether clearing `slot` rewrites an OCO partner. -/
def unlinkRun (d : Ptr) (slot : UInt64) : SolanaM Dsl.Unlink := do
  let none : Dsl.Unlink := ⟨false, 0, 0⟩
  if (← loadU8 d (Dsl.slotOff slot + OrdOff.active)) != 0 then
    let j := (← loadU8 d (Dsl.slotOff slot + OrdOff.ocoLink)).toUInt64
    if j < MAX_ORDERS && j != slot then
      let pa ← loadU8 d (Dsl.slotOff j + OrdOff.active)
      let po ← loadU8 d (Dsl.slotOff j + OrdOff.ocoLink)
      if pa != 0 && po.toUInt64 == slot then
        return ⟨true, Dsl.slotOff j, ← loadU64 d (Dsl.slotOff j)⟩
      else return none
    else return none
  else return none

theorem unlinkQuery_run {ι : Type} {l : Nat} (i : ι) (slot : UInt64) (p : Query.Cursor ι) :
    (Dsl.unlinkQuery (l := l) i slot).run p = unlinkRun (AccountView.dataPtr (p.slot i)) slot := rfl

theorem clearOrderSlot_bind {β : Type} (d : Ptr) (slot : UInt64) (k : Unit → SolanaM β) :
    (clearOrderSlot d slot >>= k) = (unlinkRun d slot >>= fun u =>
      if u.hit = true then
        storeU64 d u.off (patchWordU8 u.w0 OrdOff.ocoLink OCO_NONE) >>= fun _ =>
          zeroWords (d + Dsl.slotOff slot) 0 (UInt64.ofNat 10) >>= k
      else zeroWords (d + Dsl.slotOff slot) 0 (UInt64.ofNat 10) >>= k) := by
  funext s
  have hs : orderPtrAt d slot = d + Dsl.slotOff slot := by
    unfold orderPtrAt Dsl.slotOff
    rw [UInt64.add_assoc]
  have hj : ∀ j : UInt64, orderPtrAt d j = d + Dsl.slotOff j := fun j => by
    unfold orderPtrAt Dsl.slotOff
    rw [UInt64.add_assoc]
  have hz : BookOff.orderStride >>> 3 = UInt64.ofNat 10 := rfl
  unfold clearOrderSlot unlinkRun
  simp only [hs, hj, hz, loadU8, loadU64, UInt64.add_assoc, sm_bind_assoc, sm_pure_bind, ite_bind_fun]
  simp only [← loadU8.eq_def, ← loadU64.eq_def, loadU8_bind_app, ite_app]
  repeat' split
  all_goals simp_all [loadU8_bind_app, loadU64_bind_app, storeU64_bind_app, storeU8_bind_app, unlink_store]

theorem clearOrderSlot_unit (d : Ptr) (slot : UInt64) :
    clearOrderSlot d slot = (unlinkRun d slot >>= fun u =>
      if u.hit = true then
        storeU64 d u.off (patchWordU8 u.w0 OrdOff.ocoLink OCO_NONE) >>= fun _ =>
          zeroWords (d + Dsl.slotOff slot) 0 (UInt64.ofNat 10)
      else zeroWords (d + Dsl.slotOff slot) 0 (UInt64.ofNat 10)) := by
  have h := clearOrderSlot_bind d slot (fun _ => (Pure.pure () : SolanaM Unit))
  simpa only [bind_pure_unit] using h

theorem handleCancelOrder_eq : handleCancelOrder = Ref.handleCancelOrder := by
  funext input s
  unfold handleCancelOrder Ref.handleCancelOrder
  simp only [LeanSVM.Verify.DslEvent.verifiedBody, unlinkQuery_run, Query.argByteAt, Query.byte, Query.word,
    Query.tag, Query.size, Query.lamports,
    Query.requireLamports, Query.same, Query.writable, Query.signer, Query.check, Query.branch,
    Key.ptr, LeanSVM.Verify.DslEvent.slot2]
  cases hP : parseStrict2 input PErr.aliasedAccounts s with
  | err e t => simp only [Bind.bind, SolanaM.bind, hP]
  | ok r t =>
    obtain ⟨ctx, owner, ix, progId⟩ := r
    have hB : ∀ {β : Type} (f : _ → SolanaM β), (parseStrict2 input PErr.aliasedAccounts >>= f) s =
        f (ctx, owner, ix, progId) t := fun f => by
      show SolanaM.bind _ f s = _
      unfold SolanaM.bind
      rw [hP]
    rw [hB, hB]
    refine congrFun ?_ t
    simp only [clearOrderSlot_unit, unlinkRun, Dsl.slotOff]
    simp only [sm_bind_assoc, sm_pure_bind, query_pure_run, gt_iff_lt, UInt64.lt_irrefl, ↓reduceIte, ite_bind_fun,
      loadU8, loadU32, loadU64, storeU8, storeU64, UInt64.add_assoc, bind_pure_unit, Bool.false_eq_true]
    try rfl

set_option maxHeartbeats 4000000 in
theorem handleCrankTrailing_eq : handleCrankTrailing = Ref.handleCrankTrailing := by
  funext input s
  unfold handleCrankTrailing Ref.handleCrankTrailing
  simp only [LeanSVM.Verify.DslEvent.verifiedBody, Query.argByteAt, Query.byte, Query.word, Query.check,
    LeanSVM.Verify.DslEvent.slot2]
  cases hP : parseStrict2 input PErr.aliasedAccounts s with
  | err e t => simp only [Bind.bind, SolanaM.bind, hP]
  | ok r t =>
    obtain ⟨ctx, mkt, ix, progId⟩ := r
    have hB : ∀ {β : Type} (f : _ → SolanaM β), (parseStrict2 input PErr.aliasedAccounts >>= f) s =
        f (ctx, mkt, ix, progId) t := fun f => by
      show SolanaM.bind _ f s = _
      unfold SolanaM.bind
      rw [hP]
    rw [hB, hB]
    refine congrFun ?_ t
    simp only [sm_bind_assoc, sm_pure_bind, ge_iff_le, UInt64.zero_le, decide_true, require_true, query_pure_run,
      orderPtrAt, loadU8, loadU64, storeU64, UInt64.add_assoc]
    repeat' (refine bind_congr_fun _ _ _ fun _ => ?_)
    repeat' split
    all_goals simp_all [sm_bind_assoc, sm_pure_bind, bind_pure_unit]

theorem header_store (s : SvmState) (a : UInt64) :
    s.writeU64 a MAGIC_MRET.toUInt64 = (s.writeU32 a MAGIC_MRET).writeU32 (a + 4) 0 := rfl

theorem header_tail (d : Ptr) (r : UInt64) :
    (storeU64 d BookOff.magic MAGIC_MRET.toUInt64 >>= fun _ => storeU64 d BookOff.seq r >>= fun _ => Pure.pure ()) =
    (storeU32 d BookOff.magic MAGIC_MRET >>= fun _ => storeU32 d BookOff.status 0 >>= fun _ =>
      storeU64 d BookOff.seq r) := by
  funext s
  have h : d + BookOff.status = d + BookOff.magic + 4 := by
    rw [UInt64.add_assoc]
    rfl
  show SvmStep.ok () ((s.writeU64 (d + BookOff.magic) MAGIC_MRET.toUInt64).writeU64 (d + BookOff.seq) r) =
    SvmStep.ok () (((s.writeU32 (d + BookOff.magic) MAGIC_MRET).writeU32 (d + BookOff.status) 0).writeU64
      (d + BookOff.seq) r)
  rw [h, header_store]

set_option maxHeartbeats 4000000 in
theorem handleFillOrders_eq : handleFillOrders = Ref.handleFillOrders := by
  funext input s
  unfold handleFillOrders Ref.handleFillOrders
  simp only [LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Verify.DslEvent.slot3]
  cases hP : parseStrict3 input PErr.aliasedAccounts s with
  | err e t => simp only [Bind.bind, SolanaM.bind, hP]
  | ok r t =>
    obtain ⟨ctx, sysvarIx, lpPfl, ix, progId⟩ := r
    have hB : ∀ {β : Type} (f : _ → SolanaM β), (parseStrict3 input PErr.aliasedAccounts >>= f) s =
        f (ctx, sysvarIx, lpPfl, ix, progId) t := fun f => by
      show SolanaM.bind _ f s = _
      unfold SolanaM.bind
      rw [hP]
    rw [hB, hB]
    refine congrFun ?_ t
    simp only [sm_bind_assoc, sm_pure_bind, ge_iff_le, UInt64.zero_le, decide_true, require_true, query_pure_run,
      header_tail]

/-- `order_header` in the fully normalized form of the unrolled handlers. -/
theorem order_header_raw {β : Type} (d slot : UInt64) (ot mib fl oco : UInt8) (k : SolanaM β) :
    let S := d + (BookOff.ordersBase + slot * BookOff.orderStride)
    let at_ := fun o => d + (BookOff.ordersBase + (slot * BookOff.orderStride + o))
    (zeroWords S 0 (UInt64.ofNat 10) >>= fun _ => rawStoreU8 (at_ OrdOff.active) 1 >>= fun _ =>
      rawStoreU8 (at_ OrdOff.orderType) ot >>= fun _ => rawStoreU8 (at_ OrdOff.makerIsBuy) mib >>= fun _ =>
      rawStoreU8 (at_ OrdOff.flags) fl >>= fun _ => rawStoreU8 (at_ OrdOff.ocoLink) oco >>= fun _ => k) =
    (zeroWords S 0 (UInt64.ofNat 10) >>= fun _ => rawStoreU64 S (Dsl.orderWord0 ot mib fl oco) >>= fun _ => k) := by
  intro S at_
  have h := order_header S ot mib fl oco k
  have e : ∀ o : UInt64, at_ o = S + o := fun o => by
    show d + (BookOff.ordersBase + (slot * BookOff.orderStride + o)) =
      d + (BookOff.ordersBase + slot * BookOff.orderStride) + o
    simp only [UInt64.add_assoc]
  have h0 : S + 0 = S := UInt64.add_zero S
  simp only [storeU8, storeU64, h0] at h
  simp only [e, OrdOff.active, OrdOff.orderType, OrdOff.makerIsBuy, OrdOff.flags, OrdOff.ocoLink, h0]
  exact h.symm

/-- A single-byte `ocoLink` store is the lane-4 rewrite of the slot's header word. -/
theorem link_store_raw (d slot : UInt64) (v : UInt8) :
    (rawStoreU8 (d + (BookOff.ordersBase + (slot * BookOff.orderStride + OrdOff.ocoLink))) v : SolanaM Unit) =
    (SolanaM.bind (rawLoadU64 (d + (BookOff.ordersBase + slot * BookOff.orderStride))) fun w =>
      rawStoreU64 (d + (BookOff.ordersBase + slot * BookOff.orderStride)) (patchWordU8 w OrdOff.ocoLink v)) := by
  funext s
  have e : d + (BookOff.ordersBase + (slot * BookOff.orderStride + OrdOff.ocoLink)) =
      d + (BookOff.ordersBase + slot * BookOff.orderStride) + OrdOff.ocoLink := by
    simp only [UInt64.add_assoc]
  rw [e]
  exact congrArg (SvmStep.ok ()) (writeU64_patch4 s _ v).symm

set_option maxHeartbeats 4000000 in
theorem handlePlaceOrder_eq : handlePlaceOrder = Ref.handlePlaceOrder := by
  funext input s
  unfold handlePlaceOrder Ref.handlePlaceOrder
  simp only [LeanSVM.Verify.DslEvent.verifiedBody, unlinkQuery_run, LeanSVM.Verify.VerifiedHandler.AccountSpec.check,
    Query.argByteAt, Query.argAt, Query.byte, Query.word, Query.tag, Query.size, Query.lamports,
    Query.requireLamports, Query.same, Query.writable,
    Query.signer, Query.check, Query.branch, Key.ptr, LeanSVM.Verify.DslEvent.slot2]
  cases hP : parseStrict2 input PErr.aliasedAccounts s with
  | err e t => simp only [Bind.bind, SolanaM.bind, hP]
  | ok r t =>
    obtain ⟨ctx, owner, ix, progId⟩ := r
    have hB : ∀ {β : Type} (f : _ → SolanaM β), (parseStrict2 input PErr.aliasedAccounts >>= f) s =
        f (ctx, owner, ix, progId) t := fun f => by
      show SolanaM.bind _ f s = _
      unfold SolanaM.bind
      rw [hP]
    rw [hB, hB]
    refine congrFun ?_ t
    simp only [clearOrderSlot_bind, unlinkRun, Dsl.slotOff]
    simp only [sm_bind_assoc, sm_pure_bind, ge_iff_le, UInt64.zero_le, decide_true, require_true, query_pure_run,
      gt_iff_lt, UInt64.lt_irrefl, ↓reduceIte, ite_bind_fun, loadU8, loadU32, loadU64, storeU8, storeU64,
      orderPtrAt, UInt64.add_assoc, bind_pure_unit, Bool.false_eq_true]
    simp only [order_header_raw, sm_bind_assoc, sm_pure_bind]
    simp only [Dsl.orderWord0]
    repeat' (first
      | with_reducible rfl
      | (refine bind_congr_fun _ _ _ fun _ => ?_)
      | (refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)))
    -- The read and write sides of the back-link branch split separately, so the mixed cases are contradictory.
    all_goals (try contradiction)
    all_goals (simp only [*, ↓reduceIte, Bool.false_eq_true, link_store_raw])
    all_goals rfl

end Percolator.LimitMatcher.DslEq
