import Percolator.Verify.TypedOracleAmmSpecs
import Percolator.Verify.TypedMatcherSpecs
import Percolator.Verify.TypedCompanionFixes
import Percolator.Verify.TypedReduceOnlyAdmission
import LeanSVM.Verify.PeelFrameAuto
namespace Percolator.Verify.TypedCompanionStrengthened
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open LeanSVM.CPI LeanSVM.Math Percolator
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LimitMatcher
private def OrderBytes (d x : Ptr) : Prop := d.toNat + 256 ≤ x.toNat ∧ x.toNat < d.toNat + 896
private theorem orderAddr {d j : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS) :
    (orderPtrAt d j).toNat = d.toNat + 256 + j.toNat * 80 ∧ j.toNat < 8 := by
  have h := UInt64.lt_iff_toNat_lt.mp hj
  simp only [orderPtrAt, BookOff.ordersBase, BookOff.orderStride, MAX_ORDERS, UInt64.toNat_add,
    UInt64.toNat_mul, UInt64.reduceToNat] at h ⊢
  omega
private theorem orderIn {d j off w : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS)
    (ho : off.toNat + w.toNat ≤ 80) (hw : 0 < w.toNat) : (orderPtrAt d j + off).toNat + w.toNat ≤ 2 ^ 64 ∧
    ∀ x, inSpan (orderPtrAt d j + off) w x → OrderBytes d x := by
  obtain ⟨a, n⟩ := orderAddr hd hj
  have e : (orderPtrAt d j + off).toNat = d.toNat + 256 + j.toNat * 80 + off.toNat := by
    rw [UInt64.toNat_add, a, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, fun x hx => ?_⟩
  simp only [inSpan, OrderBytes] at hx ⊢
  omega
private theorem orderByte {d j off : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS) (ho : off.toNat < 80)
    (v : UInt8) : WritesWithin (OrderBytes d) (storeU8 (orderPtrAt d j) off v) :=
  (WritesWithin.storeU8 _ _ v).weaken (orderIn hd hj (w := 1) ho (by decide)).2
private theorem orderWord {d j off : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS)
    (ho : off.toNat + 8 ≤ 80) (v : UInt64) : WritesWithin (OrderBytes d) (storeU64 (orderPtrAt d j) off v) :=
  have o := orderIn hd hj (w := 8) ho (by decide)
  (WritesWithin.storeU64 _ _ v o.1).weaken o.2
private theorem guardFrame {m : SolanaM Unit} {R : UInt64 → Prop} {c : Bool} {e : UInt64}
    (h : c = true → WritesWithin R m) : WritesWithin R (SolanaM.require c e >>= fun _ => m) :=
  fun s _ t run => h (bind_require_ok run).1 s () t (bind_require_ok run).2
private theorem readFrame {α : Type} {R : UInt64 → Prop} {m : SolanaM α} [SvmPeel.PureOp m] : WritesWithin R m :=
  WritesWithin.of_pureM_any _ (SvmPeel.PureOp.pureM (m := m))
private theorem clearSlotFrame {d j : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS) :
    WritesWithin (OrderBytes d) (clearOrderSlot d j) := by
  have o := orderIn hd hj (off := 0) (w := 80) (by decide) (by decide)
  have zero : WritesWithin (OrderBytes d) (zeroWords (orderPtrAt d j) 0 10) :=
    (WritesWithin.zeroWords _ 0 10 o.1 (by decide)).weaken o.2
  intro s _ t h
  unfold clearOrderSlot at h
  svm_symexec +split h
  all_goals first
    | exact zero _ () _ hzero
    | apply memEqOutside_trans (zero _ () _ hzero)
      apply orderByte (off := OrdOff.ocoLink) hd hc_1.1 (by decide) OCO_NONE s ()
      exact (storeU8_ok_iff ..).mpr hs₁
private theorem clearAllFrame {d : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (i : UInt64) :
    WritesWithin (OrderBytes d) (clearAllOrdersLoop d i) := by
  induction i using clearAllOrdersLoop.induct with
  | case1 i hi ih =>
    rw [clearAllOrdersLoop, dite_eq_left hi]
    exact WritesWithin.seqRight (clearSlotFrame hd hi) ih
  | case2 i hi =>
    rw [clearAllOrdersLoop, dite_eq_right hi]
    exact WritesWithin.pure _ _
/-- The three owner operations share the same authentication and preserve all pinned book keys. -/
theorem limitMatcher_place_and_cancel_require_owner_signer
    {input : Ptr} {s t : SvmState} {ctx owner : AccountView} {ix : LeanSVM.ByteSlice}
    {prog : Ptr} (parsed : parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, owner, ix, prog) s)
    (hd : ctx.dataPtr.toNat + 896 ≤ 2 ^ 64)
    (run : handlePlaceOrder input s = .ok () t ∨ handleCancelOrder input s = .ok () t ∨
    handleCancelAll input s = .ok () t) : s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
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
      exact readPubkey_eq_of_mem_eq_outside (by omega) out.2.2 fun x hx h => by
        simp only [inSpan, OrderBytes, UInt64.reduceToNat] at hx h
        omega
    exact ⟨out.1, out.2.1, fun x hx => out.2.2 x (fun h => absurd h.1 (Nat.not_le.mpr hx)),
      key _ (by decide), key _ (by decide), key _ (by decide)⟩
  rcases run with h | h | h
  all_goals
    first | unfold handlePlaceOrder at h | unfold handleCancelOrder at h | unfold handleCancelAll at h
    svm_symexec h
    cases parsed.symm.trans hparse
    refine ⟨by assumption, by assumption, ?_⟩
  · refine (?_ : WritesWithin (OrderBytes ctx.dataPtr) _) s () t h
    repeat' first
      | with_reducible apply WritesWithin.seqRight (clearSlotFrame hd ?_)
      | with_reducible exact WritesWithin.pure _ _
      | with_reducible apply WritesWithin.ite
        all_goals intro _
      | with_reducible apply guardFrame
        intro _
      | with_reducible apply WritesWithin.seqRight (orderByte hd ?_ ?_ _)
      | with_reducible apply WritesWithin.seqRight (orderWord hd ?_ ?_ _)
      | with_reducible apply orderByte hd ?_ ?_ _
      | with_reducible apply WritesWithin.bind readFrame
        intro _
    all_goals first | decide | assumption | simp_all
  · exact clearSlotFrame hd hreq_7 s () t h
  · exact clearAllFrame hd 0 s () t h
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
/-- First partial fill of a stop/take-profit/trailing order latches `OrdFlag.triggered`, then commits. -/
def latchCommit (d q slot mid rem fill price now : UInt64) (typ fl : UInt8) (stop : Bool) : SolanaM Bool := do
  let order := orderPtrAt d slot
  let isTriggered : Bool := (fl &&& OrdFlag.triggered) != 0
  let left := rem - fill
  if left > 0 && !isTriggered && stop then
    storeU8 order OrdOff.flags (fl ||| OrdFlag.triggered)
  ocoCommit d q slot mid rem fill price now typ
private theorem latchPeel {d q slot mid rem fill price now : UInt64} {typ fl : UInt8} {stop : Bool} {s t : SvmState}
    (h : latchCommit d q slot mid rem fill price now typ fl stop s = .ok true t) :
    ∃ s1, ocoCommit d q slot mid rem fill price now typ s1 = .ok true t := by
  unfold latchCommit at h
  by_cases hc : (rem - fill > 0 && !((fl &&& OrdFlag.triggered) != 0) && stop) = true
  · obtain ⟨_, st, _, h⟩ := (bind_ok_iff ..).mp (by simpa [hc] using h)
    exact ⟨st, h⟩
  · exact ⟨s, by simpa [hc] using h⟩
private theorem noEarlyFalse {c : Prop} [Decidable c] {m : SolanaM Bool} {s t : SvmState}
    (h : (if c then pure false else m) s = .ok true t) : ¬ c ∧ m s = .ok true t := by
  simpa [do_ite_ok_iff, pure_ok_iff] using h
private theorem fillDone {d q j mid now rem fill price : UInt64} {typ fl : UInt8} {stop : Bool} {s before t : SvmState}
    (act : s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0)
    (h : (if (fill == 0) = true then pure false else latchCommit d q j mid rem fill price now typ fl stop)
      before = .ok true t) :
    ∃ before rem fill price typ, s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0 ∧ fill ≠ 0 ∧
    ocoCommit d q j mid rem fill price now typ before = .ok true t :=
  let ⟨s1, c⟩ := latchPeel (noEarlyFalse h).2
  ⟨s1, rem, fill, price, typ, act, fun e => (noEarlyFalse h).1 (beq_iff_eq.mpr e), c⟩
private theorem fillCommit {d o q j now : UInt64} {s t : SvmState}
    (h : tryFillOrderSlot d o q j now s = .ok true t) : ∃ before rem fill price typ,
    s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0 ∧ fill ≠ 0 ∧
    ocoCommit d q j (s.readU64 (o + 8)) rem fill price now typ before = .ok true t := by
  obtain ⟨act, h⟩ := noEarlyFalse h
  replace act := fun e => act (beq_iff_eq.mpr e)
  repeat' first
    | exact fillDone act h
    | exact False.elim (Bool.noConfusion ((pure_ok_iff ..).mp h).1)
    | replace h := (noEarlyFalse h).2
    | obtain ⟨_, _, _, h⟩ := step_bind h
    | obtain ⟨_, h⟩ | ⟨_, h⟩ := (do_ite_ok_iff ..).mp h
private theorem subMin (r f : UInt64) : (r - (if f < r then f else r)).toNat = r.toNat - min f.toNat r.toNat := by
  split
  all_goals svm_u64_arith
theorem limitMatcher_oco_sync_reduces_sibling {d o q j now : UInt64} {s t : SvmState}
    (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS) (hq : q.toNat + 16 ≤ 144)
    (h : tryFillOrderSlot d o q j now s = .ok true t) : ∃ before rem fill price typ,
    ocoCommit d q j (s.readU64 (o + 8)) rem fill price now typ before = .ok true t ∧
    s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0 ∧ 0 < fill.toNat ∧
    let sib := (before.readU8 (orderPtrAt d j + OrdOff.ocoLink)).toUInt64
    let p := orderPtrAt d sib
    let r := before.readU64 (p + OrdOff.remainingQty)
    sib < MAX_ORDERS → sib ≠ j → before.readU8 (p + OrdOff.active) ≠ 0 →
    before.readU64 (p + OrdOff.marketId) = s.readU64 (o + 8) → t.readU64 (d + (q + 8)) = fill ∧
    (t.readU64 (p + OrdOff.remainingQty)).toNat = r.toNat - min fill.toNat r.toNat ∧
    (r ≤ fill → t.readU64 (p + OrdOff.remainingQty) = 0 ∧ t.readU8 (p + OrdOff.active) = 0) := by
  obtain ⟨u, rem, fill, price, typ, hu, hf, commit⟩ := fillCommit h
  refine ⟨u, rem, fill, price, typ, commit, hu, Nat.pos_of_ne_zero (fun hn => hf (UInt64.toNat_inj.mp hn)), ?_⟩
  dsimp only
  intro hs hn ha hm
  unfold ocoCommit at commit
  svm_symexec +split commit
  all_goals
    generalize (u.readU8 (orderPtrAt d j + OrdOff.ocoLink)).toUInt64 = sib at *
    obtain ⟨aJ, nJ⟩ := orderAddr hd hj
    obtain ⟨aS, nS⟩ := orderAddr hd hs
    have hne : sib.toNat ≠ j.toNat := fun e => hn (UInt64.toNat_inj.mp e)
    have sep : (orderPtrAt d sib).toNat + 80 ≤ (orderPtrAt d j).toNat ∨
        (orderPtrAt d j).toNat + 80 ≤ (orderPtrAt d sib).toNat := by omega
    have bS : d.toNat + 256 ≤ (orderPtrAt d sib).toNat ∧ (orderPtrAt d sib).toNat + 80 ≤ d.toNat + 896 := by omega
    clear aJ aS nJ nS hne
    generalize orderPtrAt d sib = ps at *
    first
      | exact absurd ⟨fun e => ha ((Eq.symm (by svm_frame_close)).trans e), (by svm_frame_close : _ = _).trans hm⟩ hc_2
      | let witness {st : SvmState} (_ : st.readU8 (ps + OrdOff.active) ≠ 0) := st
        have eR : (witness hc_2.1).readU64 (ps + OrdOff.remainingQty) = u.readU64 (ps + OrdOff.remainingQty) := by
          dsimp only [witness]
          svm_frame_close
        dsimp only [witness] at eR
        simp only [eR] at *
        generalize u.readU64 (ps + OrdOff.remainingQty) = r at *
        refine ⟨by svm_frame_close, ?_, fun hr => ?_⟩
        · rw [show t.readU64 (ps + OrdOff.remainingQty) = r - (if fill < r then fill else r) by svm_frame_close, subMin]
        · have z : r - (if fill < r then fill else r) = 0 := by simp [UInt64.not_lt.mpr hr]
          first | exact absurd z hc_3 | exact ⟨(by svm_frame_close : _ = _).trans z, by svm_frame_close⟩
private theorem ocoCommit_order_frame {d q j mid rem fill price now : UInt64} {typ : UInt8} {before t : SvmState}
    (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS) (hq : q.toNat + 16 ≤ 144)
    (h : ocoCommit d q j mid rem fill price now typ before = .ok true t) :
    t.readU8 (orderPtrAt d j + OrdOff.flags) = before.readU8 (orderPtrAt d j + OrdOff.flags) ∧
    t.readU64 (orderPtrAt d j + OrdOff.remainingQty) = rem - fill := by
  unfold ocoCommit at h
  svm_symexec +split h
  all_goals
    obtain ⟨aJ, nJ⟩ := orderAddr hd hj
    generalize (before.readU8 (orderPtrAt d j + OrdOff.ocoLink)).toUInt64 = sib at *
    try
      have hsn : sib < MAX_ORDERS ∧ sib ≠ j := by assumption
      obtain ⟨aS, nS⟩ := orderAddr hd hsn.1
      have hne : sib.toNat ≠ j.toNat := fun e => hsn.2 (UInt64.toNat_inj.mp e)
      have sep : (orderPtrAt d sib).toNat + 80 ≤ (orderPtrAt d j).toNat ∨
          (orderPtrAt d j).toNat + 80 ≤ (orderPtrAt d sib).toNat := by omega
      have bS : d.toNat + 256 ≤ (orderPtrAt d sib).toNat ∧ (orderPtrAt d sib).toNat + 80 ≤ d.toNat + 896 := by omega
      clear aS nS hne
      generalize orderPtrAt d sib = ps at *
    have bJ : d.toNat + 256 ≤ (orderPtrAt d j).toNat ∧ (orderPtrAt d j).toNat + 80 ≤ d.toNat + 896 := by omega
    clear aJ nJ
    generalize orderPtrAt d j = pj at *
    exact ⟨by svm_frame_close, by svm_frame_close⟩
private theorem fillDoneL {d q j mid now rem fill price : UInt64} {typ fl : UInt8} {stop : Bool}
    {before t : SvmState} (hs : stop = true)
    (h : (if (fill == 0) = true then pure false else latchCommit d q j mid rem fill price now typ fl stop) before =
      .ok true t) : ∃ before fill price typ, latchCommit d q j mid rem fill price now typ fl true before = .ok true t :=
  by
    subst hs
    exact ⟨before, fill, price, typ, (noEarlyFalse h).2⟩
open Lean Elab Tactic Meta in
local elab "cont_ite " h:ident : tactic => withMainContext do
  let some (_, lhs, _) := (← instantiateMVars (← getLocalDeclFromUserName h.getId).type).eq? | throwError "ci"
  if (← whnfCore lhs.appFn!).isAppOf ``ite then
    evalTactic (← `(tactic| (replace $h:ident := (noEarlyFalse $h).2)))
  else throwError "ci: not ite"
local macro "fill_loop " h:ident : tactic => `(tactic| repeat' first
  | exact fillDoneL (by decide) $h
  | exact False.elim (Bool.noConfusion ((pure_ok_iff ..).mp $h).1)
  | cont_ite $h
  | obtain ⟨_, _, _, $h:ident⟩ := (bind_ok_iff ..).mp $h
  | obtain ⟨_, $h:ident⟩ | ⟨_, $h:ident⟩ := (do_ite_ok_iff ..).mp $h)
private theorem fillCommitL {d o q j now : UInt64} {s t : SvmState}
    (h : tryFillOrderSlot d o q j now s = .ok true t)
    (hk : s.readU8 (orderPtrAt d j + OrdOff.orderType) = OrdType.stopLoss ∨
      s.readU8 (orderPtrAt d j + OrdOff.orderType) = OrdType.takeProfit ∨
      s.readU8 (orderPtrAt d j + OrdOff.orderType) = OrdType.trailingStop) :
    ∃ before fill price typ,
    latchCommit d q j (s.readU64 (o + 8)) (s.readU64 (orderPtrAt d j + OrdOff.remainingQty)) fill price now typ
      (s.readU8 (orderPtrAt d j + OrdOff.flags)) true before = .ok true t := by
  unfold tryFillOrderSlot at h
  repeat (first | svm_peel_step_ext h | cont_ite h)
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  have h := TypedCompanionSuite.optionalFillChecks h
  have e1 : (OrdType.stopLoss == OrdType.limit) = false := by decide
  have e2 : (OrdType.takeProfit == OrdType.limit) = false := by decide
  have e3 : (OrdType.takeProfit == OrdType.stopLoss) = false := by decide
  have e4 : (OrdType.trailingStop == OrdType.limit) = false := by decide
  have e5 : (OrdType.trailingStop == OrdType.stopLoss) = false := by decide
  have e6 : (OrdType.trailingStop == OrdType.takeProfit) = false := by decide
  rcases hk with hT | hT | hT
  · simp only [hT, e1, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h
    fill_loop h
  · simp only [hT, e2, e3, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h
    fill_loop h
  · simp only [hT, e4, e5, e6, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h
    fill_loop h
/-- The first partial fill of an untriggered stop/take-profit/trailing order persists the
`OrdFlag.triggered` latch in the book. -/
theorem tryFillOrderSlot_partial_stop_latches_triggered {d o q j now : UInt64} {s t : SvmState}
    (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS) (hq : q.toNat + 16 ≤ 144)
    (h : tryFillOrderSlot d o q j now s = .ok true t)
    (hu : s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.triggered = 0)
    (hk : s.readU8 (orderPtrAt d j + OrdOff.orderType) = OrdType.stopLoss ∨
      s.readU8 (orderPtrAt d j + OrdOff.orderType) = OrdType.takeProfit ∨
      s.readU8 (orderPtrAt d j + OrdOff.orderType) = OrdType.trailingStop)
    (hpart : t.readU64 (orderPtrAt d j + OrdOff.remainingQty) ≠ 0) :
    t.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.triggered ≠ 0 := by
  obtain ⟨b, fill, price, typ, hl⟩ := fillCommitL h hk
  unfold latchCommit at hl
  by_cases hc : (s.readU64 (orderPtrAt d j + OrdOff.remainingQty) - fill > 0 &&
      !((s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.triggered) != 0) && true) = true
  · obtain ⟨_, st, hst, hrest⟩ := (bind_ok_iff ..).mp (by simpa [hc] using hl)
    obtain ⟨hf, _⟩ := ocoCommit_order_frame hd hj hq hrest
    rw [hf, (storeU8_ok_iff ..).mp hst, readU8_writeU8_same]
    generalize s.readU8 (orderPtrAt d j + OrdOff.flags) = x
    revert x
    decide
  · exfalso
    have hr := (ocoCommit_order_frame hd hj hq (by simpa [hc] using hl)).2
    apply hc
    have hpos : (s.readU64 (orderPtrAt d j + OrdOff.remainingQty) - fill > 0) = true := by
      rw [← hr]
      simpa [UInt64.pos_iff_ne_zero] using hpart
    simp [hpos, hu]
private theorem placeTail {d slot : UInt64} {ty mk fl oco : UInt8} {mid lim trig rem exp pa : UInt64}
    {s t : SvmState} (hd : d.toNat + 896 ≤ 2 ^ 64) (hs : slot < MAX_ORDERS)
    (ho : oco ≠ OCO_NONE → oco.toUInt64 < MAX_ORDERS ∧ oco.toUInt64 ≠ slot)
    (h : (clearOrderSlot d slot >>= fun _ => do
      let op := orderPtrAt d slot
      storeU8 op OrdOff.active 1
      storeU8 op OrdOff.orderType ty
      storeU8 op OrdOff.makerIsBuy (if mk != 0 then 1 else 0)
      storeU8 op OrdOff.flags (fl &&& 0x1F)
      storeU8 op OrdOff.ocoLink oco
      storeU64 op OrdOff.marketId mid
      storeU64 op OrdOff.limitPrice lim
      storeU64 op OrdOff.triggerPrice trig
      storeU64 op OrdOff.remainingQty rem
      storeU64 op OrdOff.expirySlot exp
      storeU64 op OrdOff.paramA pa
      storeU64 op OrdOff.lastFillSlot 0
      if oco != OCO_NONE then
        storeU8 (orderPtrAt d oco.toUInt64) OrdOff.ocoLink slot.toUInt8) s = .ok () t) :
    t.readU8 (orderPtrAt d slot + OrdOff.flags) = fl &&& 0x1F := by
  obtain ⟨_, s1, _, h⟩ := (bind_ok_iff ..).mp h
  svm_symexec +split h
  all_goals
    obtain ⟨aJ, nJ⟩ := orderAddr hd hs
    try
      have hsn := ho (by assumption)
      generalize oco.toUInt64 = sib at *
      obtain ⟨aS, nS⟩ := orderAddr hd hsn.1
      have hne : sib.toNat ≠ slot.toNat := fun e => hsn.2 (UInt64.toNat_inj.mp e)
      have sep : (orderPtrAt d sib).toNat + 80 ≤ (orderPtrAt d slot).toNat ∨
          (orderPtrAt d slot).toNat + 80 ≤ (orderPtrAt d sib).toNat := by omega
      have bS : d.toNat + 256 ≤ (orderPtrAt d sib).toNat ∧ (orderPtrAt d sib).toNat + 80 ≤ d.toNat + 896 := by
        omega
      clear aS nS hne
      generalize orderPtrAt d sib = ps at *
    have bJ : d.toNat + 256 ≤ (orderPtrAt d slot).toNat ∧ (orderPtrAt d slot).toNat + 80 ≤ d.toNat + 896 := by
      omega
    clear aJ nJ
    generalize orderPtrAt d slot = pj at *
    svm_frame_close
/-- Callers can never forge `OrdFlag.triggered`: `PlaceOrder` stores `flags &&& 0x1F`, so bit 5 is always clear on a
freshly placed order. -/
theorem placeOrder_clears_triggered_flag {input : Ptr} {s t : SvmState} {ctx owner : AccountView}
    {ix : LeanSVM.ByteSlice} {prog : Ptr}
    (parsed : parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, owner, ix, prog) s)
    (hd : ctx.dataPtr.toNat + 896 ≤ 2 ^ 64) (h : handlePlaceOrder input s = .ok () t) :
    let slot := (s.readU8 (ix.ptr + 1)).toUInt64
    t.readU8 (orderPtrAt ctx.dataPtr slot + OrdOff.flags) = s.readU8 (ix.ptr + 4) &&& 0x1F ∧
    t.readU8 (orderPtrAt ctx.dataPtr slot + OrdOff.flags) &&& OrdFlag.triggered = 0 := by
  suffices out : t.readU8 (orderPtrAt ctx.dataPtr (s.readU8 (ix.ptr + 1)).toUInt64 + OrdOff.flags) =
      s.readU8 (ix.ptr + 4) &&& 0x1F by
    refine ⟨out, ?_⟩
    rw [out]
    generalize s.readU8 (ix.ptr + 4) = x
    revert x
    decide
  unfold handlePlaceOrder at h
  svm_symexec +split h
  all_goals
    cases parsed.symm.trans hparse
    refine placeTail hd hreq_7 (fun hn => ?_) h
    first
      | exact ‹(s.readU8 (ix.ptr + 5)).toUInt64 < MAX_ORDERS ∧
          (s.readU8 (ix.ptr + 5)).toUInt64 ≠ (s.readU8 (ix.ptr + 1)).toUInt64›
      | exact absurd hn ‹¬ s.readU8 (ix.ptr + 5) ≠ OCO_NONE›
open EwmaOracle EwoOff MktOff OracleAdapter TypedEwmaAndOcoSpecs
theorem ewmaAfterHoursPrice_exact {mark last now move maxStep premium decay horizon price : UInt64}
    {s t : SvmState} (room : 16 ≤ s.stackSp.toNat)
    (h : ewmaAfterHoursPrice mark last now move maxStep premium decay horizon s = .ok price t) :
    let mag := if premium > PREM_ZERO then premium - PREM_ZERO else PREM_ZERO - premium
    let step := mark.toNat * min mag.toNat (move * 100).toNat / POS_SCALE.toNat
    let raw := step * min (now.toNat - last.toNat) decay.toNat / horizon.toNat
    let nudge := UInt64.ofNat (min raw maxStep.toNat)
    0 < horizon.toNat ∧ price = if premium > PREM_ZERO then if mark + nudge ≤ MAX_PRICE then mark + nudge else MAX_PRICE
    else if mark > nudge + BPS_DEN then mark - nudge else BPS_DEN := by
  unfold ewmaAfterHoursPrice at h
  svm_symexec +split h
  all_goals
    have el : (if now > last then now - last else 0).toNat = now.toNat - last.toNat := by
      split
      all_goals u64_arith
    simp only [TypedOracleAmmSpecs.minWord, el] at hmulDiv_2 hmulDiv_2_1
    refine ⟨hmulDiv_1_1, ?_⟩
    rw [← hmulDiv_2, ← hmulDiv_2_1, ← TypedOracleAmmSpecs.minWord raw maxStep, UInt64.ofNat_toNat, hret]
    simp only [hc, ↓reduceIte]
theorem ewmaOracle_updateOracle_cpi_builder
    {cfg mkt pda prog : AccountView} {price : UInt64} {bump : UInt8} {s t : SvmState}
    (h : cpiUpdateOracle cfg mkt pda prog price bump s = .ok () t) :
    ∃ buf allocated afterOpcode afterPrice beforeInstruction afterInstruction signers ready,
    stackAlloc 280 s = .ok buf allocated ∧ storeU8 (buf + 184) 0 IxOp.updateOracle allocated = .ok () afterOpcode ∧
    storeU64 (buf + 184) 1 price afterOpcode = .ok () afterPrice ∧
    writeInstruction buf prog.keyPtr (buf + 40) 2 (buf + 184) 18 beforeInstruction = .ok () afterInstruction ∧
    writeEwoPdaSeeds (buf + 208) cfg.keyPtr bump afterInstruction = .ok signers ready ∧
    sysInvokeSignedC buf (buf + 72) 2 signers 1 ready = .ok 0 t ∧ t.cpiTrace = ready.cpiTrace ++
    [decodeCpiInvocation ready.mem buf (buf + 72) 2 signers 1 ready.callerProgramId ready.txDataAllocated
      ready.callerSlotPrivileges] := by
  obtain ⟨buf, allocated, hAlloc, h⟩ := step_bind h
  obtain ⟨_, afterOpcode, hOp, h⟩ := step_bind h
  obtain ⟨_, afterPrice, hPrice, h⟩ := step_bind h
  iterate 6 obtain ⟨_, _, _, h⟩ := step_bind h
  obtain ⟨_, afterInstruction, hIx, h⟩ := step_bind h
  obtain ⟨signers, ready, hSeeds, h⟩ := step_bind h
  have call := CpiInvokeAuto.signedCall_of_checked h
  exact ⟨buf, allocated, afterOpcode, afterPrice, _, afterInstruction, signers, ready,
    hAlloc, hOp, hPrice, hIx, hSeeds, call.run, call.trace⟩
def CrankReturn (cfg mkt pda prog : AccountView) (next curSlot : UInt64) (bump : UInt8)
    (liveAnchor : Option UInt64) (beforeCpi t : SvmState) : Prop :=
  ∃ afterCpi afterPrice afterSlot, cpiUpdateOracle cfg mkt pda prog next bump beforeCpi = .ok () afterCpi ∧
    storeU64 cfg.dataPtr ewmaPrice next afterCpi = .ok () afterPrice ∧
    storeU64 cfg.dataPtr lastCrankSlot curSlot afterPrice = .ok () afterSlot ∧
    match liveAnchor with
    | some liveP => storeU64 cfg.dataPtr lastLivePrice liveP afterSlot = .ok () t
    | none => t = afterSlot ∨ storeU8 cfg.dataPtr state STATE_TERMINATED afterSlot = .ok () t
def LiveCrankPrice (d m mark last now move maxStep rawP : UInt64)
    (empty confOk : Bool) (ready : SvmState) (next : UInt64) : Prop := let prem := ready.readU64 (m + premiumEwma)
  if rawP > 0 && confOk then
    next = computeSettleStepU64 mark (if rawP < BPS_DEN then BPS_DEN else rawP) maxStep empty
  else if empty then next = mark
  else if prem == 0 || prem == PREM_ZERO then next = mark
  else ∃ after, ewmaAfterHoursBanded d mark last now move maxStep prem
    (ready.readU64 (d + decaySlots)) (ready.readU64 (d + markHorizonSlots))
    ready = .ok next after
private theorem emptyQuote {d m mark last move now step raw next : UInt64} {empty conf : Bool}
    {s t : SvmState} (h : crankCandidate d m mark last move now step raw empty conf s = .ok next t) :
    empty = true → 0 < raw ∧ conf = true := by
  rintro rfl
  by_cases good : 0 < raw ∧ conf = true
  · exact good
  · rw [empty_crank_candidate_rejects good] at h
    contradiction
/-- The compiled crank passes the computed step to Core and persists that price. -/
theorem ewmaOracle_crank_binds_horizon_and_cpi_price
    {input : Ptr} {s t : SvmState} (h : EwmaOracle.handleCrank input s = .ok () t) :
    ∃ (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (mkt live pda prog : AccountView) (now : UInt64) (ts : UInt64)
    (clockState boundState : SvmState) (maxStep next : UInt64),
    parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok mkt s ∧
    nextCursor mkt s = .ok live s ∧ nextCursor live s = .ok pda s ∧ nextCursor pda s = .ok prog s ∧
    getClockSlotAndTs s = .ok (now, ts) clockState ∧ let d := cfg.dataPtr
    let m := dataPtr mkt
    let mark := clockState.readU64 (m + markPrice)
    let last := clockState.readU64 (m + lastOracleSlot)
    let move := clockState.readU64 (m + maxMoveBps)
    let empty := clockState.readU64 (m + oiLong) == 0 && clockState.readU64 (m + oiShort) == 0 &&
    clockState.readU64 (m + rawBasisLong) == 0 && clockState.readU64 (m + rawBasisShort) == 0
    mulDiv64 mark (if now == last + 1 && move > 1 then move >>> 1 else move)
    BPS_DEN clockState = .ok maxStep boundState ∧
    (if s.readU8 (d + state) == STATE_SETTLING then
    CrankReturn cfg mkt pda prog next now (boundState.readU8 (d + pdaBump)) none boundState t ∧
    next = computeSettleStepU64 mark (boundState.readU64 (d + settledPrice)) maxStep empty else
    ∃ rawP rawC feedState ready after confOk, parseOracleFeed live (d + liveFeed) (d + liveFeedOwner) (d + liveFeedId)
    (boundState.readU8 (d + feedKind)) ((boundState.readU8 (d + flags) &&& FLAG_PIN_LIVE_FID) != 0)
    true (boundState.readU64 (d + maxFeedAge)) now ts boundState = .ok (rawP, rawC) feedState ∧
    (rawP > 0 || !empty) = true ∧ (if rawP > 0 then do
    let maxC ← mulDiv64 rawP (boundState.readU64 (d + maxConfBps)) BPS_DEN
    return decide (rawC ≤ maxC) else pure false : SolanaM Bool) feedState = .ok confOk ready ∧
    (empty = true → 0 < rawP ∧ confOk = true) ∧
    crankCandidate d m mark last move now maxStep rawP empty confOk ready = .ok next after ∧
    CrankReturn cfg mkt pda prog next now (boundState.readU8 (d + pdaBump))
      (if rawP > 0 && confOk then some (if rawP < BPS_DEN then BPS_DEN else rawP) else none) after t ∧
    LiveCrankPrice d m mark last now move maxStep rawP empty confOk ready next) := by
  obtain ⟨⟨n, cfg, ix, progId⟩, hparse, h⟩ := step_parseIxOnly h
  svm_symexec h
  obtain ⟨⟨now, ts⟩, clockState, hc, h⟩ := step_bind h
  svm_symexec h 7
  obtain ⟨maxStep, boundState, hb, h⟩ := step_bind h
  svm_symexec h
  refine ⟨n, cfg, ix, progId, mkt, liveFeed, ewoPda, percProg, now, ts, clockState, boundState, maxStep, ?_⟩
  by_cases hs : (s.readU8 (cfg.dataPtr + state) == STATE_SETTLING) = true
  · rw [ite_eq_left hs] at h
    svm_symexec h
    obtain ⟨_, s1, h1, h⟩ := step_bind h
    obtain ⟨_, s2, h2, h⟩ := step_bind h
    obtain ⟨_, s3, h3, h⟩ := step_bind h
    refine ⟨computeSettleStepU64 (clockState.readU64 (dataPtr mkt + markPrice))
        (boundState.readU64 (cfg.dataPtr + settledPrice)) maxStep
        (clockState.readU64 (dataPtr mkt + oiLong) == 0 && clockState.readU64 (dataPtr mkt + oiShort) == 0 &&
          clockState.readU64 (dataPtr mkt + rawBasisLong) == 0 &&
          clockState.readU64 (dataPtr mkt + rawBasisShort) == 0),
      hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hc, hb, ?_⟩
    rw [ite_eq_left hs]
    refine ⟨⟨s1, s2, s3, h1, h2, h3, ?_⟩, rfl⟩
    rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inr h
    · exact Or.inl ((pure_ok_iff ..).mp h).2
  · rw [ite_eq_right hs] at h
    svm_symexec h
    obtain ⟨⟨rawP, rawC⟩, feedState, hf, h⟩ := step_bind h
    dsimp only at h
    rw [← bind_assoc, ← TypedEwmaAndOcoSpecs.ite_bind_solana] at h
    obtain ⟨confOk, ready, hConf, h⟩ := step_bind h
    obtain ⟨next, after, candidate, tail⟩ := step_bind (m := crankCandidate _ _ _ _ _ _ _ _ _ _)
      (f := fun next => do
        if !(rawP > 0 && confOk) && !_ then SolanaM.require (next != _) OErr.feedStale
        cpiUpdateOracle cfg mkt ewoPda percProg next _
        storeU64 cfg.dataPtr ewmaPrice next
        storeU64 cfg.dataPtr lastCrankSlot now
        if rawP > 0 && confOk then
          storeU64 cfg.dataPtr lastLivePrice (if rawP < BPS_DEN then BPS_DEN else rawP)) (by
          simpa only [crankCandidate, ewmaAfterHoursBanded, TypedEwmaAndOcoSpecs.md, bind_assoc,
            ite_bind_solana, pure_bind] using h)
    refine ⟨next, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hc, hb, ?_⟩
    rw [ite_eq_right hs]
    have guard := emptyQuote candidate
    refine ⟨rawP, rawC, feedState, ready, after, confOk, hf, by grind, hConf, guard, candidate, ?_, ?_⟩
    · have run := (SvmPeel.ite_jp_require_ok tail).2
      obtain ⟨_, firstStore, invoke, run⟩ := step_bind run
      obtain ⟨_, priceStore, price, run⟩ := step_bind run
      obtain ⟨_, slotStore, slot, run⟩ := step_bind run
      refine ⟨firstStore, priceStore, slotStore, invoke, price, slot, ?_⟩
      by_cases hLive : (decide (rawP > 0) && confOk) = true
      · simp only [hLive, ↓reduceIte] at run ⊢
        exact run
      · simp only [hLive] at run ⊢
        exact Or.inl ((pure_ok_iff ..).mp run).2
    · unfold crankCandidate at candidate
      unfold LiveCrankPrice
      svm_peel_branches candidate
      all_goals simp only [*, ↓reduceIte]
      all_goals first | trivial | exact ⟨after, rfl⟩
def copyKeys (d : Ptr) : List (UInt64 × Ptr) → SolanaM Unit
  | [] => pure ()
  | (off, src) :: rest => pubkeyCopy (d + off) src >>= fun _ => copyKeys d rest
def keySources (perc mkt live settle : AccountView) : List (UInt64 × Ptr) :=
  [(percProg, perc.keyPtr), (market, mkt.keyPtr), (liveFeed, live.keyPtr),
    (liveFeedOwner, live.ownerPtr), (settleFeed, settle.keyPtr), (settleFeedOwner, settle.ownerPtr)]
def SafeKeys (d : Ptr) (keys : List (UInt64 × Ptr)) : Prop := ∀ off src, (off, src) ∈ keys → src.toNat + 32 ≤ 2 ^ 64 ∧
    (src.toNat + 32 ≤ d.toNat ∨ d.toNat + 376 ≤ src.toNat)
def initWords (d age conf horizon expiry lo hi settleAge settleConf mark now decay : UInt64) : SolanaM Unit :=
  storeU64 d maxFeedAge age >>= fun _ => storeU64 d maxConfBps conf >>= fun _ =>
    storeU64 d markHorizonSlots horizon >>= fun _ => storeU64 d expirySlot expiry >>= fun _ =>
      storeU64 d minSettlePrice lo >>= fun _ => storeU64 d maxSettlePrice hi >>= fun _ =>
        storeU64 d settleMaxAge settleAge >>= fun _ => storeU64 d settleMaxConfBps settleConf >>= fun _ =>
          storeU64 d ewmaPrice mark >>= fun _ => storeU64 d settledPrice 0 >>= fun _ =>
            storeU64 d lastCrankSlot now >>= fun _ => storeU64 d decaySlots decay >>= fun _ =>
              storeU64 d lastLivePrice mark
/-- The recorded CPI argument is the final EWMA price; `ahBandBps` is immutable across cranks;
    and `lastLivePrice` updates to `liveP` iff `liveAnchor = some liveP` (fresh tight-conf live tick),
    staying untouched on after-hours fallback and `STATE_SETTLING` cranks (tied directly to the
    actual `cpiUpdateOracle` post-state `afterCpi`). -/
theorem ewmaOracle_crank_readback {cfg mkt pda prog : AccountView}
    {next curSlot : UInt64} {bump : UInt8} {liveAnchor : Option UInt64} {beforeCpi t : SvmState}
    (hd : cfg.dataPtr.toNat + 376 ≤ 2 ^ 64)
    (h : CrankReturn cfg mkt pda prog next curSlot bump liveAnchor beforeCpi t) :
    ∃ afterCpi : SvmState, cpiUpdateOracle cfg mkt pda prog next bump beforeCpi = .ok () afterCpi ∧
    t.readU64 (cfg.dataPtr + ewmaPrice) = next ∧
    t.readU64 (cfg.dataPtr + lastCrankSlot) = curSlot ∧
    t.readU16 (cfg.dataPtr + ahBandBps) = afterCpi.readU16 (cfg.dataPtr + ahBandBps) ∧
    t.readU64 (cfg.dataPtr + lastLivePrice) =
      match liveAnchor with | some p => p | none => afterCpi.readU64 (cfg.dataPtr + lastLivePrice) := by
  obtain ⟨afterCpi, afterPrice, afterSlot, hCpi, hw, hc, he⟩ := h
  have h1 : afterPrice = afterCpi.writeU64 (cfg.dataPtr + ewmaPrice) next := by
    simpa [storeU64] using hw
  have h2 : afterSlot = afterPrice.writeU64 (cfg.dataPtr + lastCrankSlot) curSlot := by
    simpa [storeU64] using hc
  subst h1
  subst h2
  have hB0 : ahBandBps.toNat = 10 := rfl
  have hE0 : ewmaPrice.toNat = 336 := rfl
  have hS0 : lastCrankSlot.toNat = 352 := rfl
  have hL0 : lastLivePrice.toNat = 368 := rfl
  have hSt0 : state.toNat = 4 := rfl
  have hB : (cfg.dataPtr + ahBandBps).toNat = cfg.dataPtr.toNat + 10 := u64_add_toNat_noWrap (by omega)
  have hE : (cfg.dataPtr + ewmaPrice).toNat = cfg.dataPtr.toNat + 336 := u64_add_toNat_noWrap (by omega)
  have hS : (cfg.dataPtr + lastCrankSlot).toNat = cfg.dataPtr.toNat + 352 := u64_add_toNat_noWrap (by omega)
  have hL : (cfg.dataPtr + lastLivePrice).toNat = cfg.dataPtr.toNat + 368 := u64_add_toNat_noWrap (by omega)
  have hSt : (cfg.dataPtr + state).toNat = cfg.dataPtr.toNat + 4 := u64_add_toNat_noWrap (by omega)
  have hU1 : (1 : UInt64).toNat = 1 := rfl
  have hU2 : (2 : UInt64).toNat = 2 := rfl
  have hU8 : (8 : UInt64).toNat = 8 := rfl
  have hBandAfterSlot :
      ((afterCpi.writeU64 (cfg.dataPtr + ewmaPrice) next).writeU64
        (cfg.dataPtr + lastCrankSlot) curSlot).readU16 (cfg.dataPtr + ahBandBps) =
      afterCpi.readU16 (cfg.dataPtr + ahBandBps) := by
    apply readU16_eq_of_memEqRange (by omega)
    intro x hx
    simp only [inSpan] at hx
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) (by
        simp only [inSpan]
        omega),
      mem_writeU64_outside_span _ _ _ _ (by omega) (by
        simp only [inSpan]
        omega)]
  have hLiveAfterSlot :
      ((afterCpi.writeU64 (cfg.dataPtr + ewmaPrice) next).writeU64
        (cfg.dataPtr + lastCrankSlot) curSlot).readU64 (cfg.dataPtr + lastLivePrice) =
      afterCpi.readU64 (cfg.dataPtr + lastLivePrice) := by
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inl (by omega)),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inl (by omega))]
  have hEwmaAfterSlot :
      ((afterCpi.writeU64 (cfg.dataPtr + ewmaPrice) next).writeU64
        (cfg.dataPtr + lastCrankSlot) curSlot).readU64 (cfg.dataPtr + ewmaPrice) = next := by
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
      SvmState.readU64_writeU64_same]
  have hSlotAfterSlot :
      ((afterCpi.writeU64 (cfg.dataPtr + ewmaPrice) next).writeU64
        (cfg.dataPtr + lastCrankSlot) curSlot).readU64 (cfg.dataPtr + lastCrankSlot) = curSlot :=
    SvmState.readU64_writeU64_same ..
  cases liveAnchor with
  | some p =>
    dsimp only at he ⊢
    have h3 : t = ((afterCpi.writeU64 (cfg.dataPtr + ewmaPrice) next).writeU64
        (cfg.dataPtr + lastCrankSlot) curSlot).writeU64 (cfg.dataPtr + lastLivePrice) p := by
      simpa [storeU64] using he
    subst h3
    refine ⟨afterCpi, hCpi, ?_, ?_, ?_, SvmState.readU64_writeU64_same ..⟩
    · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)), hEwmaAfterSlot]
    · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)), hSlotAfterSlot]
    · rw [← hBandAfterSlot]
      apply readU16_eq_of_memEqRange (by omega)
      intro x hx
      simp only [inSpan] at hx
      exact mem_writeU64_outside_span _ _ _ _ (by omega) (by
        simp only [inSpan]
        omega)
  | none =>
    dsimp only at he ⊢
    rcases he with rfl | he
    · exact ⟨afterCpi, hCpi, hEwmaAfterSlot, hSlotAfterSlot, hBandAfterSlot, hLiveAfterSlot⟩
    · have h3 : t = ((afterCpi.writeU64 (cfg.dataPtr + ewmaPrice) next).writeU64
          (cfg.dataPtr + lastCrankSlot) curSlot).writeU8 (cfg.dataPtr + state) STATE_TERMINATED := by
        simpa [storeU8] using he
      subst h3
      refine ⟨afterCpi, hCpi, ?_, ?_, ?_, ?_⟩
      · rw [readU64_writeU8_field_disj _ cfg.dataPtr ewmaPrice state _ (by decide) (by omega) (by omega),
          hEwmaAfterSlot]
      · rw [readU64_writeU8_field_disj _ cfg.dataPtr lastCrankSlot state _ (by decide) (by omega) (by omega),
          hSlotAfterSlot]
      · rw [← hBandAfterSlot]
        apply readU16_eq_of_memEqRange (by omega)
        intro x hx
        simp only [inSpan] at hx
        exact mem_writeU8_outside _ _ _ _ (by
          simp only [inSpan]
          omega)
      · rw [readU64_writeU8_field_disj _ cfg.dataPtr lastLivePrice state _ (by decide) (by omega) (by omega),
          hLiveAfterSlot]
private theorem mulDiv64_above_stack {a b denom q : UInt64} {s s' : SvmState}
    (hsp : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : mulDiv64 a b denom s = .ok q s') :
    s.stackSp.toNat - 8 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  obtain ⟨_, _, hSp', hMem⟩ := mulDiv64_ok_spec a b denom q s s' hsp h
  have hSub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := by
    rw [UInt64.toNat_sub_of_le]
    · rfl
    · exact UInt64.le_iff_toNat_le.mpr hsp
  refine ⟨?_, ?_, fun x hx => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))⟩
  · rcases hSp' with hEq | hEq
    all_goals rw [hEq]
    all_goals omega
  · rcases hSp' with hEq | hEq
    all_goals rw [hEq]
    all_goals omega
private theorem getClock_above_stack {r : UInt64 × UInt64} {s s' : SvmState}
    (hsp : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : getClockSlotAndTs s = .ok r s') :
    s.stackSp.toNat - 40 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  unfold getClockSlotAndTs at h
  svm_symexec h
  unfold MathSpecs.StackStep at hstack
  refine ⟨by omega, by omega, fun x hx => hframe.mem x ?_⟩
  simp only [SymExec.WSpan, not_or]
  have := x.toNat_lt
  have := buf.toNat_lt
  omega
private theorem ewmaAfterHoursBanded_above_stack {d mark last now move maxStep prem decay horizon next : UInt64}
    {s s' : SvmState} (hsp : 24 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : ewmaAfterHoursBanded d mark last now move maxStep prem decay horizon s = .ok next s') :
    ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  unfold ewmaAfterHoursBanded TypedEwmaAndOcoSpecs.md at h
  obtain ⟨_, s1, h1, h⟩ := step_bind h
  obtain ⟨_, s2, h2, h⟩ := step_bind h
  obtain ⟨_, s3, h3, h⟩ := step_bind h
  obtain ⟨hsp1, hhi1, hm1⟩ := mulDiv64_above_stack (by omega) hHi h1
  obtain ⟨hsp2, hhi2, hm2⟩ := mulDiv64_above_stack (by omega) hhi1 h2
  simp only [loadU16, rawLoadU16] at h3
  cases h3
  split at h
  · cases h
    exact fun x hx => (hm2 x hx).trans (hm1 x hx)
  · obtain ⟨_, s4, h4, h⟩ := step_bind h
    simp only [loadU64, rawLoadU64] at h4
    cases h4
    obtain ⟨_, s5, h5, h⟩ := step_bind h
    cases h
    obtain ⟨_, _, hm5⟩ := mulDiv64_above_stack (by omega) hhi2 h5
    exact fun x hx => (hm5 x hx).trans ((hm2 x hx).trans (hm1 x hx))
private theorem crankCandidate_above_stack {d m mark last move now step raw next : UInt64}
    {empty conf : Bool} {s s' : SvmState}
    (hsp : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : crankCandidate d m mark last move now step raw empty conf s = .ok next s') :
    ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  unfold crankCandidate at h
  svm_peel_branches h
  · intro _ _
    rw [hpost]
  · intro _ _
    rw [hpost]
  · exact ewmaAfterHoursBanded_above_stack (by omega) hHi h
/-- End-to-end input-to-output frame for `handleCrank`: whenever `cfg` lies above the SVM stack
    region (`STACK_MEM_HI ≤ cfg.dataPtr`) and `cpiUpdateOracle` leaves `cfg`'s 376-byte account data
    untouched (`cfg` is not passed to `UpdateOracle`), `ahBandBps` equals its pre-crank input value
    `s.readU16 (cfg.dataPtr + ahBandBps)`, and `lastLivePrice` equals `max BPS_DEN rawP` on a fresh
    tight-conf live tick (`STATE_LIVE ∧ rawP > 0 ∧ confOk`) or its pre-crank input value
    `s.readU64 (cfg.dataPtr + lastLivePrice)` on after-hours fallback and `STATE_SETTLING` cranks. -/
theorem ewmaOracle_crank_preserves_band_from_input {input : Ptr} {s t : SvmState}
    (hSp : 96 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : EwmaOracle.handleCrank input s = .ok () t) :
    ∃ (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (mkt live pda prog : AccountView) (now ts : UInt64)
    (clockState boundState beforeCpi afterCpi : SvmState) (maxStep next : UInt64),
    parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok mkt s ∧
    nextCursor mkt s = .ok live s ∧ nextCursor live s = .ok pda s ∧ nextCursor pda s = .ok prog s ∧
    getClockSlotAndTs s = .ok (now, ts) clockState ∧ let d := cfg.dataPtr
    let m := dataPtr mkt
    let mark := clockState.readU64 (m + markPrice)
    let last := clockState.readU64 (m + lastOracleSlot)
    let move := clockState.readU64 (m + maxMoveBps)
    let empty := clockState.readU64 (m + oiLong) == 0 && clockState.readU64 (m + oiShort) == 0 &&
      clockState.readU64 (m + rawBasisLong) == 0 && clockState.readU64 (m + rawBasisShort) == 0
    mulDiv64 mark (if now == last + 1 && move > 1 then move >>> 1 else move)
      BPS_DEN clockState = .ok maxStep boundState ∧
    cpiUpdateOracle cfg mkt pda prog next (boundState.readU8 (d + pdaBump)) beforeCpi =
      .ok () afterCpi ∧
    (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → beforeCpi.mem x = s.mem x) ∧
    if s.readU8 (d + state) == STATE_SETTLING then
      beforeCpi = boundState ∧
      next = computeSettleStepU64 mark (boundState.readU64 (d + settledPrice)) maxStep empty ∧
      (STACK_MEM_HI.toNat ≤ d.toNat → d.toNat + 376 ≤ 2 ^ 64 →
      (∀ x : UInt64, inSpan d 376 x → afterCpi.mem x = beforeCpi.mem x) →
      t.readU64 (d + ewmaPrice) = next ∧ t.readU64 (d + lastCrankSlot) = now ∧
      t.readU16 (d + ahBandBps) = s.readU16 (d + ahBandBps) ∧
      t.readU64 (d + lastLivePrice) = s.readU64 (d + lastLivePrice))
    else
      ∃ rawP rawC ready confOk,
      parseOracleFeed live (d + liveFeed) (d + liveFeedOwner) (d + liveFeedId)
        (boundState.readU8 (d + feedKind)) ((boundState.readU8 (d + flags) &&& FLAG_PIN_LIVE_FID) != 0)
        true (boundState.readU64 (d + maxFeedAge)) now ts boundState = .ok (rawP, rawC) boundState ∧
      (if rawP > 0 then do
        let maxC ← mulDiv64 rawP (boundState.readU64 (d + maxConfBps)) BPS_DEN
        return decide (rawC ≤ maxC) else pure false : SolanaM Bool) boundState = .ok confOk ready ∧
      crankCandidate d m mark last move now maxStep rawP empty confOk ready = .ok next beforeCpi ∧
      (STACK_MEM_HI.toNat ≤ d.toNat → d.toNat + 376 ≤ 2 ^ 64 →
      (∀ x : UInt64, inSpan d 376 x → afterCpi.mem x = beforeCpi.mem x) →
      t.readU64 (d + ewmaPrice) = next ∧ t.readU64 (d + lastCrankSlot) = now ∧
      t.readU16 (d + ahBandBps) = s.readU16 (d + ahBandBps) ∧
      t.readU64 (d + lastLivePrice) =
        if rawP > 0 && confOk then (if rawP < BPS_DEN then BPS_DEN else rawP)
        else s.readU64 (d + lastLivePrice)) := by
  obtain ⟨n, cfg, ix, progId, mkt, live, pda, prog, now, ts, clockState, boundState, maxStep, next,
    hparse, hc0, hc1, hc2, hc3, hc, hb, hArm⟩ := ewmaOracle_crank_binds_horizon_and_cpi_price h
  obtain ⟨hspC, hhiC, hmC⟩ := getClock_above_stack (by omega) hHi hc
  obtain ⟨hspB, hhiB, hmB⟩ := mulDiv64_above_stack (by omega) hhiC hb
  have hmBound : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → boundState.mem x = s.mem x :=
    fun x hx => (hmB x hx).trans (hmC x hx)
  have hCfgMem : ∀ (beforeCpi afterCpi : SvmState),
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → beforeCpi.mem x = s.mem x) →
      STACK_MEM_HI.toNat ≤ cfg.dataPtr.toNat → cfg.dataPtr.toNat + 376 ≤ 2 ^ 64 →
      (∀ x : UInt64, inSpan cfg.dataPtr 376 x → afterCpi.mem x = beforeCpi.mem x) →
      afterCpi.readU16 (cfg.dataPtr + ahBandBps) = s.readU16 (cfg.dataPtr + ahBandBps) ∧
      afterCpi.readU64 (cfg.dataPtr + lastLivePrice) = s.readU64 (cfg.dataPtr + lastLivePrice) := by
    intro bc ac hbm hlo hd hcpi
    have hB0 : ahBandBps.toNat = 10 := rfl
    have hL0 : lastLivePrice.toNat = 368 := rfl
    have hB : (cfg.dataPtr + ahBandBps).toNat = cfg.dataPtr.toNat + 10 := u64_add_toNat_noWrap (by omega)
    have hL : (cfg.dataPtr + lastLivePrice).toNat = cfg.dataPtr.toNat + 368 := u64_add_toNat_noWrap (by omega)
    have hU2 : (2 : UInt64).toNat = 2 := rfl
    have hU8 : (8 : UInt64).toNat = 8 := rfl
    have hU376 : (376 : UInt64).toNat = 376 := rfl
    refine ⟨readU16_eq_of_memEqRange (by omega) (fun x hx => ?_),
      readU64_eq_of_memEqRange (by omega) (fun x hx => ?_)⟩
    · simp only [inSpan] at hx
      exact (hcpi x (by
        simp only [inSpan]
        omega)).trans (hbm x (by omega))
    · simp only [inSpan] at hx
      exact (hcpi x (by
        simp only [inSpan]
        omega)).trans (hbm x (by omega))
  by_cases hs : (s.readU8 (cfg.dataPtr + state) == STATE_SETTLING) = true
  · rw [ite_eq_left hs] at hArm
    obtain ⟨hRet, hNext⟩ := hArm
    have ⟨afterCpi, _, _, hCpi, _, _, _⟩ := hRet
    refine ⟨n, cfg, ix, progId, mkt, live, pda, prog, now, ts, clockState, boundState,
      boundState, afterCpi, maxStep, next, hparse, hc0, hc1, hc2, hc3, hc, hb, hCpi, hmBound, ?_⟩
    rw [ite_eq_left hs]
    refine ⟨rfl, hNext, fun hlo hd hcpi => ?_⟩
    obtain ⟨afterCpi', hCpi', hEwma, hSlot, hBand, hLive⟩ := ewmaOracle_crank_readback hd hRet
    have hEq : afterCpi' = afterCpi := by
      rw [hCpi] at hCpi'
      cases hCpi'
      rfl
    subst hEq
    obtain ⟨hBandS, hLiveS⟩ := hCfgMem boundState afterCpi' hmBound hlo hd hcpi
    exact ⟨hEwma, hSlot, hBand.trans hBandS, hLive.trans hLiveS⟩
  · rw [ite_eq_right hs] at hArm
    obtain ⟨rawP, rawC, feedState, ready, after, confOk, hFeed, _, hConf, _, hCand, hRet, _⟩ := hArm
    have hFeedEq : feedState = boundState := TypedReduceOnlyAdmission.parse_pure hFeed
    rw [hFeedEq] at hFeed hConf
    have hReady : boundState.stackSp.toNat - 8 ≤ ready.stackSp.toNat ∧
        ready.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
        ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ready.mem x = boundState.mem x := by
      by_cases hp : rawP > 0
      · simp only [hp, ↓reduceIte] at hConf
        obtain ⟨maxC, sC, hMul, hPure⟩ := step_bind hConf
        cases hPure
        exact mulDiv64_above_stack (by omega) hhiB hMul
      · simp only [hp, ↓reduceIte] at hConf
        cases hConf
        exact ⟨by omega, hhiB, fun _ _ => rfl⟩
    obtain ⟨hspR, hhiR, hmR⟩ := hReady
    have hmCand := crankCandidate_above_stack (by omega) hhiR hCand
    have hmAfter : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → after.mem x = s.mem x :=
      fun x hx => (hmCand x hx).trans ((hmR x hx).trans (hmBound x hx))
    have ⟨afterCpi, _, _, hCpi, _, _, _⟩ := hRet
    refine ⟨n, cfg, ix, progId, mkt, live, pda, prog, now, ts, clockState, boundState,
      after, afterCpi, maxStep, next, hparse, hc0, hc1, hc2, hc3, hc, hb, hCpi, hmAfter, ?_⟩
    rw [ite_eq_right hs]
    refine ⟨rawP, rawC, ready, confOk, hFeed, hConf, hCand, fun hlo hd hcpi => ?_⟩
    by_cases hLiveB : (decide (rawP > 0) && confOk) = true
    · simp only [hLiveB, ↓reduceIte] at hRet ⊢
      obtain ⟨afterCpi', hCpi', hEwma, hSlot, hBand, hLive⟩ := ewmaOracle_crank_readback hd hRet
      have hEq : afterCpi' = afterCpi := by
        rw [hCpi] at hCpi'
        cases hCpi'
        rfl
      subst hEq
      obtain ⟨hBandS, _⟩ := hCfgMem after afterCpi' hmAfter hlo hd hcpi
      exact ⟨hEwma, hSlot, hBand.trans hBandS, hLive⟩
    · simp only [hLiveB, Bool.false_eq_true, ↓reduceIte] at hRet ⊢
      obtain ⟨afterCpi', hCpi', hEwma, hSlot, hBand, hLive⟩ := ewmaOracle_crank_readback hd hRet
      have hEq : afterCpi' = afterCpi := by
        rw [hCpi] at hCpi'
        cases hCpi'
        rfl
      subst hEq
      obtain ⟨hBandS, hLiveS⟩ := hCfgMem after afterCpi' hmAfter hlo hd hcpi
      exact ⟨hEwma, hSlot, hBand.trans hBandS, hLive.trans hLiveS⟩
private def writeBandAndKeys (d : Ptr) (band : UInt16) (ks : List (UInt64 × Ptr)) : SolanaM Unit := do
  storeU16 d ahBandBps band
  copyKeys d ks
private theorem copyInitWords_eq (d : Ptr) (band : UInt16) (perc mkt live settle : AccountView)
    (words : SolanaM Unit) :
    (writeBandAndKeys d band (keySources perc mkt live settle) >>= fun _ => words) =
      storeU16 d ahBandBps band >>= fun _ =>
      pubkeyCopy (d + percProg) perc.keyPtr >>= fun _ => pubkeyCopy (d + market) mkt.keyPtr >>= fun _ =>
      pubkeyCopy (d + liveFeed) live.keyPtr >>= fun _ => pubkeyCopy (d + liveFeedOwner) live.ownerPtr >>= fun _ =>
        pubkeyCopy (d + settleFeed) settle.keyPtr >>= fun _ =>
          pubkeyCopy (d + settleFeedOwner) settle.ownerPtr >>= fun _ => words := by
  simp only [writeBandAndKeys, keySources, copyKeys, bind_assoc, pure_bind]
private theorem initWordsOut {d age conf horizon expiry lo hi sa sc mark now decay : UInt64} {s t : SvmState}
    (hd : d.toNat + 376 ≤ 2 ^ 64)
    (h : initWords d age conf horizon expiry lo hi sa sc mark now decay s = .ok () t) :
    t.readU64 (d + markHorizonSlots) = horizon ∧ t.readU64 (d + expirySlot) = expiry ∧
    t.readU64 (d + decaySlots) = decay ∧ t.readU64 (d + lastLivePrice) = mark ∧
    t.readU16 (d + ahBandBps) = s.readU16 (d + ahBandBps) ∧
    ∀ off : UInt64, off.toNat + 32 ≤ 272 → readPubkey t (d + off) = readPubkey s (d + off) := by
  unfold initWords at h
  svm_symexec h
  exact ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close,
    by svm_frame_close, fun off ho => by svm_frame_close⟩
private theorem copiedKeys {d : Ptr} {perc mkt live settle : AccountView} {s u : SvmState}
    (copies : copyKeys d (keySources perc mkt live settle) s = .ok () u)
    (hd : d.toNat + 376 ≤ 2 ^ 64) (safe : SafeKeys d (keySources perc mkt live settle))
    {k : UInt64 × Ptr} (hk : k ∈ keySources perc mkt live settle) :
    k.1.toNat + 32 ≤ 272 ∧ readPubkey u (d + k.1) = readPubkey s k.2 := by
  simp only [keySources, copyKeys] at copies
  svm_symexec copies
  have := safe _ _ hk
  simp only [keySources, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only
  all_goals exact ⟨by decide, Eq.trans (by svm_frame_close) (by svm_frame_close)⟩
private theorem pubkeyCopy_pres_band {d off src : Ptr} {s t : SvmState}
    (hd : d.toNat + 376 ≤ 2 ^ 64) (hoff : 12 ≤ off.toNat ∧ off.toNat + 32 ≤ 272)
    (h : pubkeyCopy (d + off) src s = .ok () t) :
    t.readU16 (d + ahBandBps) = s.readU16 (d + ahBandBps) := by
  svm_symexec h
  svm_frame_close
private theorem copyKeys_pres_band {d : Ptr} {ks : List (UInt64 × Ptr)} {s u : SvmState}
    (hd : d.toNat + 376 ≤ 2 ^ 64) (hks : ∀ k ∈ ks, 12 ≤ k.1.toNat ∧ k.1.toNat + 32 ≤ 272)
    (h : copyKeys d ks s = .ok () u) : u.readU16 (d + ahBandBps) = s.readU16 (d + ahBandBps) := by
  induction ks generalizing s with
  | nil =>
    cases h
    rfl
  | cons k rest ih =>
    obtain ⟨_, s1, h1, hr⟩ := step_bind h
    have hk := hks k List.mem_cons_self
    have hr' := ih (fun x hx => hks x (List.mem_cons_of_mem _ hx)) hr
    exact hr'.trans (pubkeyCopy_pres_band hd hk h1)
private theorem writeBandAndKeys_out {d : Ptr} {band : UInt16} {perc mkt live settle : AccountView} {s u : SvmState}
    (h : writeBandAndKeys d band (keySources perc mkt live settle) s = .ok () u) :
    ∃ keyState, copyKeys d (keySources perc mkt live settle) keyState = .ok () u ∧
      (d.toNat + 376 ≤ 2 ^ 64 → u.readU16 (d + ahBandBps) = band) := by
  unfold writeBandAndKeys at h
  obtain ⟨_, keyState, hw, copies⟩ := step_bind h
  refine ⟨keyState, copies, fun hd => ?_⟩
  have hks : ∀ k ∈ keySources perc mkt live settle, 12 ≤ k.1.toNat ∧ k.1.toNat + 32 ≤ 272 := by
    intro k hk
    simp only [keySources, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only
    all_goals decide
  have hpres := copyKeys_pres_band hd hks copies
  simp only [storeU16, rawStoreU16] at hw
  cases hw
  exact hpres.trans (readU16_writeU16_same _ _ _)
/-- Initialization checks the exact EV budget, caches funding decay, and writes horizon, expiry, and band. -/
theorem ewmaOracle_init_binds_evBudget_and_state
    {input : Ptr} {s t : SvmState} (h : handleInitEwmaOracle input s = .ok () t) :
    ∃ (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (pda perc mkt live settle : AccountView) (marketState : SvmState),
    parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok pda s ∧ nextCursor pda s = .ok perc s ∧
    nextCursor perc s = .ok mkt s ∧ nextCursor mkt s = .ok live s ∧
    verifyEwoPda cfg pda (s.readU8 (ix.ptr + 1)) progId s = .ok () marketState ∧
    (if n ≥ 6 then nextCursor live marketState = .ok settle marketState else settle = live) ∧ let d := cfg.dataPtr
    let m := mkt.dataPtr
    let cfgFunding := marketState.readU64 (m + fundingCfg)
    let decay := (cfgFunding >>> 48) &&& 0xFFFF
    let move := marketState.readU64 (m + maxMoveBps)
    let horizon := s.readU64 (ix.ptr + 24)
    let expiry := s.readU64 (ix.ptr + 32)
    (s.readU16 (ix.ptr + 5)).toUInt64 ≤ BPS_DEN ∧
    evBudgetOkU64 move ((cfgFunding >>> 32) &&& 0xFFFF) decay (marketState.readU64 (m + tradeFeeBps)) horizon = true ∧
    readPubkey marketState (m + oracleAuth) = readPubkey marketState pda.keyPtr ∧ ∃ keyState wordState now,
    copyKeys d (keySources perc mkt live settle) keyState = .ok () wordState ∧
    initWords d (s.readU64 (ix.ptr + 8)) (s.readU64 (ix.ptr + 16)) horizon expiry
    (s.readU64 (ix.ptr + 40)) (s.readU64 (ix.ptr + 48)) (s.readU64 (ix.ptr + 56))
    (s.readU64 (ix.ptr + 64)) (marketState.readU64 (m + markPrice)) now decay wordState = .ok () t ∧
    (d.toNat + 376 ≤ 2 ^ 64 → t.readU64 (d + markHorizonSlots) = horizon ∧
    t.readU64 (d + expirySlot) = expiry ∧ t.readU64 (d + decaySlots) = decay ∧
    t.readU64 (d + lastLivePrice) = marketState.readU64 (m + markPrice) ∧
    t.readU16 (d + ahBandBps) = s.readU16 (ix.ptr + 5) ∧
    (SafeKeys d (keySources perc mkt live settle) →
    ∀ k ∈ keySources perc mkt live settle, readPubkey t (d + k.1) = readPubkey keyState k.2)) := by
  unfold handleInitEwmaOracle at h
  simp (config := { zeta := false }) only [← initWords.eq_1, ← copyInitWords_eq] at h
  obtain ⟨⟨n, cfg, ix, progId⟩, hp, h⟩ := step_parseIxOnly h
  svm_symexec h
  obtain ⟨_, marketState, hVerified, h⟩ := step_bind h
  svm_symexec h
  replace h := (do_ite_ok_iff ..).mp h |>.elim (fun arm => (step_require (step_require arm.2).2).2) And.right
  svm_symexec +split h
  all_goals
    obtain ⟨⟨now, _⟩, _, -, h⟩ := step_bind h
    svm_symexec +split h
  all_goals
    obtain ⟨_, wordState, bk, words⟩ := step_bind h
    obtain ⟨keyState, keys, bandK⟩ := writeBandAndKeys_out bk
    refine ⟨n, cfg, ix, progId, ewoPda, percProg, mkt, liveFeed, _, marketState, hp, hcursor, hcursor_1,
      hcursor_2, hcursor_3, hVerified, ?_, hreq_12, hreq_23, hreq_17, keyState, wordState, now, keys, words,
      fun hd => ?_⟩
    · split
      all_goals first | exact hcursor_4 | exact absurd ‹n ≥ 6› ‹¬n ≥ 6› | rfl
    obtain ⟨hor, exp, decay, lastLive, bandW, keep⟩ := initWordsOut hd words
    refine ⟨hor, exp, decay, lastLive, bandW.trans (bandK hd), fun safe k hk => ?_⟩
    obtain ⟨bound, key⟩ := copiedKeys keys hd safe hk
    exact (keep _ bound).trans key
open Matcher PropOff
private theorem notionalZero (a : Notional) : (a.hi ||| a.lo) == 0 ↔ matcherNotional a = 0 := by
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
  have search := TypedCompanionFixes.matcher_searchDiscount_exact hi lo half (Nat.lt_of_lt_of_le pos le) le hh fit
  change _ = half.toNat / 2 * matcherNotional lo / matcherNotional hi at search
  have hd : half.toNat / 2 * matcherNotional lo / matcherNotional hi ≤ half.toNat / 2 :=
    Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul_left _ le) (Nat.le_of_eq (Nat.mul_comm _ _)))
  have h2 : (half / 2).toNat = half.toNat / 2 := rfl
  unfold notionalDiscountNat
  rw [MathAuto.toNat_sub_eq (by omega), MathAuto.toNat_sub_eq (by omega), search, h2, Nat.mul_div_cancel _ pos]
  exact ⟨rfl, rfl⟩
private theorem batchSpreadExact (half : UInt64) (buy sell : Notional) (side : Bool)
    (hh : half.toNat ≤ 10000) (hb : matcherNotional buy * 5000 < 2 ^ 128) (hs : matcherNotional sell * 5000 < 2 ^ 128) :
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
    rcases hzero with hz | hz
    all_goals simp [hz, notionalDiscountNat]
  · rw [ite_eq_right hzero]
    simp only [Bool.or_eq_true, notionalZero, not_or] at hzero
    by_cases hc : buy.le sell = true
    · have hle : matcherNotional buy ≤ matcherNotional sell := (TypedCompanionFixes.notional_compare ..).mp hc
      have P := spreadSides hh (Nat.pos_of_ne_zero hzero.1) hle hs
      rw [ite_eq_left hc, Nat.min_eq_left hle]
      cases side
      all_goals first | exact P.1 | exact P.2
    · have hle : matcherNotional sell ≤ matcherNotional buy :=
        Nat.le_of_lt (Nat.lt_of_not_ge (fun h => hc ((TypedCompanionFixes.notional_compare ..).mpr h)))
      have P := spreadSides hh (Nat.pos_of_ne_zero hzero.2) hle hb
      rw [ite_eq_right hc, Nat.min_eq_right hle]
      cases side
      all_goals first | exact P.1 | exact P.2
/-- On success, every compiled quote passes the allowlist and uses its exact half-spread. -/
theorem matcher_match_binds_allowed_and_notional_spread
    {input : Ptr} {s t : SvmState} {n : UInt64} {ctx : AccountView} {ix : LeanSVM.ByteSlice} {prog : Ptr}
    (parsed : parseIxOnly input s = .ok (n, ctx, ix, prog) s) (hd : ctx.dataPtr.toNat + 272 ≤ 2 ^ 64)
    (ha : STACK_MEM_HI.toNat ≤ ctx.dataPtr.toNat)
    (hlo : 128 ≤ s.stackSp.toNat) (hhi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (ixNW : ∀ j : UInt64, j < (s.readU8 (ix.ptr + 1)).toUInt64 → (ix.ptr + 32 + j * 48).toNat + 48 ≤ 2 ^ 64)
    (ixSeparate : ∀ j : UInt64, j < (s.readU8 (ix.ptr + 1)).toUInt64 →
    ∀ x : UInt64, (ix.ptr + 32 + j * 48).toNat ≤ x.toNat →
    x.toNat < (ix.ptr + 32 + j * 48).toNat + 48 → STACK_MEM_HI.toNat ≤ x.toNat ∧
    (x.toNat < ctx.dataPtr.toNat ∨ ctx.dataPtr.toNat + 272 ≤ x.toNat)) (h : handlePropAmmQuote input s = .ok () t) :
    let d := ctx.dataPtr
    let k := (s.readU8 (ix.ptr + 1)).toUInt64
    let count := (s.readU8 (d + allowedCount)).toUInt64
    let half := s.readU64 (d + halfSpreadBps)
    let maxFill := s.readU64 (d + maxFillQty)
    ∃ buy sell, ((k = 1 ∧ (buy, sell) = (half, half)) ∨
    (k ≠ 1 ∧ ∃ b a, scanBatchNotionals ix.ptr 0 k maxFill ⟨0, 0⟩ ⟨0, 0⟩ s = .ok (b, a) s ∧
    (buy, sell) = batchHalfSpreads half b a ∧ (∀ side : Bool,
    let total := if side then matcherNotional b else matcherNotional a
    let discount := notionalDiscountNat half.toNat (min (matcherNotional b) (matcherNotional a)) total
    (if side then buy else sell).toNat = half.toNat - discount ∧ discount ≤ half.toNat / 2 ∧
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
    omega
  unfold handlePropAmmQuote at h
  svm_symexec +split h
  all_goals
    cases parsed.symm.trans hparse
    have hkn : (s.readU8 (ix.ptr + 1)).toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_6.1.2
    obtain ⟨_, q, hq, h⟩ := step_bind h
    svm_symexec h
    obtain ⟨-, legs⟩ := exactQuoteLoop hd ha hkn (UInt64.le_iff_toNat_le.mp hreq_7.2)
      (by omega) hhi sep rfl (fun _ _ => rfl) hq
    first
      | refine ⟨_, _, Or.inl ⟨hc, rfl⟩, fun j hj => ?_⟩
      | refine ⟨_, _, Or.inr ⟨hc, _, _, hscanBatchNotionals, Prod.eta _, fun side => batchSpreadExact _ _ _ side
          (UInt64.le_iff_toNat_le.mp hreq_8) (scanFits hkn hscanBatchNotionals).1
          (scanFits hkn hscanBatchNotionals).2⟩, fun j hj => ?_⟩
    have leg := legs j (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hj
    have := UInt64.lt_iff_toNat_lt.mp hj
    have m16 : (j * 16).toNat = j.toNat * 16 := MathAuto.toNat_mul_eq (show j.toNat * 16 < 2 ^ 64 by omega)
    unfold ExactLeg at leg ⊢
    rw [show t.readU64 (ctx.dataPtr + (quotesBase + j * 16)) =
      q.readU64 (ctx.dataPtr + (quotesBase + j * 16)) by svm_frame_close]
    exact leg.1
open OracleAmmMatcher OracleAdapter TypedOracleAmmSpecs
/-- AMM quotes enforce the selected market’s inventory and utilization caps, close modes and price band. -/
theorem oracleAmm_match_enforces_paused_allowed_and_caps
    {input : Ptr} {s t : SvmState} (h : handleOracleAmmQuote input s = .ok () t) :
    ∃ (ctx feed ply : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr) (index : UInt64),
    parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, feed, ply, ix, prog) s ∧ let d := ctx.dataPtr
    let o := ix.ptr + 32
    let mid := s.readU64 (o + 8)
    let mark := s.readU64 (o + 32)
    let move := s.readU64 (o + 40)
    let qty := s.readU64 (o + 16)
    let count := (s.readU8 (d + AmmOff.allowedCount)).toUInt64
    let slot := d + AmmOff.slotsBase + index * AmmOff.slotStride
    (s.readU8 (ix.ptr + 1)).toUInt64 = 1 ∧ index < count ∧ s.readU64 (d + (AmmOff.allowedMarkets + index * 8)) = mid ∧
    AmmRiskCaps d slot ply.dataPtr feed mid qty mark count (s.readU8 (o + 0)) (s.readU8 (o + 1)) (s.readU8 (o + 2)) s ∧
    (d.toNat + 32 ≤ 2 ^ 64 → ∃ afterConfidence, TypedCompanionSuite.AmmFeedAccepted slot feed afterConfidence ∧
    TypedCompanionSuite.AmmQuoteBounds d slot ply.dataPtr mid qty mark move
    (s.readU8 (o + 0)) (s.readU8 (o + 1)) s t afterConfidence) := by
  unfold handleOracleAmmQuote at h
  svm_symexec h
  obtain ⟨index, _, loop, h⟩ := step_bind h
  obtain ⟨rfl, allowed⟩ := ammMarketSlot loop
  svm_symexec h
  refine ⟨ctx, feedAcc, lpPfl, ix, progId, index, hparse, hreq_5, hreq_8, allowed hreq_8 hreq_7.2,
    (quoteBody_risk_and_header h).1, fun span => TypedCompanionSuite.oracleAmm_nonReducing_clamp_exact span hreq_6.2 h⟩

section LatchedRetrace
open LimitMatcher

private theorem bind_load8 {α : Type} {p o : Ptr} {f : UInt8 → SolanaM α} {s t : SvmState} {a : α}
    (h : f (s.readU8 (p + o)) s = .ok a t) : (loadU8 p o >>= f) s = .ok a t :=
  (bind_ok_iff ..).mpr ⟨s.readU8 (p + o), s, rfl, h⟩

private theorem bind_load64 {α : Type} {p o : Ptr} {f : UInt64 → SolanaM α} {s t : SvmState} {a : α}
    (h : f (s.readU64 (p + o)) s = .ok a t) : (loadU64 p o >>= f) s = .ok a t :=
  (bind_ok_iff ..).mpr ⟨s.readU64 (p + o), s, rfl, h⟩

private theorem bind_store8 {α : Type} {p o : Ptr} {v : UInt8} {f : Unit → SolanaM α} {s t : SvmState} {a : α}
    (h : f () (s.writeU8 (p + o) v) = .ok a t) : (storeU8 p o v >>= f) s = .ok a t :=
  (bind_ok_iff ..).mpr ⟨(), s.writeU8 (p + o) v, rfl, h⟩

private theorem bind_store64 {α : Type} {p o : Ptr} {v : UInt64} {f : Unit → SolanaM α} {s t : SvmState} {a : α}
    (h : f () (s.writeU64 (p + o) v) = .ok a t) : (storeU64 p o v >>= f) s = .ok a t :=
  (bind_ok_iff ..).mpr ⟨(), s.writeU64 (p + o) v, rfl, h⟩

private theorem postCommit_reads {d q pj rem' execP fillQty' : UInt64} {s2 : SvmState}
    (hd : d.toNat + 896 ≤ 2 ^ 64) (hq : q.toNat + 16 ≤ 144)
    (hOpGe : d.toNat + 256 ≤ pj.toNat ∧ pj.toNat + 80 ≤ d.toNat + 896) :
    let sA := s2.writeU64 (pj + OrdOff.remainingQty) rem'
    let sB := if rem' == 0 then (sA.writeU8 (pj + OrdOff.active) 0).writeU8
        (pj + OrdOff.ocoLink) OCO_NONE else sA
    let t := (sB.writeU64 (d + q) execP).writeU64 (d + (q + 8)) fillQty'
    t.readU64 (pj + OrdOff.remainingQty) = rem' ∧
    t.readU64 (d + q) = execP ∧ t.readU64 (d + q + 8) = fillQty' := by
  dsimp only
  have hq8 : d + (q + 8) = d + q + 8 := (UInt64.add_assoc d q 8).symm
  rw [hq8]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hR : OrdOff.remainingQty.toNat = 32 := rfl
  have hA : OrdOff.active.toNat = 0 := rfl
  have hO : OrdOff.ocoLink.toNat = 4 := rfl
  have n1 : (d + q).toNat = d.toNat + q.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have n2 : (d + q + 8).toNat = d.toNat + q.toNat + 8 := by
    rw [UInt64.toNat_add, n1, h8, Nat.mod_eq_of_lt (by omega)]
  have nR : (pj + OrdOff.remainingQty).toNat = pj.toNat + 32 := by
    rw [UInt64.toNat_add, hR, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, SvmState.readU64_writeU64_same _ _ _⟩
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inl (by omega)),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inl (by omega))]
    by_cases hz : rem' = 0
    · simp only [hz, beq_self_eq_true, ↓reduceIte]
      rw [readU64_writeU8_field_disj _ pj OrdOff.remainingQty OrdOff.ocoLink OCO_NONE (by decide)
            (by omega) (by omega),
        readU64_writeU8_field_disj _ pj OrdOff.remainingQty OrdOff.active 0 (by decide)
            (by omega) (by omega),
        SvmState.readU64_writeU64_same]
    · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
      exact SvmState.readU64_writeU64_same _ _ _
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
      SvmState.readU64_writeU64_same]

private theorem latchedCommit_ok
    {d q j now execP fillQty rem' : UInt64} {otype : UInt8} {s2 : SvmState}
    (hNotTwap : (otype == OrdType.twap) = false)
    (hOco : s2.readU8 (orderPtrAt d j + OrdOff.ocoLink) = OCO_NONE)
    (hMid : UInt64) :
    let sA := s2.writeU64 (orderPtrAt d j + OrdOff.remainingQty) rem'
    let sB := if rem' == 0 then (sA.writeU8 (orderPtrAt d j + OrdOff.active) 0).writeU8
        (orderPtrAt d j + OrdOff.ocoLink) OCO_NONE else sA
    let tOut := (sB.writeU64 (d + q) execP).writeU64 (d + (q + 8)) fillQty
    (do
      let oco8 ← loadU8 (orderPtrAt d j) OrdOff.ocoLink
      storeU64 (orderPtrAt d j) OrdOff.remainingQty rem'
      if rem' == 0 then
        storeU8 (orderPtrAt d j) OrdOff.active 0
        storeU8 (orderPtrAt d j) OrdOff.ocoLink OCO_NONE
      if otype == OrdType.twap then
        storeU64 (orderPtrAt d j) OrdOff.lastFillSlot now
      let ocoSlot := oco8.toUInt64
      if ocoSlot < MAX_ORDERS && ocoSlot != j then
        let ocoPtr := orderPtrAt d ocoSlot
        if (← loadU8 ocoPtr OrdOff.active) != 0 && (← loadU64 ocoPtr OrdOff.marketId) == hMid then
          let ocoRem ← loadU64 ocoPtr OrdOff.remainingQty
          let ocoDec := if fillQty < ocoRem then fillQty else ocoRem
          let ocoRem' := ocoRem - ocoDec
          storeU64 ocoPtr OrdOff.remainingQty ocoRem'
          if ocoRem' == 0 then
            storeU8 ocoPtr OrdOff.active 0
            storeU8 ocoPtr OrdOff.ocoLink OCO_NONE
            storeU8 (orderPtrAt d j) OrdOff.ocoLink OCO_NONE
          else if rem' == 0 then
            storeU8 ocoPtr OrdOff.ocoLink OCO_NONE
      storeU64 d q execP
      storeU64 d (q + 8) fillQty
      return true) s2 = .ok true tOut := by
  dsimp only
  have hOcoLt : ¬ (OCO_NONE.toUInt64 < MAX_ORDERS) := by decide
  apply bind_load8
  apply bind_store64
  by_cases hz : rem' = 0
  · simp only [hz, beq_self_eq_true, ↓reduceIte, hNotTwap, hOco, hOcoLt, Bool.false_eq_true]
    apply bind_store8
    apply bind_store8
    apply bind_store64
    apply bind_store64
    rfl
  · have hzB : (rem' == 0) = false := beq_false_of_ne hz
    simp only [hzB, Bool.false_eq_true, ↓reduceIte, hNotTwap, hOco, hOcoLt]
    apply bind_store64
    apply bind_store64
    rfl

private theorem latchedTail_ok
    {d q j now maxDelta execP rem maxQty takerLim markP mid : UInt64} {mode takerIsLong flags otype : UInt8}
    {s2 : SvmState}
    (hExecB : (execP == 0 || decide (execP > MAX_PRICE)) = false)
    (hBandB : (!(((mode == 1) || (mode == 4)) && (takerLim != 0)) &&
      decide ((if execP ≥ markP then execP - markP else markP - execP) > maxDelta)) = false)
    (hLim : takerLim ≠ 0 →
      (((mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)) = true → execP ≤ takerLim) ∧
      (((mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)) = false → takerLim ≤ execP))
    (hFokB : ((flags &&& OrdFlag.fillOrKill) != 0) = false)
    (hFillNz : ((if maxQty < rem then maxQty else rem) == 0) = false)
    (hNotTwap : (otype == OrdType.twap) = false)
    (hOco : s2.readU8 (orderPtrAt d j + OrdOff.ocoLink) = OCO_NONE) :
    let fillQty := if maxQty < rem then maxQty else rem
    let rem' := rem - fillQty
    let sA := s2.writeU64 (orderPtrAt d j + OrdOff.remainingQty) rem'
    let sB := if rem' == 0 then (sA.writeU8 (orderPtrAt d j + OrdOff.active) 0).writeU8
        (orderPtrAt d j + OrdOff.ocoLink) OCO_NONE else sA
    let tOut := (sB.writeU64 (d + q) execP).writeU64 (d + (q + 8)) fillQty
    (if execP == 0 || decide (execP > MAX_PRICE) then pure false
      else if !((mode == 1 || mode == 4) && takerLim != 0) &&
          decide ((if execP ≥ markP then execP - markP else markP - execP) > maxDelta) then pure false
      else (do
        if takerLim != 0 then
          if ((mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)) && execP > takerLim then
            return false
          if !((mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)) && execP < takerLim then
            return false
        if ((flags &&& OrdFlag.fillOrKill) != 0) && maxQty < rem then return false
        let fq := if maxQty < rem then maxQty else rem
        if fq == 0 then return false
        let rm' := rem - fq
        let oco8 ← loadU8 (orderPtrAt d j) OrdOff.ocoLink
        storeU64 (orderPtrAt d j) OrdOff.remainingQty rm'
        if rm' == 0 then
          storeU8 (orderPtrAt d j) OrdOff.active 0
          storeU8 (orderPtrAt d j) OrdOff.ocoLink OCO_NONE
        if otype == OrdType.twap then
          storeU64 (orderPtrAt d j) OrdOff.lastFillSlot now
        let ocoSlot := oco8.toUInt64
        if ocoSlot < MAX_ORDERS && ocoSlot != j then
          let ocoPtr := orderPtrAt d ocoSlot
          if (← loadU8 ocoPtr OrdOff.active) != 0 && (← loadU64 ocoPtr OrdOff.marketId) == mid then
            let ocoRem ← loadU64 ocoPtr OrdOff.remainingQty
            let ocoDec := if fq < ocoRem then fq else ocoRem
            let ocoRem' := ocoRem - ocoDec
            storeU64 ocoPtr OrdOff.remainingQty ocoRem'
            if ocoRem' == 0 then
              storeU8 ocoPtr OrdOff.active 0
              storeU8 ocoPtr OrdOff.ocoLink OCO_NONE
              storeU8 (orderPtrAt d j) OrdOff.ocoLink OCO_NONE
            else if rm' == 0 then
              storeU8 ocoPtr OrdOff.ocoLink OCO_NONE
        storeU64 d q execP
        storeU64 d (q + 8) fq
        return true)) s2 = .ok true tOut := by
  dsimp only
  simp only [hExecB, hBandB, Bool.false_eq_true, ↓reduceIte]
  have hMidRest : (do
      if ((flags &&& OrdFlag.fillOrKill) != 0) && maxQty < rem then return false
      let fq := if maxQty < rem then maxQty else rem
      if fq == 0 then return false
      let rm' := rem - fq
      let oco8 ← loadU8 (orderPtrAt d j) OrdOff.ocoLink
      storeU64 (orderPtrAt d j) OrdOff.remainingQty rm'
      if rm' == 0 then
        storeU8 (orderPtrAt d j) OrdOff.active 0
        storeU8 (orderPtrAt d j) OrdOff.ocoLink OCO_NONE
      if otype == OrdType.twap then
        storeU64 (orderPtrAt d j) OrdOff.lastFillSlot now
      let ocoSlot := oco8.toUInt64
      if ocoSlot < MAX_ORDERS && ocoSlot != j then
        let ocoPtr := orderPtrAt d ocoSlot
        if (← loadU8 ocoPtr OrdOff.active) != 0 && (← loadU64 ocoPtr OrdOff.marketId) == mid then
          let ocoRem ← loadU64 ocoPtr OrdOff.remainingQty
          let ocoDec := if fq < ocoRem then fq else ocoRem
          let ocoRem' := ocoRem - ocoDec
          storeU64 ocoPtr OrdOff.remainingQty ocoRem'
          if ocoRem' == 0 then
            storeU8 ocoPtr OrdOff.active 0
            storeU8 ocoPtr OrdOff.ocoLink OCO_NONE
            storeU8 (orderPtrAt d j) OrdOff.ocoLink OCO_NONE
          else if rm' == 0 then
            storeU8 ocoPtr OrdOff.ocoLink OCO_NONE
      storeU64 d q execP
      storeU64 d (q + 8) fq
      return true) s2 = .ok true
      ((((if ((rem - if maxQty < rem then maxQty else rem) == 0) = true then
          ((s2.writeU64 (orderPtrAt d j + OrdOff.remainingQty)
            (rem - if maxQty < rem then maxQty else rem)).writeU8
            (orderPtrAt d j + OrdOff.active) 0).writeU8
            (orderPtrAt d j + OrdOff.ocoLink) OCO_NONE
        else
          s2.writeU64 (orderPtrAt d j + OrdOff.remainingQty)
            (rem - if maxQty < rem then maxQty else rem)).writeU64 (d + q) execP).writeU64
        (d + (q + 8)) (if maxQty < rem then maxQty else rem))) := by
    simp only [hFokB, hFillNz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact latchedCommit_ok (now := now) hNotTwap hOco mid
  by_cases htl : takerLim = 0
  · simp only [htl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact hMidRest
  · have ⟨hB, hS⟩ := hLim htl
    have htlB : (takerLim != 0) = true := bne_iff_ne.mpr htl
    simp only [htlB, ↓reduceIte]
    cases hdir : ((mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0))
    · have hngt : ¬ (execP < takerLim) := fun h =>
        Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp (hS hdir)) (UInt64.lt_iff_toNat_lt.mp h)
      simp only [Bool.false_and, Bool.not_false, Bool.true_and, hngt, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      exact hMidRest
    · have hngt : ¬ (execP > takerLim) := fun h =>
        Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp (hB hdir)) (UInt64.lt_iff_toNat_lt.mp h)
      simp only [Bool.true_and, Bool.not_true, Bool.false_and, hngt, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      exact hMidRest

/-- Positive retracement theorem for `#97`: once `OrdFlag.triggered` is set on a `stopLoss`, `takeProfit`, or
`trailingStop` order slot, `tryFillOrderSlot` succeeds constructively with `.ok true t` and commits the fill
(`remainingQty = rem - fillQty`, `quotePrice = execP`, `quoteQty = fillQty`) whenever the non-trigger execution
checks pass — with ZERO hypothesis on the trigger predicate (`fired` may be `false` after price retracement). -/
theorem tryFillOrderSlot_latched_stop_fills_after_retrace
    {d o q j now maxDelta execP : UInt64} {s s1 s2 : SvmState}
    (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS) (hq : q.toNat + 16 ≤ 144)
    (hAct : s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0)
    (hMid : s.readU64 (orderPtrAt d j + OrdOff.marketId) = s.readU64 (o + 8))
    (hRem : s.readU64 (orderPtrAt d j + OrdOff.remainingQty) ≠ 0)
    (hExp : s.readU64 (orderPtrAt d j + OrdOff.expirySlot) = 0 ∨
      now ≤ s.readU64 (orderPtrAt d j + OrdOff.expirySlot))
    (hOpp : (s.readU8 (orderPtrAt d j + OrdOff.makerIsBuy) != 0) ≠
      ((s.readU8 o != 1 && s.readU8 (o + 1) != 0) || (s.readU8 o == 1 && s.readU8 (o + 1) == 0)))
    (hLatched : s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.triggered ≠ 0)
    (hRed : s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.reduceOnly = 0 ∨ s.readU8 o = 1)
    (hPause : s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.pauseOnRamp = 0 ∨
      s.readU8 (o + 2) &&& 3 = 0)
    (hPost : s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.postOnly = 0)
    (hFok : s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.fillOrKill = 0)
    (hMaxDelta : Math.mulDiv64 (s.readU64 (o + 32)) (s.readU64 (o + 40)) BPS_DEN s = .ok maxDelta s1)
    (hKind :
      (s.readU8 (orderPtrAt d j + OrdOff.orderType) = OrdType.stopLoss ∧
        computeTriggerExecPrice (s.readU8 (orderPtrAt d j + OrdOff.makerIsBuy) != 0) (s.readU64 (o + 32))
          maxDelta (s.readU64 (orderPtrAt d j + OrdOff.limitPrice))
          (s.readU64 (orderPtrAt d j + OrdOff.paramA)) s1 = .ok execP s2) ∨
      (s.readU8 (orderPtrAt d j + OrdOff.orderType) = OrdType.takeProfit ∧
        computeTriggerExecPrice (s.readU8 (orderPtrAt d j + OrdOff.makerIsBuy) != 0) (s.readU64 (o + 32))
          maxDelta (s.readU64 (orderPtrAt d j + OrdOff.limitPrice))
          (s.readU64 (orderPtrAt d j + OrdOff.paramA)) s1 = .ok execP s2) ∨
      (s.readU8 (orderPtrAt d j + OrdOff.orderType) = OrdType.trailingStop ∧
        s.readU64 (orderPtrAt d j + OrdOff.triggerPrice) ≠ 0 ∧
        s.readU64 (orderPtrAt d j + OrdOff.paramA) ≠ 0 ∧
        ∃ trailDelta s1b,
          Math.mulDiv64Ceil (s.readU64 (orderPtrAt d j + OrdOff.triggerPrice))
            (s.readU64 (orderPtrAt d j + OrdOff.paramA)) BPS_DEN s1 = .ok trailDelta s1b ∧
          computeTriggerExecPrice (s.readU8 (orderPtrAt d j + OrdOff.makerIsBuy) != 0) (s.readU64 (o + 32))
            maxDelta (s.readU64 (orderPtrAt d j + OrdOff.limitPrice)) 0 s1b = .ok execP s2))
    (hExecPos : execP ≠ 0) (hExecMax : execP ≤ MAX_PRICE)
    (hBand : ((s.readU8 o = 1 ∨ s.readU8 o = 4) ∧ s.readU64 (o + 24) ≠ 0) ∨
      (if execP ≥ s.readU64 (o + 32) then execP - s.readU64 (o + 32) else s.readU64 (o + 32) - execP) ≤ maxDelta)
    (hLim : s.readU64 (o + 24) ≠ 0 →
      (((s.readU8 o != 1 && s.readU8 (o + 1) != 0) || (s.readU8 o == 1 && s.readU8 (o + 1) == 0)) = true →
        execP ≤ s.readU64 (o + 24)) ∧
      (((s.readU8 o != 1 && s.readU8 (o + 1) != 0) || (s.readU8 o == 1 && s.readU8 (o + 1) == 0)) = false →
        s.readU64 (o + 24) ≤ execP))
    (hQty : s.readU64 (o + 16) ≠ 0)
    (hOco : s2.readU8 (orderPtrAt d j + OrdOff.ocoLink) = OCO_NONE) :
    let rem := s.readU64 (orderPtrAt d j + OrdOff.remainingQty)
    let fillQty := if s.readU64 (o + 16) < rem then s.readU64 (o + 16) else rem
    ∃ t, tryFillOrderSlot d o q j now s = .ok true t ∧
      t.readU64 (orderPtrAt d j + OrdOff.remainingQty) = rem - fillQty ∧
      t.readU64 (d + q) = execP ∧
      t.readU64 (d + q + 8) = fillQty := by
  dsimp only
  have hActB : (s.readU8 (orderPtrAt d j + OrdOff.active) == 0) = false := beq_false_of_ne hAct
  have hMidB : (s.readU64 (orderPtrAt d j + OrdOff.marketId) != s.readU64 (o + 8)) = false := by simp [hMid]
  have hRemB : (s.readU64 (orderPtrAt d j + OrdOff.remainingQty) == 0) = false := beq_false_of_ne hRem
  have hExpB : (s.readU64 (orderPtrAt d j + OrdOff.expirySlot) != 0 &&
      decide (now > s.readU64 (orderPtrAt d j + OrdOff.expirySlot))) = false := by
    rcases hExp with h0 | hle
    · simp [h0]
    · have hngt : ¬ (now > s.readU64 (orderPtrAt d j + OrdOff.expirySlot)) := fun h =>
        Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hle) (UInt64.lt_iff_toNat_lt.mp h)
      simp [hngt]
  have hOppB : ((s.readU8 (orderPtrAt d j + OrdOff.makerIsBuy) != 0) ==
      ((s.readU8 o != 1 && s.readU8 (o + 1) != 0) || (s.readU8 o == 1 && s.readU8 (o + 1) == 0))) = false :=
    beq_false_of_ne hOpp
  have hTrigB : ((s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.triggered) != 0) = true :=
    bne_iff_ne.mpr hLatched
  have hRedB : ((s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.reduceOnly != 0) &&
      (s.readU8 o != 1)) = false := by
    rcases hRed with h0 | h1
    · simp [h0]
    · simp [h1]
  have hPauseB : (((s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.pauseOnRamp) != 0) &&
      ((s.readU8 (o + 2) &&& 3) != 0)) = false := by
    rcases hPause with h0 | h0
    · simp [h0]
    · simp [h0]
  have hPostB : ((s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.postOnly) != 0) = false := by simp [hPost]
  have hFokB : ((s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.fillOrKill) != 0) = false := by simp [hFok]
  have hExecB : (execP == 0 || decide (execP > MAX_PRICE)) = false := by
    have hngt : ¬ (execP > MAX_PRICE) := fun h =>
      Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hExecMax) (UInt64.lt_iff_toNat_lt.mp h)
    simp [beq_false_of_ne hExecPos, hngt]
  have hBandB : (!(((s.readU8 o == 1) || (s.readU8 o == 4)) && (s.readU64 (o + 24) != 0)) &&
      decide ((if execP ≥ s.readU64 (o + 32) then execP - s.readU64 (o + 32)
        else s.readU64 (o + 32) - execP) > maxDelta)) = false := by
    rcases hBand with ⟨h14, hnz⟩ | hle
    · rcases h14 with h1 | h4
      · simp [h1, bne_iff_ne.mpr hnz]
      · simp [h4, bne_iff_ne.mpr hnz]
    · have hngt : ¬ ((if execP ≥ s.readU64 (o + 32) then execP - s.readU64 (o + 32)
        else s.readU64 (o + 32) - execP) > maxDelta) := fun h =>
        Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hle) (UInt64.lt_iff_toNat_lt.mp h)
      simp [hngt]
  have hFillNz : ((if s.readU64 (o + 16) < s.readU64 (orderPtrAt d j + OrdOff.remainingQty)
      then s.readU64 (o + 16) else s.readU64 (orderPtrAt d j + OrdOff.remainingQty)) == 0) = false := by
    apply beq_false_of_ne
    split
    · exact hQty
    · exact hRem
  have hOpGe : d.toNat + 256 ≤ (orderPtrAt d j).toNat ∧ (orderPtrAt d j).toNat + 80 ≤ d.toNat + 896 := by
    have hjN : j.toNat < 8 := hj
    have h80 : (80 : UInt64).toNat = 80 := rfl
    have h256 : (256 : UInt64).toNat = 256 := rfl
    have hMul : (j * 80).toNat = j.toNat * 80 := by
      rw [UInt64.toNat_mul, h80, Nat.mod_eq_of_lt (by omega)]
    have hA1 : (d + 256).toNat = d.toNat + 256 := by
      rw [UInt64.toNat_add, h256, Nat.mod_eq_of_lt (by omega)]
    have hA2 : (d + 256 + j * 80).toNat = d.toNat + 256 + j.toNat * 80 := by
      rw [UInt64.toNat_add, hA1, hMul, Nat.mod_eq_of_lt (by omega)]
    change d.toNat + 256 ≤ (d + 256 + j * 80).toNat ∧ (d + 256 + j * 80).toNat + 80 ≤ d.toNat + 896
    omega
  let fillQty := if s.readU64 (o + 16) < s.readU64 (orderPtrAt d j + OrdOff.remainingQty)
    then s.readU64 (o + 16) else s.readU64 (orderPtrAt d j + OrdOff.remainingQty)
  let rem' := s.readU64 (orderPtrAt d j + OrdOff.remainingQty) - fillQty
  let sA := s2.writeU64 (orderPtrAt d j + OrdOff.remainingQty) rem'
  let sB := if rem' == 0 then (sA.writeU8 (orderPtrAt d j + OrdOff.active) 0).writeU8
      (orderPtrAt d j + OrdOff.ocoLink) OCO_NONE else sA
  let tOut := (sB.writeU64 (d + q) execP).writeU64 (d + (q + 8)) fillQty
  have ⟨hRemOut, hPOut, hQOut⟩ := postCommit_reads (rem' := rem') (execP := execP) (fillQty' := fillQty)
    (s2 := s2) hd hq hOpGe
  refine ⟨tOut, ?_, hRemOut, hPOut, hQOut⟩
  unfold tryFillOrderSlot
  apply bind_load8
  simp only [hActB, Bool.false_eq_true, ↓reduceIte]
  apply bind_load64
  apply bind_load64
  simp only [hMidB, Bool.false_eq_true, ↓reduceIte]
  apply bind_load64
  simp only [hRemB, Bool.false_eq_true, ↓reduceIte]
  apply bind_load64
  simp only [hExpB, Bool.false_eq_true, ↓reduceIte]
  apply bind_load8
  apply bind_load8
  apply bind_load64
  apply bind_load64
  apply bind_load64
  apply bind_load64
  apply bind_load8
  simp only [UInt64.add_zero, hOppB, Bool.false_eq_true, ↓reduceIte]
  apply bind_load8
  simp only [hRedB, Bool.false_eq_true, ↓reduceIte]
  apply bind_load8
  simp only [hPauseB, Bool.false_eq_true, ↓reduceIte]
  apply bind_load8
  apply bind_load64
  apply bind_load64
  apply bind_load64
  rw [bind_ok_iff]
  refine ⟨maxDelta, s1, hMaxDelta, ?_⟩
  simp only [hPostB, Bool.false_eq_true, ↓reduceIte]
  rcases hKind with ⟨hT, hEx⟩ | ⟨hT, hEx⟩ | ⟨hT, hTr, hPa, td, s1b, hCeil, hEx⟩
  · have e1 : (OrdType.stopLoss == OrdType.limit) = false := by decide
    have hTailS2 := latchedTail_ok (d := d) (q := q) (j := j) (now := now) (maxDelta := maxDelta)
      (execP := execP) (rem := s.readU64 (orderPtrAt d j + OrdOff.remainingQty))
      (maxQty := s.readU64 (o + 16)) (takerLim := s.readU64 (o + 24)) (markP := s.readU64 (o + 32))
      (mid := s.readU64 (o + 8)) (mode := s.readU8 o) (takerIsLong := s.readU8 (o + 1))
      (flags := s.readU8 (orderPtrAt d j + OrdOff.flags)) (otype := OrdType.stopLoss)
      (s2 := s2) hExecB hBandB hLim hFokB hFillNz (by decide) hOco
    simp only [hT, e1, hTrigB, beq_self_eq_true, Bool.false_eq_true, Bool.not_true,
      Bool.and_false, Bool.false_and, ↓reduceIte]
    exact (bind_ok_iff ..).mpr ⟨execP, s2, hEx, hTailS2⟩
  · have e1 : (OrdType.takeProfit == OrdType.limit) = false := by decide
    have e2 : (OrdType.takeProfit == OrdType.stopLoss) = false := by decide
    have hTailS2 := latchedTail_ok (d := d) (q := q) (j := j) (now := now) (maxDelta := maxDelta)
      (execP := execP) (rem := s.readU64 (orderPtrAt d j + OrdOff.remainingQty))
      (maxQty := s.readU64 (o + 16)) (takerLim := s.readU64 (o + 24)) (markP := s.readU64 (o + 32))
      (mid := s.readU64 (o + 8)) (mode := s.readU8 o) (takerIsLong := s.readU8 (o + 1))
      (flags := s.readU8 (orderPtrAt d j + OrdOff.flags)) (otype := OrdType.takeProfit)
      (s2 := s2) hExecB hBandB hLim hFokB hFillNz (by decide) hOco
    simp only [hT, e1, e2, hTrigB, beq_self_eq_true, Bool.false_eq_true, Bool.not_true,
      Bool.and_false, Bool.false_and, ↓reduceIte]
    exact (bind_ok_iff ..).mpr ⟨execP, s2, hEx, hTailS2⟩
  · have e1 : (OrdType.trailingStop == OrdType.limit) = false := by decide
    have e2 : (OrdType.trailingStop == OrdType.stopLoss) = false := by decide
    have e3 : (OrdType.trailingStop == OrdType.takeProfit) = false := by decide
    have hTrB : (s.readU64 (orderPtrAt d j + OrdOff.triggerPrice) == 0 ||
        s.readU64 (orderPtrAt d j + OrdOff.paramA) == 0) = false := by
      simp [beq_false_of_ne hTr, beq_false_of_ne hPa]
    have hTailS2 := latchedTail_ok (d := d) (q := q) (j := j) (now := now) (maxDelta := maxDelta)
      (execP := execP) (rem := s.readU64 (orderPtrAt d j + OrdOff.remainingQty))
      (maxQty := s.readU64 (o + 16)) (takerLim := s.readU64 (o + 24)) (markP := s.readU64 (o + 32))
      (mid := s.readU64 (o + 8)) (mode := s.readU8 o) (takerIsLong := s.readU8 (o + 1))
      (flags := s.readU8 (orderPtrAt d j + OrdOff.flags)) (otype := OrdType.trailingStop)
      (s2 := s2) hExecB hBandB hLim hFokB hFillNz (by decide) hOco
    simp only [hT, e1, e2, e3, hTrB, hTrigB, beq_self_eq_true, Bool.false_eq_true, Bool.not_true,
      Bool.and_false, Bool.false_and, ↓reduceIte]
    exact (bind_ok_iff ..).mpr ⟨td, s1b, hCeil, (bind_ok_iff ..).mpr ⟨execP, s2, hEx, hTailS2⟩⟩

end LatchedRetrace

/-- Exact arithmetic specification of `ewmaAfterHoursBanded`: computes the exact after-hours candidate
    mark, and when `ahBandBps ≠ 0`, computes `bandDelta = ⌊lastLive * ahBandBps / 10_000⌋` and returns
    `clampAfterHoursBandU64` directionally around `lastLive`. -/
theorem ewmaAfterHoursBanded_exact {d mark last now move maxStep premium decay horizon price : UInt64}
    {s t : SvmState} (room : 24 ≤ s.stackSp.toNat)
    (hBps : (d + EwoOff.ahBandBps).toNat + 2 ≤ 2 ^ 64)
    (hLive : (d + EwoOff.lastLivePrice).toNat + 8 ≤ 2 ^ 64)
    (hDisj1 : s.stackSp.toNat ≤ (d + EwoOff.ahBandBps).toNat)
    (hDisj2 : s.stackSp.toNat ≤ (d + EwoOff.lastLivePrice).toNat)
    (h : TypedEwmaAndOcoSpecs.ewmaAfterHoursBanded d mark last now move maxStep premium decay horizon s =
      .ok price t) :
    let up := decide (premium > PREM_ZERO)
    let mag := if premium > PREM_ZERO then premium - PREM_ZERO else PREM_ZERO - premium
    let step := mark.toNat * min mag.toNat (move * 100).toNat / POS_SCALE.toNat
    let raw := step * min (now.toNat - last.toNat) decay.toNat / horizon.toNat
    let nudge := UInt64.ofNat (min raw maxStep.toNat)
    let cand := if premium > PREM_ZERO then if mark + nudge ≤ MAX_PRICE then mark + nudge else MAX_PRICE
      else if mark > nudge + BPS_DEN then mark - nudge else BPS_DEN
    let bandBps := s.readU16 (d + EwoOff.ahBandBps)
    let lastLive := s.readU64 (d + EwoOff.lastLivePrice)
    0 < horizon.toNat ∧
    (bandBps = 0 → price = cand) ∧
    (bandBps ≠ 0 → ∃ bandDelta : UInt64,
      bandDelta.toNat = lastLive.toNat * bandBps.toNat / BPS_DEN.toNat ∧
      price = EwmaOracle.clampAfterHoursBandU64 mark cand lastLive bandDelta bandBps up) := by
  unfold TypedEwmaAndOcoSpecs.ewmaAfterHoursBanded TypedEwmaAndOcoSpecs.md at h
  svm_symexec +split h
  all_goals
    have el : (if now > last then now - last else 0).toNat = now.toNat - last.toNat := by
      split
      all_goals u64_arith
    simp only [TypedOracleAmmSpecs.minWord, el] at hmulDiv_2 hmulDiv_2_1
  · have hBpsEq : t.readU16 (d + EwoOff.ahBandBps) = s.readU16 (d + EwoOff.ahBandBps) :=
      readU16_eq_of_memEqRange hBps fun x hx =>
        hframe.mem x fun hlt => by
          rcases hlt with hlt | hf
          · simp only [inSpan] at hx
            omega
          · exact hf
    refine ⟨hmulDiv_1_1, fun _ => ?_, fun hnz => absurd (by simpa [hBpsEq] using hc) hnz⟩
    rw [← hmulDiv_2, ← hmulDiv_2_1, ← TypedOracleAmmSpecs.minWord raw maxStep, UInt64.ofNat_toNat, hret]
  · have hBpsEq : s₂.readU16 (d + EwoOff.ahBandBps) = s.readU16 (d + EwoOff.ahBandBps) :=
      readU16_eq_of_memEqRange hBps fun x hx =>
        (hF₁.trans hF₂).mem x fun hlt => by
          rcases hlt with hlt | hf
          · simp only [inSpan] at hx
            omega
          · exact hf.elim id id
    have hLiveEq : s₂.readU64 (d + EwoOff.lastLivePrice) = s.readU64 (d + EwoOff.lastLivePrice) :=
      readU64_eq_of_memEqRange hLive fun x hx =>
        (hF₁.trans hF₂).mem x fun hlt => by
          rcases hlt with hlt | hf
          · simp only [inSpan] at hx
            omega
          · exact hf.elim id id
    refine ⟨hmulDiv_1_1, fun hz => absurd (by simpa [hBpsEq] using hz) hc, fun _ => ?_⟩
    refine ⟨bandDelta, ?_, ?_⟩
    · simpa [hBpsEq, hLiveEq] using hmulDiv_2_2
    · rw [← hmulDiv_2, ← hmulDiv_2_1, ← TypedOracleAmmSpecs.minWord raw maxStep, UInt64.ofNat_toNat, hret,
        hBpsEq, hLiveEq]
end Percolator.Verify.TypedCompanionStrengthened
