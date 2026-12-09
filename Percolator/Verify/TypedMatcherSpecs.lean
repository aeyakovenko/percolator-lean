/-
  Percolator.Verify.TypedMatcherSpecs — handler proofs for `Percolator/Matcher.lean`.
  Pure kernel: `[propext, Classical.choice, Quot.sound]`. 0 sorry, 0 custom axioms.
-/
import LeanSVM.Verify
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.MathAuto
import Percolator.Matcher

namespace Percolator.Verify.TypedMatcherSpecs

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable
  requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify hiding bind_rawLoadU8_ok bind_rawLoadU16_ok bind_rawLoadU32_ok
  bind_rawLoadU64_ok bind_loadU8_ok bind_loadU16_ok bind_loadU32_ok bind_loadU64_ok
  bind_storeU8_ok bind_storeU64_ok bind_require_ok bind_pureM_ok bind_pureM_unit_ok
  bind_solanaPure_ok bind_checkedAdd64_ok bind_checkedSub64_ok bind_checkedMul64_ok
open LeanSVM.Verify.SvmPeel LeanSVM.Verify.PeelFrameAuto LeanSVM.Verify.DoStep
open LeanSVM.Input LeanSVM.CPI LeanSVM.Math LeanSVM.Verify.MathAuto Percolator Percolator.Matcher

open Lean Elab Tactic Meta in
local elab "pk " h:ident : tactic => withMainContext do
  let some (_, lhs, _) := (← instantiateMVars (← getLocalDeclFromUserName h.getId).type).eq? | throwError "pk"
  let a := lhs.appFn!.headBeta
  let head := if a.isAppOf ``Bind.bind && a.getAppArgs.size ≥ 5 then
    a.getAppArgs[4]!.getAppFn.constName?.getD .anonymous else .anonymous
  let ls : List (Name × Bool × Name) := [
    (``LeanSVM.SolanaM.require, true, `bind_require_ok),
    (``LeanSVM.checkedAdd64, false, `bind_checkedAdd64_ok), (``LeanSVM.checkedSub64, false, `bind_checkedSub64_ok),
    (``LeanSVM.loadU8, false, `bind_loadU8_ok), (``LeanSVM.loadU16, false, `bind_loadU16_ok),
    (``LeanSVM.loadU32, false, `bind_loadU32_ok), (``LeanSVM.loadU64, false, `bind_loadU64_ok),
    (``LeanSVM.rawLoadU8, false, `bind_rawLoadU8_ok), (``LeanSVM.storeU8, false, `bind_storeU8_ok),
    (``LeanSVM.storeU32, false, `bind_storeU32_ok), (``LeanSVM.storeU64, false, `bind_storeU64_ok),
    (``LeanSVM.AccountView.dataLen, false, `bind_dataLen_ok),
    (``LeanSVM.AccountView.isSigner, false, `bind_isSigner_ok),
    (``LeanSVM.AccountView.isWritable, false, `bind_isWritable_ok), (``LeanSVM.pubkeyEq, false, `bind_pubkeyEq_ok)]
  if let some (_, isReq, n) := ls.find? (·.1 == head) then
    let l := mkIdent (`LeanSVM.Verify.SvmPeel ++ n)
    if isReq || head == ``LeanSVM.checkedAdd64 || head == ``LeanSVM.checkedSub64 then
      let hg := mkIdent `hg
      evalTactic (← `(tactic| (replace $h:ident := $l $h; obtain ⟨$hg:ident, $h:ident⟩ := $h)))
      if isReq then evalTactic (← `(tactic| svm_norm_guard $hg))
    else evalTactic (← `(tactic| replace $h:ident := $l $h))
    evalTactic (← `(tactic| svm_clean $h))
  else throwError "pk: {head}"

local macro "pks " h:ident : tactic => `(tactic| repeat pk $h)

/-! ### Arithmetic & Span Framing Helpers -/

private theorem nat272 : PropOff.size.toNat = 272 := rfl
private theorem nat34 : (PropOff.size >>> 3).toNat = 34 := rfl
private theorem natBps : BPS_DEN.toNat = 10000 := rfl
private theorem stack_lt_acc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide

private theorem addN (a b : UInt64) (n : Nat) (hb : b.toNat = n) (h : a.toNat + n < 2 ^ 64) :
    (a + b).toNat = a.toNat + n := by rw [toNat_add_eq (by simpa only [hb] using h), hb]

private theorem mulN (a : UInt64) (c : Nat) (hc : (UInt64.ofNat c).toNat = c)
    (h : a.toNat * c < 2 ^ 64) : (a * UInt64.ofNat c).toNat = a.toNat * c := by
  rw [toNat_mul_eq (by simpa only [hc] using h), hc]

private theorem effLe (raw maxMove : UInt64) :
    (if raw > maxMove then maxMove else raw).toNat ≤ maxMove.toNat := by split <;> u64_arith

private theorem fillLe (maxQty maxFill : UInt64) :
    (if maxQty < maxFill then maxQty else maxFill).toNat ≤ maxQty.toNat ∧
    (if maxQty < maxFill then maxQty else maxFill).toNat ≤ maxFill.toNat := by
  split <;> constructor <;> u64_arith

private theorem spreadBuy (mark eff maxMove delta exec : Nat)
    (he : eff ≤ maxMove) (hd : delta = mark * eff / 10000) (hx : exec = mark + delta) :
    mark ≤ exec ∧ exec - mark ≤ mark * maxMove / 10000 := by
  have := Nat.div_le_div_right (c := 10000) (Nat.mul_le_mul_left mark he); omega

private theorem spreadSell (mark eff maxMove delta exec : Nat) (hm : 1 ≤ mark) (he : eff ≤ maxMove)
    (hd : delta = mark * eff / 10000) (hx : (delta < mark ∧ exec = mark - delta) ∨ (mark ≤ delta ∧ exec = 1)) :
    exec ≤ mark ∧ mark - exec ≤ mark * maxMove / 10000 := by
  have := Nat.div_le_div_right (c := 10000) (Nat.mul_le_mul_left mark he)
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩ <;> omega

local macro "span_out" : tactic => `(tactic| (intros; simp only [inSpan, inSpanNat, UInt64.reduceToNat] at *; omega))

private theorem dOff {d off : Ptr} (n : Nat) (ho : off.toNat = n) (hD : d.toNat + 272 ≤ 2 ^ 64)
    (hn : n < 272) : (d + off).toNat = d.toNat + n := addN d off n ho (by omega)

private theorem frU8 {s s0 : SvmState} {a : Ptr} {v : UInt8} {R : Ptr → Prop}
    (hR : ∀ x, inSpan a 1 x → R x) (hPrev : memEqOutside s.mem s0.mem R) :
    memEqOutside (s.writeU8 a v).mem s0.mem R :=
  memEqOutside_trans (fun x hx => mem_writeU8_outside s a x v (fun h => hx (hR x h))) hPrev

private theorem frU32 {s s0 : SvmState} {a : Ptr} {v : UInt32} {R : Ptr → Prop}
    (hR : ∀ x, inSpan a 4 x → R x) (hW : a.toNat + 4 ≤ 2 ^ 64) (hPrev : memEqOutside s.mem s0.mem R) :
    memEqOutside (s.writeU32 a v).mem s0.mem R :=
  memEqOutside_trans (fun x hx => mem_writeU32_outside s a x v hW (fun h => hx (hR x h))) hPrev

private theorem frU64 {s s0 : SvmState} {a v : UInt64} {R : Ptr → Prop}
    (hR : ∀ x, inSpan a 8 x → R x) (hW : a.toNat + 8 ≤ 2 ^ 64) (hPrev : memEqOutside s.mem s0.mem R) :
    memEqOutside (s.writeU64 a v).mem s0.mem R :=
  memEqOutside_trans (fun x hx => mem_writeU64_outside_span s a x v hW (fun h => hx (hR x h))) hPrev

private theorem frPk {s s0 : SvmState} {a : Ptr} {k : Pubkey} {R : Ptr → Prop}
    (hR : ∀ x, inSpan a 32 x → R x) (hW : a.toNat + 32 ≤ 2 ^ 64) (hPrev : memEqOutside s.mem s0.mem R) :
    memEqOutside (writePubkey s a k).mem s0.mem R :=
  memEqOutside_trans (fun x hx => mem_writePubkey_outside_span s a x k hW (fun h => hx (hR x h))) hPrev

private theorem mulDiv_step (a b den q : UInt64) (s s' : SvmState)
    (hLo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : mulDiv64 a b den s = .ok q s') :
    q.toNat = a.toNat * b.toNat / den.toNat ∧
    s.stackSp.toNat ≤ s'.stackSp.toNat + 8 ∧ s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
  have ⟨_, hq, _, _⟩ := mulDiv64_lift hLo h; have hSp := (mulDiv64_ok_spec a b den q s s' hLo h).2.2.1
  refine ⟨hq, ?_, ?_, WritesWithin.mulDiv64_stack_frame a b den q s s' hLo hHi h⟩
  all_goals rcases hSp with hSp | hSp <;> rw [hSp] <;>
    (try rw [toNat_sub_eq (b := 8) hLo]) <;> (try simp only [UInt64.reduceToNat] at *) <;> omega

/-! ### Loops & PureOp Instances -/

private theorem scan_pure (ix k i maxFill : UInt64) (buy sell : Notional) :
    PureM (scanBatchNotionals ix i k maxFill buy sell) := by
  intro s r s' h
  suffices ∀ n i buy sell s r s', k.toNat - i.toNat = n → scanBatchNotionals ix i k maxFill buy sell s = .ok r s' →
      s' = s from this (k.toNat - i.toNat) i buy sell s r s' rfl h
  intro n; induction n with
  | zero =>
    intro i buy sell s r s' hn hok; have hge : ¬ i < k := fun hlt => absurd (lt_iff_toNat.mp hlt) (by omega)
    rw [scanBatchNotionals.eq_def] at hok; simp only [hge, ↓reduceDIte, Pure.pure, SolanaM.pure] at hok
    exact ((pure_ok_iff ..).mp hok).2
  | succ n ih =>
    intro i buy sell s r s' hn hok; have hlt : i < k := lt_iff_toNat.mpr (by omega)
    rw [scanBatchNotionals.eq_def] at hok; simp only [hlt, ↓reduceDIte] at hok; svm_peel_ext_all hok
    have hstep := addN i 1 1 rfl (by have := k.toNat_lt; omega)
    rcases (do_ite_ok_iff _ _ _ _ _ _).mp hok with ⟨_, hok⟩ | ⟨_, hok⟩ <;>
      exact ih (i + 1) _ _ s r s' (by rw [hstep]; omega) hok

private theorem check_pure (d : Ptr) (mid i count : UInt64) : PureM (checkMarketAllowedLoop d mid i count) := by
  intro s r s' h
  suffices ∀ n i s r s', count.toNat - i.toNat = n → checkMarketAllowedLoop d mid i count s = .ok r s' → s' = s from
    this (count.toNat - i.toNat) i s r s' rfl h
  intro n; induction n with
  | zero =>
    intro i s r s' hn hok; have hge : ¬ i < count := fun hlt => absurd (lt_iff_toNat.mp hlt) (by omega)
    rw [checkMarketAllowedLoop.eq_def] at hok; simp only [hge, ↓reduceDIte] at hok
    exact absurd hok (do_fail_ne_ok _ _ _ _)
  | succ n ih =>
    intro i s r s' hn hok; have hlt : i < count := lt_iff_toNat.mpr (by omega)
    rw [checkMarketAllowedLoop.eq_def] at hok; simp only [hlt, ↓reduceDIte] at hok; svm_peel_ext_all hok
    by_cases hv : s.readU64 (d + (PropOff.allowedMarkets + i * 8)) == mid
    · simp only [hv, ↓reduceIte] at hok; exact ((pure_ok_iff ..).mp hok).2
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hok
      exact ih (i + 1) s r s' (by rw [addN i 1 1 rfl (by have := count.toNat_lt; omega)]; omega) hok

private instance (ix k i maxFill : UInt64) (buy sell : Notional) :
    PureOp (scanBatchNotionals ix i k maxFill buy sell) := ⟨scan_pure ix k i maxFill buy sell⟩
private instance (d mid i count : UInt64) : PureOp (checkMarketAllowedLoop d mid i count) :=
  ⟨check_pure d mid i count⟩

private theorem copyAllowed_ww (dst src count : UInt64)
    (hc : count.toNat ≤ 8) (hd : dst.toNat + count.toNat * 8 < 2 ^ 64) :
    WritesWithin (inSpanNat dst (count.toNat * 8)) (copyAllowedMarketsLoop dst src 0 count) := by
  suffices ∀ n (i : UInt64), count.toNat - i.toNat = n → i.toNat ≤ count.toNat →
      WritesWithin (inSpanNat (dst + i * 8) (n * 8)) (copyAllowedMarketsLoop dst src i count) by
    simpa [show ((0 : UInt64) * 8) = 0 from rfl, u64_add_0] using this count.toNat 0 (by simp) (Nat.zero_le _)
  intro n; induction n with
  | zero =>
    intro i _ _ s _ s' hok x _; have hge : ¬ i < count := fun hlt => absurd (lt_iff_toNat.mp hlt) (by omega)
    rw [copyAllowedMarketsLoop.eq_def] at hok; simp only [hge, ↓reduceDIte, Pure.pure, SolanaM.pure] at hok
    cases ((pure_ok_iff ..).mp hok).2; rfl
  | succ n ih =>
    intro i hn hi s _ s' hok x hx; have hlt : i < count := lt_iff_toNat.mpr (by omega)
    rw [copyAllowedMarketsLoop.eq_def] at hok; simp only [hlt, ↓reduceDIte] at hok; svm_peel_ext_all hok
    have hstep := addN i 1 1 rfl (by have := count.toNat_lt; omega)
    have hmul := mulN i 8 rfl (by omega); have hadd := addN dst (i * 8) (i.toNat * 8) hmul (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hmul' : ((i + 1) * 8).toNat = (i.toNat + 1) * 8 := by rw [toNat_mul_eq (by rw [hstep, h8]; omega), hstep, h8]
    have hnext := addN dst ((i + 1) * 8) ((i.toNat + 1) * 8) hmul' (by omega)
    have hxR : ¬ inSpanNat (dst + (i + 1) * 8) (n * 8) x := fun hy => hx <| by
      unfold inSpanNat at hy ⊢; rw [hnext] at hy; rw [hadd]; omega
    rw [ih (i + 1) (by rw [hstep]; omega) (by rw [hstep]; omega)
      (s.writeU64 (dst + i * 8) (s.readU64 (src + i * 8))) () s' hok x hxR]
    refine mem_writeU64_outside_span _ _ _ _ (by rw [hadd]; omega) (fun hin => hx ?_)
    unfold inSpan at hin; unfold inSpanNat; rw [hadd]; rw [h8] at hin; omega

/-! ### Update / Init / Return Header Paint Specs -/

private def reparam (s : SvmState) (d : Ptr) (paused : UInt8) (half impact maxF : UInt64) : SvmState :=
  (((s.writeU8 (d + PropOff.paused) paused).writeU64 (d + PropOff.halfSpreadBps) half).writeU64
    (d + PropOff.impactBps) impact).writeU64 (d + PropOff.maxFillQty) maxF

private theorem reparam_spec (s : SvmState) (d : Ptr) (paused : UInt8) (half impact maxF : UInt64)
    (hD : d.toNat + 272 ≤ 2 ^ 64) :
    memEqOutside (reparam s d paused half impact maxF).mem s.mem (inSpanNat (d + 176) 25) ∧
    (reparam s d paused half impact maxF).readU64 (d + PropOff.halfSpreadBps) = half ∧
    (reparam s d paused half impact maxF).readU64 (d + PropOff.impactBps) = impact ∧
    (reparam s d paused half impact maxF).readU64 (d + PropOff.maxFillQty) = maxF := by
  have a176 := dOff 176 (off := PropOff.halfSpreadBps) rfl hD (by decide)
  have a184 := dOff 184 (off := PropOff.impactBps) rfl hD (by decide)
  have a192 := dOff 192 (off := PropOff.maxFillQty) rfl hD (by decide)
  have a200 := dOff 200 (off := PropOff.paused) rfl hD (by decide)
  have a176' := dOff 176 (off := 176) rfl hD (by decide)
  let s1 := s.writeU8 (d + PropOff.paused) paused; let s2 := s1.writeU64 (d + PropOff.halfSpreadBps) half
  let s3 := s2.writeU64 (d + PropOff.impactBps) impact; let s4 := s3.writeU64 (d + PropOff.maxFillQty) maxF
  have f192 : memEqOutside s4.mem s3.mem (inSpanNat (d + PropOff.maxFillQty) 8) :=
    frU64 (by span_out) (by omega) (fun _ _ => rfl)
  have f184 : memEqOutside s4.mem s2.mem (inSpanNat (d + PropOff.impactBps) 16) :=
    memEqOutside_trans (memEqOutside_weaken f192 (by span_out)) (frU64 (by span_out) (by omega) (fun _ _ => rfl))
  unfold reparam; refine ⟨memEqOutside_trans (memEqOutside_weaken f184 (by span_out)) <|
    frU64 (by span_out) (by omega) <| frU8 (by span_out) (fun _ _ => rfl),
    by rw [readU64_eq_of_mem_eq_outside (by omega) f184 (by span_out), readU64_writeU64_same'],
    by rw [readU64_eq_of_mem_eq_outside (by omega) f192 (by span_out), readU64_writeU64_same'],
    readU64_writeU64_same' _ _ _⟩

private def painted (s : SvmState) (d : Ptr) (k : Pubkey) (half impact maxF : UInt64)
    (paused cnt : UInt8) : SvmState :=
  (writePubkey ((s.writeU32 (d + PropOff.magic) MAGIC_MRET).writeU32 (d + PropOff.status) 0)
      (d + PropOff.owner) k).writeU64 (d + PropOff.halfSpreadBps) half
    |>.writeU64 (d + PropOff.impactBps) impact |>.writeU64 (d + PropOff.maxFillQty) maxF
    |>.writeU8 (d + PropOff.paused) paused |>.writeU8 (d + PropOff.allowedCount) cnt

private theorem painted_spec (s : SvmState) (d : Ptr) (k : Pubkey) (half impact maxF : UInt64)
    (paused cnt : UInt8) (hD : d.toNat + 272 ≤ 2 ^ 64) :
    memEqOutside (painted s d k half impact maxF paused cnt).mem s.mem (inSpanNat d 272) ∧
    (painted s d k half impact maxF paused cnt).readU32 (d + PropOff.magic) = MAGIC_MRET ∧
    readPubkey (painted s d k half impact maxF paused cnt) (d + PropOff.owner) = k ∧
    (painted s d k half impact maxF paused cnt).readU64 (d + PropOff.halfSpreadBps) = half ∧
    (painted s d k half impact maxF paused cnt).readU64 (d + PropOff.impactBps) = impact ∧
    (painted s d k half impact maxF paused cnt).readU64 (d + PropOff.maxFillQty) = maxF := by
  have a0 := dOff 0 (off := PropOff.magic) rfl hD (by decide)
  have a4 := dOff 4 (off := PropOff.status) rfl hD (by decide)
  have a144 := dOff 144 (off := PropOff.owner) rfl hD (by decide)
  have a176 := dOff 176 (off := PropOff.halfSpreadBps) rfl hD (by decide)
  have a184 := dOff 184 (off := PropOff.impactBps) rfl hD (by decide)
  have a192 := dOff 192 (off := PropOff.maxFillQty) rfl hD (by decide)
  have a200 := dOff 200 (off := PropOff.paused) rfl hD (by decide)
  have a201 := dOff 201 (off := PropOff.allowedCount) rfl hD (by decide)
  let s1 := s.writeU32 (d + PropOff.magic) MAGIC_MRET
  let s2 := writePubkey (s1.writeU32 (d + PropOff.status) 0) (d + PropOff.owner) k
  let s3 := s2.writeU64 (d + PropOff.halfSpreadBps) half; let s4 := s3.writeU64 (d + PropOff.impactBps) impact
  let s5 := s4.writeU64 (d + PropOff.maxFillQty) maxF
  let s6 := (s5.writeU8 (d + PropOff.paused) paused).writeU8 (d + PropOff.allowedCount) cnt
  have f200 : memEqOutside s6.mem s5.mem (inSpanNat (d + PropOff.paused) 2) :=
    frU8 (by span_out) <| frU8 (by span_out) (fun _ _ => rfl)
  have f192 : memEqOutside s6.mem s4.mem (inSpanNat (d + PropOff.maxFillQty) 10) :=
    memEqOutside_trans (memEqOutside_weaken f200 (by span_out)) (frU64 (by span_out) (by omega) (fun _ _ => rfl))
  have f184 : memEqOutside s6.mem s3.mem (inSpanNat (d + PropOff.impactBps) 18) :=
    memEqOutside_trans (memEqOutside_weaken f192 (by span_out)) (frU64 (by span_out) (by omega) (fun _ _ => rfl))
  have f176 : memEqOutside s6.mem s2.mem (inSpanNat (d + PropOff.halfSpreadBps) 26) :=
    memEqOutside_trans (memEqOutside_weaken f184 (by span_out)) (frU64 (by span_out) (by omega) (fun _ _ => rfl))
  have f4 : memEqOutside s6.mem s1.mem (inSpanNat (d + PropOff.status) 198) :=
    memEqOutside_trans (memEqOutside_weaken f176 (by span_out)) <|
      frPk (by span_out) (by omega) <| frU32 (by span_out) (by omega) (fun _ _ => rfl)
  unfold painted; refine ⟨memEqOutside_trans (memEqOutside_weaken f4 (by span_out))
    (frU32 (by span_out) (by omega) (fun _ _ => rfl)),
    by rw [readU32_eq_of_mem_eq_outside (by omega) f4 (by span_out), readU32_writeU32_same],
    by rw [readPubkey_eq_of_mem_eq_outside (by omega) f176 (by span_out), readPubkey_writePubkey_same _ _ _ (by omega)],
    by rw [readU64_eq_of_mem_eq_outside (by omega) f184 (by span_out), readU64_writeU64_same'],
    by rw [readU64_eq_of_mem_eq_outside (by omega) f192 (by span_out), readU64_writeU64_same'],
    by rw [readU64_eq_of_mem_eq_outside (by omega) f200 (by span_out), readU64_writeU64_same']⟩

/-! ### Quote Specification & Loop Proof -/

def legBuying (mode side : UInt8) : Bool := (mode != 1 && side != 0) || (mode == 1 && side == 0)

private theorem offerIsBuying_leg (mode side : UInt8) : offerIsBuying mode side = legBuying mode side := by
  unfold offerIsBuying legBuying; cases h1 : (mode == 1) <;> cases h0 : (side == 0) <;> simp_all [bne]

def QuoteLeg (s0 s' : SvmState) (d ix j : UInt64) : Prop :=
  let o := (ix + 32) + j * 48
  let mode := s0.readU8 o
  let side := s0.readU8 (o + 1)
  let maxQty := s0.readU64 (o + 16)
  let mark := s0.readU64 (o + 32)
  let maxMove := s0.readU64 (o + 40)
  let maxFill := s0.readU64 (d + PropOff.maxFillQty)
  let fill := if maxQty < maxFill then maxQty else maxFill
  let exec := s'.readU64 (d + (PropOff.quotesBase + j * 16))
  (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧
  0 < maxQty.toNat ∧ 0 < mark.toNat ∧
  s'.readU64 (d + ((PropOff.quotesBase + j * 16) + 8)) = fill ∧
  fill.toNat ≤ maxQty.toNat ∧ fill.toNat ≤ maxFill.toNat ∧
  ((legBuying mode side = true ∧ mark.toNat ≤ exec.toNat ∧
      exec.toNat - mark.toNat ≤ mark.toNat * maxMove.toNat / 10000) ∨
   (legBuying mode side = false ∧ exec.toNat ≤ mark.toNat ∧
      mark.toNat - exec.toNat ≤ mark.toNat * maxMove.toNat / 10000))

private theorem reads_at_iter (s s0 : SvmState) (d ix ixLen i : UInt64)
    (hD : d.toNat + 272 ≤ 2 ^ 64) (hIxW : ix.toNat + ixLen.toNat ≤ 2 ^ 64)
    (hLenI : 32 + (i.toNat + 1) * 48 ≤ ixLen.toNat) (hDisj : spansDisjoint d PropOff.size ix ixLen)
    (hAcc : ACC_MEM_LO.toNat ≤ d.toNat) (hIxA : ACC_MEM_LO.toNat ≤ ix.toNat) (hi : i.toNat ≤ 7)
    (hMem : memEqOutside s.mem s0.mem
      (fun x => inSpanNat (d + 16) (i.toNat * 16) x ∨ x.toNat < STACK_MEM_HI.toNat)) :
    let o := (ix + 32) + i * 48
    s.readU8 o = s0.readU8 o ∧ s.readU8 (o + 1) = s0.readU8 (o + 1) ∧
    s.readU64 (o + 16) = s0.readU64 (o + 16) ∧ s.readU64 (o + 32) = s0.readU64 (o + 32) ∧
    s.readU64 (o + 40) = s0.readU64 (o + 40) ∧
    s.readU64 (d + PropOff.maxFillQty) = s0.readU64 (d + PropOff.maxFillQty) := by
  have hm := mulN i 48 rfl (by omega); have h32a := addN ix 32 32 rfl (by omega)
  have hO : ((ix + 32) + i * 48).toNat = ix.toNat + 32 + i.toNat * 48 := by
    rw [addN (ix + 32) (i * 48) (i.toNat * 48) hm (by rw [h32a]; omega), h32a]
  have hD16 := addN d 16 16 rfl (by omega); have hMF := addN d PropOff.maxFillQty 192 rfl (by omega)
  have hStack := stack_lt_acc
  have hDisj' : d.toNat + 272 ≤ ix.toNat ∨ ix.toNat + ixLen.toNat ≤ d.toNat := by
    simpa [spansDisjoint, nat272] using hDisj
  have off_u8 (off : UInt64) (hoff : off.toNat < 48) :
      s.readU8 ((ix + 32) + i * 48 + off) = s0.readU8 ((ix + 32) + i * 48 + off) := by
    have hA := addN ((ix + 32) + i * 48) off off.toNat rfl (by omega)
    exact readU8_eq_of_mem_eq_outside hMem (by unfold inSpanNat; rw [hD16, hA, hO]; omega)
  have off_u64 (off : UInt64) (hoff : off.toNat + 8 ≤ 48) :
      s.readU64 ((ix + 32) + i * 48 + off) = s0.readU64 ((ix + 32) + i * 48 + off) := by
    have hA := addN ((ix + 32) + i * 48) off off.toNat rfl (by omega)
    exact readU64_eq_of_mem_eq_outside (by omega) hMem (by span_out)
  refine ⟨by simpa only [u64_add_0] using off_u8 0 (by decide), off_u8 1 (by decide),
    off_u64 16 (by decide), off_u64 32 (by decide), off_u64 40 (by decide),
    readU64_eq_of_mem_eq_outside (by omega) hMem (by span_out)⟩

private theorem quote_loop (d ix ixLen effLong effShort maxFill nAl k : UInt64) (s0 : SvmState)
    (hD : d.toNat + 272 ≤ 2 ^ 64) (hIxW : ix.toNat + ixLen.toNat ≤ 2 ^ 64)
    (hLen : 32 + k.toNat * 48 ≤ ixLen.toNat) (hDisj : spansDisjoint d PropOff.size ix ixLen)
    (hAcc : ACC_MEM_LO.toNat ≤ d.toNat) (hIxA : ACC_MEM_LO.toNat ≤ ix.toNat)
    (hk : k.toNat ≤ 8) (hMF : maxFill = s0.readU64 (d + PropOff.maxFillQty)) :
    ∀ (i : UInt64) (s sR : SvmState), i.toNat ≤ k.toNat →
      16 * (k.toNat - i.toNat) ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      memEqOutside s.mem s0.mem
        (fun x => inSpanNat (d + 16) (i.toNat * 16) x ∨ x.toNat < STACK_MEM_HI.toNat) →
      quoteBatchOffersLoop d ix effLong effShort maxFill nAl i k s = .ok () sR →
      memEqOutside sR.mem s.mem
        (fun x => inSpanNat (d + (16 + i * 16)) ((k.toNat - i.toNat) * 16) x ∨
          x.toNat < STACK_MEM_HI.toNat) ∧
      (∀ j : UInt64, i ≤ j → j < k → QuoteLeg s0 sR d ix j) := by
  intro i s sR hi hLo hHi hMem hok
  suffices ∀ n (i : UInt64) (s sR : SvmState), k.toNat - i.toNat = n → i.toNat ≤ k.toNat →
      16 * n ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      memEqOutside s.mem s0.mem
        (fun x => inSpanNat (d + 16) (i.toNat * 16) x ∨ x.toNat < STACK_MEM_HI.toNat) →
      quoteBatchOffersLoop d ix effLong effShort maxFill nAl i k s = .ok () sR →
      memEqOutside sR.mem s.mem
        (fun x => inSpanNat (d + (16 + i * 16)) (n * 16) x ∨ x.toNat < STACK_MEM_HI.toNat) ∧
      (∀ j : UInt64, i ≤ j → j < k → QuoteLeg s0 sR d ix j) from
    this (k.toNat - i.toNat) i s sR rfl hi hLo hHi hMem hok
  intro n; induction n with
  | zero =>
    intro i s sR hn hi _ _ _ hok
    have hge : ¬ i < k := fun hlt => absurd (lt_iff_toNat.mp hlt) (by omega)
    rw [quoteBatchOffersLoop.eq_def] at hok; simp only [hge, ↓reduceDIte, Pure.pure, SolanaM.pure] at hok
    cases ((pure_ok_iff ..).mp hok).2
    refine ⟨fun _ _ => rfl, fun j hle hlt => absurd (lt_iff_toNat.mp hlt) (by have := le_iff_toNat.mp hle; omega)⟩
  | succ n ih =>
    intro i s sR hn hi hLo hHi hMem hok
    have hltI : i < k := lt_iff_toNat.mpr (by omega)
    rw [quoteBatchOffersLoop.eq_def] at hok; simp only [hltI, ↓reduceDIte] at hok
    first | dsimp only at hok | skip
    pks hok; have hReq := hg; obtain ⟨_, _, hok⟩ := bind_pureM_ok hok; pks hok
    simp only [offerIsBuying_leg, cappedFill, u64_add_0] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨imp, s1, hmd1, hok⟩
    obtain ⟨_, hSp1, hHi1, hFr1⟩ := mulDiv_step _ _ _ _ _ _ (by omega) hHi hmd1
    obtain ⟨_, hok⟩ := bind_checkedAdd64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨delta, s2, hmd2, hok⟩
    obtain ⟨hDelta, hSp2, hHi2, hFr2⟩ := mulDiv_step _ _ _ _ _ _ (by omega) hHi1 hmd2
    have hFr := memEqOutside_trans hFr2 hFr1
    obtain ⟨hModeS, hSideS, hQtyS, hMarkS, hMoveS, _⟩ :=
      reads_at_iter s s0 d ix ixLen i hD hIxW (by omega) hDisj hAcc hIxA (by omega) hMem
    rcases hReq with ⟨⟨⟨hOr, hQtyP⟩, hMarkP⟩, _⟩
    have hModes : s0.readU8 ((ix + 32) + i * 48) = 0 ∨
        s0.readU8 ((ix + 32) + i * 48) = 1 ∨ s0.readU8 ((ix + 32) + i * 48) = 4 := by
      simpa [u64_add_0, hModeS, or_assoc] using hOr
    have hQty0 : 0 < (s0.readU64 (((ix + 32) + i * 48) + 16)).toNat := by rw [← hQtyS]; exact lt_iff_toNat.mp hQtyP
    have hMark0 : 0 < (s0.readU64 (((ix + 32) + i * 48) + 32)).toNat := by rw [← hMarkS]; exact lt_iff_toNat.mp hMarkP
    have qStep (exec : UInt64)
        (hSpread : let o := (ix + 32) + i * 48; let mode := s0.readU8 o; let side := s0.readU8 (o + 1)
          let mark := s0.readU64 (o + 32); let maxMove := s0.readU64 (o + 40)
          (legBuying mode side = true ∧ mark.toNat ≤ exec.toNat ∧
              exec.toNat - mark.toNat ≤ mark.toNat * maxMove.toNat / 10000) ∨
          (legBuying mode side = false ∧ exec.toNat ≤ mark.toNat ∧
              mark.toNat - exec.toNat ≤ mark.toNat * maxMove.toNat / 10000))
        (hRun : (storeU64 d (PropOff.quotesBase + i * 16) exec >>= fun _ =>
            storeU64 d ((PropOff.quotesBase + i * 16) + 8)
              (if s.readU64 (((ix + 32) + i * 48) + 16) < maxFill
                then s.readU64 (((ix + 32) + i * 48) + 16) else maxFill) >>= fun _ =>
              quoteBatchOffersLoop d ix effLong effShort maxFill nAl (i + 1) k) s2 = .ok () sR) :
        memEqOutside sR.mem s.mem
          (fun x => inSpanNat (d + (16 + i * 16)) ((n + 1) * 16) x ∨ x.toNat < STACK_MEM_HI.toNat) ∧
        ∀ j : UInt64, i ≤ j → j < k → QuoteLeg s0 sR d ix j := by
      pks hRun; have h16 : (16 : UInt64).toNat = 16 := rfl
      have hstep := addN i 1 1 rfl (by have := k.toNat_lt; omega)
      have addr (j : UInt64) (hj : j.toNat ≤ 8) : (d + (16 + j * 16)).toNat = d.toNat + 16 + j.toNat * 16 := by
        have hm := mulN j 16 rfl (by omega); have ho := addN 16 (j * 16) (j.toNat * 16) hm (by rw [h16]; omega)
        rw [addN d (16 + j * 16) (16 + j.toNat * 16) ho (by omega), Nat.add_assoc]
      have hBase := addr i (by omega)
      have hNext : (d + (16 + (i + 1) * 16)).toNat = d.toNat + 16 + (i.toNat + 1) * 16 := by
        simpa only [hstep] using addr (i + 1) (by rw [hstep]; omega)
      have hFillA : (d + ((PropOff.quotesBase + i * 16) + 8)).toNat = d.toNat + 16 + i.toNat * 16 + 8 := by
        rw [← u64_add_assoc]; change (d + (16 + i * 16) + 8).toNat = _
        rw [addN _ 8 8 rfl (by rw [hBase]; omega), hBase]
      have hD16 := addN d 16 16 rfl (by omega)
      let fill := if s.readU64 (((ix + 32) + i * 48) + 16) < maxFill
        then s.readU64 (((ix + 32) + i * 48) + 16) else maxFill
      let qE := d + (PropOff.quotesBase + i * 16); let qF := d + ((PropOff.quotesBase + i * 16) + 8)
      have hQE : qE.toNat = d.toNat + 16 + i.toNat * 16 := hBase
      have hQF : qF.toNat = d.toNat + 16 + i.toNat * 16 + 8 := hFillA
      let s3 := (s2.writeU64 qE exec).writeU64 qF fill
      have wrFr (base : Ptr) (len : Nat) (lo : base.toNat ≤ d.toNat + 16 + i.toNat * 16)
          (hi' : d.toNat + 16 + i.toNat * 16 + 16 ≤ base.toNat + len) :
          memEqOutside s3.mem s2.mem (inSpanNat base len) :=
        frU64 (by span_out) (by rw [hQF]; omega) <| frU64 (by span_out) (by rw [hQE]; omega) (fun _ _ => rfl)
      have hS3s : memEqOutside s3.mem s.mem
          (fun x => inSpanNat (d + (16 + i * 16)) ((n + 1) * 16) x ∨ x.toNat < STACK_MEM_HI.toNat) :=
        memEqOutside_trans
          (memEqOutside_weaken (wrFr (d + (16 + i * 16)) ((n + 1) * 16) (Nat.le_of_eq hBase) (by rw [hBase]; omega))
            (fun _ => Or.inl)) (memEqOutside_weaken hFr (fun _ => Or.inr))
      have hS30' : memEqOutside s3.mem s0.mem
          (fun x => inSpanNat (d + 16) ((i + 1).toNat * 16) x ∨ x.toNat < STACK_MEM_HI.toNat) := by
        rw [hstep]
        refine memEqOutside_trans
          (memEqOutside_weaken (wrFr (d + 16) ((i.toNat + 1) * 16) (by rw [hD16]; omega)
            (by rw [hD16]; omega)) (fun _ => Or.inl))
          (memEqOutside_trans (memEqOutside_weaken hFr (fun _ => Or.inr)) (memEqOutside_weaken hMem ?_))
        rintro x (h | h); · left; unfold inSpanNat at h ⊢; rw [hD16] at h ⊢; omega
        · exact Or.inr h
      have hRec := ih (i + 1) s3 sR (by rw [hstep]; omega) (by rw [hstep]; omega)
        (by simp only [s3, writeU64_stackSp]; omega) (by simp only [s3, writeU64_stackSp]; exact hHi2) hS30' hRun
      have hSub : ∀ x, (inSpanNat (d + (16 + (i + 1) * 16)) (n * 16) x ∨ x.toNat < STACK_MEM_HI.toNat) →
          (inSpanNat (d + (16 + i * 16)) ((n + 1) * 16) x ∨ x.toNat < STACK_MEM_HI.toNat) := by
        rintro x (h | h); · left; unfold inSpanNat at h ⊢; rw [hNext] at h; rw [hBase]; omega
        · exact Or.inr h
      refine ⟨memEqOutside_trans (memEqOutside_weaken hRec.1 hSub) hS3s, fun j hle hlt => ?_⟩
      by_cases hji : j = i
      · rw [hji]; have hStack := stack_lt_acc
        have hRE : sR.readU64 qE = exec := by
          rw [readU64_eq_of_mem_eq_outside (by rw [hQE]; omega) hRec.1 (by span_out),
            readU64_writeU64_disjoint_span _ qF qE fill (by rw [hQF]; omega) (by rw [hQE]; omega)
              (Or.inr (by change _ ≤ _; rw [hQE, hQF]; simp only [UInt64.reduceToNat]; omega)),
            readU64_writeU64_same']
        have hRF : sR.readU64 qF = fill := by
          rw [readU64_eq_of_mem_eq_outside (by rw [hQF]; omega) hRec.1 (by span_out), readU64_writeU64_same']
        unfold QuoteLeg; dsimp only
        refine ⟨hModes, hQty0, hMark0, ?_, (fillLe _ _).1, (fillLe _ _).2, hRE ▸ hSpread⟩
        rw [hRF]; simp [fill, hQtyS, hMF]
      · exact hRec.2 j (le_iff_toNat.mpr (by
          have := le_iff_toNat.mp hle; have hne : i.toNat ≠ j.toNat := fun h => hji (UInt64.toNat_inj.mp h).symm
          rw [hstep]; omega)) hlt
    let sideHalf := if legBuying (s.readU8 ((ix + 32) + i * 48))
        (s.readU8 (((ix + 32) + i * 48) + 1)) = true then effLong else effShort
    rcases (do_ite_ok_iff _ _ _ _ _ _).mp hok with ⟨hb, hRun⟩ | ⟨hb, hRun⟩
    · obtain ⟨hExLt, hRun⟩ := bind_checkedAdd64_ok hRun
      let exec := s.readU64 (((ix + 32) + i * 48) + 32) + delta
      have hBuy : legBuying (s0.readU8 ((ix + 32) + i * 48))
          (s0.readU8 (((ix + 32) + i * 48) + 1)) = true := by rw [hModeS, hSideS] at hb; exact hb
      have hSpB := spreadBuy _ _ _ delta.toNat exec.toNat
        (effLe (sideHalf + imp) _) (by rw [hDelta, natBps]) (toNat_add_eq hExLt)
      rw [hMarkS, hMoveS] at hSpB; exact qStep exec (Or.inl ⟨hBuy, hSpB⟩) hRun
    · replace hRun := bind_pure_ok hRun
      let mark := s.readU64 (((ix + 32) + i * 48) + 32); let maxMove := s.readU64 (((ix + 32) + i * 48) + 40)
      let exec := if mark > delta then mark - delta else 1
      have hSell : legBuying (s0.readU8 ((ix + 32) + i * 48))
          (s0.readU8 (((ix + 32) + i * 48) + 1)) = false := by
        rw [hModeS, hSideS] at hb; exact (Bool.not_eq_true _).mp hb
      have hCase : (delta.toNat < mark.toNat ∧ exec.toNat = mark.toNat - delta.toNat) ∨
          (mark.toNat ≤ delta.toNat ∧ exec.toNat = 1) := by
        by_cases hgt : delta < mark
        · left; exact ⟨lt_iff_toNat.mp hgt, by
            simp only [exec, hgt, ↓reduceIte]; exact toNat_sub_eq (Nat.le_of_lt (lt_iff_toNat.mp hgt))⟩
        · right; exact ⟨Nat.le_of_not_lt (fun h => hgt (lt_iff_toNat.mpr h)), by simp [exec, hgt]⟩
      have hSpS := spreadSell mark.toNat (if sideHalf + imp > maxMove then maxMove else sideHalf + imp).toNat
        maxMove.toNat delta.toNat exec.toNat (by dsimp [mark]; rw [hMarkS]; exact hMark0)
        (effLe _ maxMove) (by dsimp [mark]; rw [hDelta, natBps]) hCase
      dsimp only [mark, maxMove] at hSpS; rw [hMarkS, hMoveS] at hSpS; exact qStep exec (Or.inr ⟨hSell, hSpS⟩) hRun

/-! ### Public Handler Theorems -/

theorem matcher_config_requires_authority
    (input : Ptr) (s s' : SvmState) (ctx authority : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : Input.parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, authority, ix, progId) s)
    (hOk : handleUpdatePropAmm input s = .ok () s') (hCtx : ctx.toNat + 360 < 2 ^ 64) :
    s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧ s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (AccountView.keyPtr authority) = readPubkey s (AccountView.dataPtr ctx + PropOff.owner) ∧
    readPubkey s (AccountView.ownerPtr ctx) = readPubkey s progId ∧
    s.readU32 (AccountView.dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
    s.readU64 (ctx + ABI.accDataLenOffset) = PropOff.size ∧ 28 ≤ ix.len.toNat ∧
    (s.readU64 (ix.ptr + 4)).toNat ≤ 10000 ∧ 0 < (s.readU64 (ix.ptr + 20)).toNat ∧
    s'.readU32 (AccountView.dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
    readPubkey s' (AccountView.dataPtr ctx + PropOff.owner) = readPubkey s (AccountView.dataPtr ctx + PropOff.owner) ∧
    readPubkey s' (AccountView.ownerPtr ctx) = readPubkey s progId ∧
    s'.readU64 (AccountView.dataPtr ctx + PropOff.halfSpreadBps) = s.readU64 (ix.ptr + 4) ∧
    s'.readU64 (AccountView.dataPtr ctx + PropOff.impactBps) = s.readU64 (ix.ptr + 12) ∧
    s'.readU64 (AccountView.dataPtr ctx + PropOff.maxFillQty) = s.readU64 (ix.ptr + 20) ∧
    memEqOutside s'.mem s.mem (inSpanNat (AccountView.dataPtr ctx + 176) 25) := by
  unfold handleUpdatePropAmm at hOk; obtain ⟨_, hP, hOk⟩ := bind_pureM_ok hOk
  rw [hParse] at hP; rcases (SvmStep.ok.inj hP) with ⟨rfl, _⟩; dsimp only at hOk; pks hOk
  rename_i hLenB hSigner hWritable hProg hLenEq hMag hKey; have hParams := hg
  have hS' := (storeU64_ok_iff _ _ _ _ _ _).mp hOk
  let d := AccountView.dataPtr ctx
  have hd : d.toNat = ctx.toNat + 88 := addN ctx ABI.accDataOffset 88 rfl (by omega)
  have hD : d.toNat + 272 ≤ 2 ^ 64 := by rw [hd]; omega
  rw [show s' = reparam s d (s.readU8 (ix.ptr + 1)) (s.readU64 (ix.ptr + 4))
    (s.readU64 (ix.ptr + 12)) (s.readU64 (ix.ptr + 20)) from by rw [hS']; rfl]
  obtain ⟨hFr, hH, hI, hM⟩ := reparam_spec s d _ _ _ _ hD
  have a0 := dOff 0 (off := PropOff.magic) rfl hD (by decide)
  have a144 := dOff 144 (off := PropOff.owner) rfl hD (by decide)
  have a176 := dOff 176 (off := 176) rfl hD (by decide)
  have aOwn : (AccountView.ownerPtr ctx).toNat = ctx.toNat + 40 := addN ctx ABI.accOwnerOffset 40 rfl (by omega)
  refine ⟨hSigner, hWritable, hKey, hProg, hMag, hLenEq, le_iff_toNat.mp hLenB,
    by simpa [natBps] using le_iff_toNat.mp hParams.1, lt_iff_toNat.mp hParams.2,
    by rw [readU32_eq_of_mem_eq_outside (p := d + PropOff.magic) (by omega) hFr (by span_out), hMag],
    readPubkey_eq_of_mem_eq_outside (p := d + PropOff.owner) (by omega) hFr (by span_out),
    by rw [readPubkey_eq_of_mem_eq_outside (p := AccountView.ownerPtr ctx) (by omega) hFr (by span_out), hProg],
    hH, hI, hM, hFr⟩

theorem matcher_init_pins_authorities
    (input : Ptr) (s s' : SvmState) (ctx authority : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : Input.parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, authority, ix, progId) s)
    (hOk : handleInitPropAmm input s = .ok () s') (hCtx : ctx.toNat + 360 < 2 ^ 64)
    (hKeyDisj : spansDisjoint (AccountView.dataPtr ctx) PropOff.size (AccountView.keyPtr authority) 32)
    (hKeyFit : (AccountView.keyPtr authority).toNat + 32 ≤ 2 ^ 64) :
    s.readU8 (ctx + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧ s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (AccountView.ownerPtr ctx) = readPubkey s progId ∧
    s.readU64 (ctx + ABI.accDataLenOffset) = PropOff.size ∧
    s.readU32 (AccountView.dataPtr ctx + PropOff.magic) = 0 ∧ 36 ≤ ix.len.toNat ∧
    1 ≤ (s.readU8 (ix.ptr + 2)).toUInt64.toNat ∧ (s.readU8 (ix.ptr + 2)).toUInt64.toNat ≤ 8 ∧
    (s.readU64 (ix.ptr + 4)).toNat ≤ 10000 ∧ 0 < (s.readU64 (ix.ptr + 20)).toNat ∧
    s'.readU32 (AccountView.dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
    readPubkey s' (AccountView.dataPtr ctx + PropOff.owner) = readPubkey s (AccountView.keyPtr authority) ∧
    readPubkey s' (AccountView.keyPtr authority) = readPubkey s (AccountView.keyPtr authority) ∧
    s'.readU64 (AccountView.dataPtr ctx + PropOff.halfSpreadBps) = s.readU64 (ix.ptr + 4) ∧
    s'.readU64 (AccountView.dataPtr ctx + PropOff.impactBps) = s.readU64 (ix.ptr + 12) ∧
    s'.readU64 (AccountView.dataPtr ctx + PropOff.maxFillQty) = s.readU64 (ix.ptr + 20) ∧
    readPubkey s' (AccountView.ownerPtr ctx) = readPubkey s progId ∧
    memEqOutside s'.mem s.mem (inSpanNat (AccountView.dataPtr ctx) 272) := by
  unfold handleInitPropAmm at hOk; obtain ⟨_, hP, hOk⟩ := bind_pureM_ok hOk
  rw [hParse] at hP; rcases (SvmStep.ok.inj hP) with ⟨rfl, _⟩; dsimp only at hOk; pks hOk
  rename_i h36B hCtxSigner hSigner hWritable hProg hLenEq hM0B hAllow; have hParams := hg
  let paused := s.readU8 (ix.ptr + 1); let n8 := s.readU8 (ix.ptr + 2); let half := s.readU64 (ix.ptr + 4)
  let impact := s.readU64 (ix.ptr + 12); let maxF := s.readU64 (ix.ptr + 20); let nAl := n8.toUInt64
  rcases hAllow with ⟨⟨hGe, hLe⟩, _⟩; rcases hParams with ⟨hHalfLe, hMaxPos⟩
  let d := AccountView.dataPtr ctx; let key := AccountView.keyPtr authority
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, sZ, hZw, hOk⟩
  have hd : d.toNat = ctx.toNat + 88 := addN ctx ABI.accDataOffset 88 rfl (by omega)
  have hDlt : d.toNat + 272 < 2 ^ 64 := by rw [hd]; omega
  have hD : d.toNat + 272 ≤ 2 ^ 64 := Nat.le_of_lt hDlt
  have hFrZ : memEqOutside sZ.mem s.mem (inSpanNat d 272) := fun x hx =>
    zeroWords_preserves_outside (by simp only [u64_add_0, nat34]; exact hD)
      (by simp only [UInt64.reduceToNat, nat34]; omega) hZw (by simpa only [u64_add_0, nat34] using hx)
  pks hOk; let s2 := (sZ.writeU32 (d + PropOff.magic) MAGIC_MRET).writeU32 (d + PropOff.status) 0
  have a0 := dOff 0 (off := PropOff.magic) rfl hD (by decide)
  have a4 := dOff 4 (off := PropOff.status) rfl hD (by decide)
  have a144 := dOff 144 (off := PropOff.owner) rfl hD (by decide)
  have a176 := dOff 176 (off := PropOff.halfSpreadBps) rfl hD (by decide)
  have a184 := dOff 184 (off := PropOff.impactBps) rfl hD (by decide)
  have a192 := dOff 192 (off := PropOff.maxFillQty) rfl hD (by decide)
  have a208 := dOff 208 (off := PropOff.allowedMarkets) rfl hD (by decide)
  have hOwnA : (AccountView.ownerPtr ctx).toNat = ctx.toNat + 40 := addN ctx ABI.accOwnerOffset 40 rfl (by omega)
  have hS2s : memEqOutside s2.mem s.mem (inSpanNat d 272) :=
    memEqOutside_trans (frU32 (by span_out) (by omega) <| frU32 (by span_out) (by omega) (fun _ _ => rfl)) hFrZ
  have hDisj' : d.toNat + 272 ≤ key.toNat ∨ key.toNat + 32 ≤ d.toNat := by
    simpa [spansDisjoint, nat272, show (32 : UInt64).toNat = 32 from rfl] using hKeyDisj
  have hPk0 : readPubkey s2 key = readPubkey s key := readPubkey_eq_of_mem_eq_outside hKeyFit hS2s (by span_out)
  have hSub : spansDisjoint (d + PropOff.owner) 32 key 32 := by
    have hlo : (d + PropOff.owner).toNat = d.toNat + 144 := a144; have h32 : (32 : UInt64).toNat = 32 := rfl
    rcases hDisj' with h | h
    · left; change _ ≤ _; rw [hlo, h32]; omega
    · right; change _ ≤ _; rw [hlo, h32]; omega
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, s3, hCp, hOk⟩
  rw [(pubkeyCopy_ok_iff (d + PropOff.owner) key s2 s3 hSub (by rw [a144]; omega) hKeyFit).mp hCp, hPk0] at hOk
  pks hOk; let k := readPubkey s key
  have hcnt : nAl.toNat ≤ 8 := by simpa [nAl, show MAX_LEGS.toNat = 8 from rfl] using le_iff_toNat.mp hLe
  have hgeN : 1 ≤ nAl.toNat := by simpa [nAl, show (1 : UInt64).toNat = 1 from rfl] using le_iff_toNat.mp hGe
  have hFrC := copyAllowed_ww (d + PropOff.allowedMarkets) (ix.ptr + 28) nAl hcnt (by rw [a208]; omega)
    (painted sZ d k half impact maxF paused n8) () s' hOk
  obtain ⟨hPaint, hMagP, hOwnP, hHP, hIP, hMP⟩ := painted_spec sZ d k half impact maxF paused n8 hD
  have hFinal : memEqOutside s'.mem s.mem (inSpanNat d 272) :=
    memEqOutside_trans (memEqOutside_trans (memEqOutside_weaken hFrC (by span_out)) hPaint) hFrZ
  refine ⟨hCtxSigner, hSigner, hWritable, hProg, hLenEq, by simpa [PropOff.magic] using hM0B,
    le_iff_toNat.mp h36B, hgeN, hcnt, by simpa [natBps] using le_iff_toNat.mp hHalfLe, lt_iff_toNat.mp hMaxPos,
    by rw [readU32_eq_of_mem_eq_outside (p := d + PropOff.magic) (by omega) hFrC (by span_out), hMagP],
    by rw [readPubkey_eq_of_mem_eq_outside (p := d + PropOff.owner) (by omega) hFrC (by span_out), hOwnP],
    readPubkey_eq_of_mem_eq_outside (p := key) hKeyFit hFinal (by span_out),
    by rw [readU64_eq_of_mem_eq_outside (p := d + PropOff.halfSpreadBps) (by omega) hFrC (by span_out), hHP],
    by rw [readU64_eq_of_mem_eq_outside (p := d + PropOff.impactBps) (by omega) hFrC (by span_out), hIP],
    by rw [readU64_eq_of_mem_eq_outside (p := d + PropOff.maxFillQty) (by omega) hFrC (by span_out), hMP],
    by rw [readPubkey_eq_of_mem_eq_outside (p := AccountView.ownerPtr ctx) (by omega) hFinal (by span_out), hProg],
    hFinal⟩

private def retHead (s : SvmState) (d seqv : UInt64) : SvmState :=
  ((s.writeU32 (d + PropOff.magic) MAGIC_MRET).writeU32 (d + PropOff.status) 0).writeU64 (d + PropOff.seq) seqv

private theorem retHead_spec (s : SvmState) (d seqv : UInt64) (hD : d.toNat + 16 ≤ 2 ^ 64) :
    memEqOutside (retHead s d seqv).mem s.mem (inSpanNat d 16) ∧
    (retHead s d seqv).readU32 (d + PropOff.magic) = MAGIC_MRET ∧
    (retHead s d seqv).readU32 (d + PropOff.status) = 0 ∧
    (retHead s d seqv).readU64 (d + PropOff.seq) = seqv := by
  have a0 : (d + PropOff.magic).toNat = d.toNat + 0 := addN d PropOff.magic 0 rfl (by omega)
  have a4 : (d + PropOff.status).toNat = d.toNat + 4 := addN d PropOff.status 4 rfl (by omega)
  have a8 : (d + PropOff.seq).toNat = d.toNat + 8 := addN d PropOff.seq 8 rfl (by omega)
  have f8 : memEqOutside (retHead s d seqv).mem
      ((s.writeU32 (d + PropOff.magic) MAGIC_MRET).writeU32 (d + PropOff.status) 0).mem
      (inSpanNat (d + PropOff.seq) 8) := frU64 (by span_out) (by omega) (fun _ _ => rfl)
  have f4 : memEqOutside (retHead s d seqv).mem (s.writeU32 (d + PropOff.magic) MAGIC_MRET).mem
      (inSpanNat (d + PropOff.status) 12) :=
    memEqOutside_trans (memEqOutside_weaken f8 (by span_out)) (frU32 (by span_out) (by omega) (fun _ _ => rfl))
  refine ⟨memEqOutside_trans (memEqOutside_weaken f4 (by span_out)) (frU32 (by span_out) (by omega) (fun _ _ => rfl)),
    by rw [readU32_eq_of_mem_eq_outside (by omega) f4 (by span_out), readU32_writeU32_same],
    by rw [readU32_eq_of_mem_eq_outside (by omega) f8 (by span_out), readU32_writeU32_same],
    readU64_writeU64_same' _ _ _⟩

theorem matcher_match_return_header_and_bounds
    (input : Ptr) (s s' : SvmState) (n : UInt64) (ctx : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : Input.parseIxOnly input s = .ok (n, ctx, ix, progId) s)
    (hOk : handlePropAmmQuote input s = .ok () s') (hCtx : ctx.toNat + 360 < 2 ^ 64)
    (hAcc : ACC_MEM_LO.toNat ≤ ctx.toNat) (hIxA : ACC_MEM_LO.toNat ≤ ix.ptr.toNat)
    (hIxW : ix.ptr.toNat + ix.len.toNat ≤ 2 ^ 64)
    (hDisj : spansDisjoint (AccountView.dataPtr ctx) PropOff.size ix.ptr ix.len)
    (hLo : 128 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    s.mem ctx = ABI.nonDupMarker ∧ s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (AccountView.ownerPtr ctx) = readPubkey s progId ∧
    s.readU64 (ctx + ABI.accDataLenOffset) = PropOff.size ∧
    s.readU32 (AccountView.dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
    s.readU8 (AccountView.dataPtr ctx + PropOff.paused) = 0 ∧ 1 ≤ n.toNat ∧ 80 ≤ ix.len.toNat ∧
    1 ≤ (s.readU8 (ix.ptr + 1)).toUInt64.toNat ∧ (s.readU8 (ix.ptr + 1)).toUInt64.toNat ≤ 8 ∧
    1 ≤ (s.readU8 (AccountView.dataPtr ctx + PropOff.allowedCount)).toUInt64.toNat ∧
    (s.readU8 (AccountView.dataPtr ctx + PropOff.allowedCount)).toUInt64.toNat ≤ 8 ∧
    s'.readU32 (AccountView.dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
    s'.readU32 (AccountView.dataPtr ctx + PropOff.status) = 0 ∧
    s'.readU64 (AccountView.dataPtr ctx + PropOff.seq) = s.readU64 (ix.ptr + 24) ∧
    (∀ j : UInt64, j < (s.readU8 (ix.ptr + 1)).toUInt64 → QuoteLeg s s' (AccountView.dataPtr ctx) ix.ptr j) ∧
    readPubkey s' (AccountView.dataPtr ctx + PropOff.owner) =
      readPubkey s (AccountView.dataPtr ctx + PropOff.owner) ∧
    s'.readU64 (AccountView.dataPtr ctx + PropOff.halfSpreadBps) =
      s.readU64 (AccountView.dataPtr ctx + PropOff.halfSpreadBps) ∧
    s'.readU64 (AccountView.dataPtr ctx + PropOff.impactBps) = s.readU64 (AccountView.dataPtr ctx + PropOff.impactBps) ∧
    s'.readU64 (AccountView.dataPtr ctx + PropOff.maxFillQty) =
      s.readU64 (AccountView.dataPtr ctx + PropOff.maxFillQty) ∧
    s'.readU8 (AccountView.dataPtr ctx + PropOff.paused) = s.readU8 (AccountView.dataPtr ctx + PropOff.paused) ∧
    s'.readU8 (AccountView.dataPtr ctx + PropOff.allowedCount) =
      s.readU8 (AccountView.dataPtr ctx + PropOff.allowedCount) ∧
    (∀ i : UInt64, i.toNat < 8 →
      s'.readU64 (AccountView.dataPtr ctx + (PropOff.allowedMarkets + i * 8)) =
        s.readU64 (AccountView.dataPtr ctx + (PropOff.allowedMarkets + i * 8))) ∧
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr ctx) 144 x → s'.mem x = s.mem x) := by
  unfold handlePropAmmQuote at hOk; obtain ⟨_, hP, hOk⟩ := bind_pureM_ok hOk
  rw [hParse] at hP; rcases (SvmStep.ok.inj hP) with ⟨rfl, _⟩; dsimp only at hOk
  obtain ⟨hNIx, hOk⟩ := bind_require_ok hOk; svm_norm_guard hNIx; obtain ⟨_, hND, hOk⟩ := bind_pureM_ok hOk
  have hMark : s.mem ctx = ABI.nonDupMarker :=
    ((AccountView.requireNonDup_ok_iff ctx PErr.aliasedAccounts s s).mp hND).1
  pks hOk; rename_i hWritable hProg hLenEq hMagB hPauB hKB2 hAlB
  let d := AccountView.dataPtr ctx; let k := (s.readU8 (ix.ptr + 1)).toUInt64
  let nAl := (s.readU8 (d + PropOff.allowedCount)).toUInt64; let seqv := s.readU64 (ix.ptr + 24)
  let half := s.readU64 (d + PropOff.halfSpreadBps); let maxFill := s.readU64 (d + PropOff.maxFillQty)
  rcases hNIx with ⟨hNGe, h80⟩; rcases hKB2 with ⟨⟨hKGe, hKLe⟩, hFit⟩; rcases hAlB with ⟨hAlGe, hAlLe⟩
  have hGo : ∃ effLong effShort,
      (quoteBatchOffersLoop d ix.ptr effLong effShort maxFill nAl 0 k >>= fun _ =>
        storeU32 d PropOff.magic MAGIC_MRET >>= fun _ =>
          storeU32 d PropOff.status 0 >>= fun _ => storeU64 d PropOff.seq seqv) s = .ok () s' := by
    rcases (do_ite_ok_iff ((k == 1) = true) _ _ () s s').mp hOk with ⟨_, hOk⟩ | ⟨_, hOk⟩
    · exact ⟨half, half, bind_pure_ok hOk⟩
    · obtain ⟨⟨buyN, sellN⟩, _, hOk⟩ := bind_pureM_ok hOk; replace hOk := bind_pure_ok hOk
      rcases hSp : batchHalfSpreads half buyN sellN with ⟨effLong, effShort⟩; rw [hSp] at hOk
      exact ⟨effLong, effShort, hOk⟩
  rcases hGo with ⟨effLong, effShort, hOk⟩; rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, sR, hLoop, hOk⟩
  have hd : d.toNat = ctx.toNat + 88 := addN ctx ABI.accDataOffset 88 rfl (by omega)
  have hD : d.toNat + 272 ≤ 2 ^ 64 := by rw [hd]; omega
  have hAccD : ACC_MEM_LO.toNat ≤ d.toNat := by rw [hd]; omega
  have hk8 : k.toNat ≤ 8 := by simpa [k, show MAX_LEGS.toNat = 8 from rfl] using le_iff_toNat.mp hKLe
  have hk1 : 1 ≤ k.toNat := by simpa [k, show (1 : UInt64).toNat = 1 from rfl] using le_iff_toNat.mp hKGe
  have hLen : 32 + k.toNat * 48 ≤ ix.len.toNat := by
    have hmul := mulN k 48 rfl (by omega)
    have hadd := addN 32 (k * 48) (k.toNat * 48) hmul (by simp only [UInt64.reduceToNat]; omega)
    have h := le_iff_toNat.mp hFit; rw [hadd] at h; exact h
  obtain ⟨hFrQ, hLegs⟩ := quote_loop d ix.ptr ix.len effLong effShort maxFill nAl k s
    hD hIxW hLen hDisj hAccD hIxA hk8 rfl 0 s sR (Nat.zero_le _) (by omega) hHi (fun _ _ => rfl) hLoop
  pks hOk; have hEq : s' = retHead sR d seqv := by rw [(storeU64_ok_iff _ _ _ _ _ _).mp hOk]; rfl
  have hHead := retHead_spec sR d seqv (by omega); rw [hEq]
  have hAll : memEqOutside (retHead sR d seqv).mem s.mem
      (fun x => inSpanNat d 144 x ∨ x.toNat < STACK_MEM_HI.toNat) := by
    refine memEqOutside_weaken (memEqOutside_trans_union hFrQ hHead.1) ?_
    have hBase : (d + (16 + (0 : UInt64) * 16)).toNat = d.toNat + 16 := by
      simpa [show ((0 : UInt64) * 16) = 0 from rfl] using addN d 16 16 rfl (by omega)
    rintro x ((hq | hs) | hh)
    · left; unfold inSpanNat at hq ⊢; rw [hBase] at hq; simp only [UInt64.reduceToNat] at hq; omega
    · exact Or.inr hs
    · left; unfold inSpanNat at hh ⊢; omega
  have hStack := stack_lt_acc
  have stU64 (a : Ptr) (ha : d.toNat + 144 ≤ a.toNat) (hn : a.toNat + 8 ≤ 2 ^ 64) :
      (retHead sR d seqv).readU64 a = s.readU64 a := readU64_eq_of_mem_eq_outside hn hAll (by span_out)
  have stU8 (a : Ptr) (ha : d.toNat + 144 ≤ a.toNat) :
      (retHead sR d seqv).readU8 a = s.readU8 a := readU8_eq_of_mem_eq_outside hAll (by unfold inSpanNat; omega)
  have stPk (a : Ptr) (ha : d.toNat + 144 ≤ a.toNat) (hn : a.toNat + 32 ≤ 2 ^ 64) :
      readPubkey (retHead sR d seqv) a = readPubkey s a := readPubkey_eq_of_mem_eq_outside hn hAll (by span_out)
  have a144 := dOff 144 (off := PropOff.owner) rfl hD (by decide)
  have a176 := dOff 176 (off := PropOff.halfSpreadBps) rfl hD (by decide)
  have a184 := dOff 184 (off := PropOff.impactBps) rfl hD (by decide)
  have a192 := dOff 192 (off := PropOff.maxFillQty) rfl hD (by decide)
  have a200 := dOff 200 (off := PropOff.paused) rfl hD (by decide)
  have a201 := dOff 201 (off := PropOff.allowedCount) rfl hD (by decide)
  refine ⟨hMark, hWritable, hProg, hLenEq, hMagB, hPauB,
    by simpa [show (1 : UInt64).toNat = 1 from rfl] using le_iff_toNat.mp hNGe, le_iff_toNat.mp h80, hk1, hk8,
    by simpa [nAl, show (1 : UInt64).toNat = 1 from rfl] using le_iff_toNat.mp hAlGe,
    by simpa [nAl, show MAX_LEGS.toNat = 8 from rfl] using le_iff_toNat.mp hAlLe,
    hHead.2.1, hHead.2.2.1, hHead.2.2.2, ?_,
    stPk (d + PropOff.owner) (by rw [a144]; omega) (by rw [a144]; omega),
    stU64 (d + PropOff.halfSpreadBps) (by rw [a176]; omega) (by rw [a176]; omega),
    stU64 (d + PropOff.impactBps) (by rw [a184]; omega) (by rw [a184]; omega),
    stU64 (d + PropOff.maxFillQty) (by rw [a192]; omega) (by rw [a192]; omega),
    stU8 (d + PropOff.paused) (by rw [a200]; omega),
    stU8 (d + PropOff.allowedCount) (by rw [a201]; omega),
    ?_, fun x hxAcc hxOut => hAll x (fun hor => hor.elim hxOut (fun hs => by omega))⟩
  · intro j hj; have hjN := lt_iff_toNat.mp hj; have hj8 : j.toNat < 8 := by dsimp only [k] at hk8; omega
    have hqb16 : PropOff.quotesBase.toNat = 16 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl
    have hQB : (PropOff.quotesBase + j * 16).toNat = 16 + j.toNat * 16 := by
      have hm : (j * 16).toNat = j.toNat * 16 := by rw [toNat_mul_eq (by rw [h16]; omega), h16]
      rw [toNat_add_eq (by rw [hqb16, hm]; omega), hqb16, hm]
    have hE := addN d (PropOff.quotesBase + j * 16) (16 + j.toNat * 16) hQB (by omega)
    have h8a := addN (PropOff.quotesBase + j * 16) 8 8 rfl
      (by rw [hQB]; exact Nat.lt_trans (by omega) (by decide : 200 < 2 ^ 64))
    have hF := addN d ((PropOff.quotesBase + j * 16) + 8) (16 + j.toNat * 16 + 8)
      (h8a.trans (congrArg (· + 8) hQB)) (by omega)
    have hLeg := hLegs j (le_iff_toNat.mpr (Nat.zero_le _)) hj; unfold QuoteLeg at hLeg ⊢
    rw [readU64_eq_of_mem_eq_outside (p := d + (PropOff.quotesBase + j * 16)) (by omega) hHead.1 (by span_out),
      readU64_eq_of_mem_eq_outside (p := d + ((PropOff.quotesBase + j * 16) + 8)) (by omega) hHead.1 (by span_out)]
    exact hLeg
  · intro i hi; have ham : PropOff.allowedMarkets.toNat = 208 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
    have hSum : (PropOff.allowedMarkets + i * 8).toNat = 208 + i.toNat * 8 := by
      have hm : (i * 8).toNat = i.toNat * 8 := by rw [toNat_mul_eq (by rw [h8]; omega), h8]
      rw [toNat_add_eq (by rw [ham, hm]; omega), ham, hm]
    have ha := addN d (PropOff.allowedMarkets + i * 8) (208 + i.toNat * 8) hSum (by omega)
    exact stU64 (d + (PropOff.allowedMarkets + i * 8)) (by rw [ha]; omega) (by rw [ha]; omega)

end Percolator.Verify.TypedMatcherSpecs
