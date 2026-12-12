import Percolator.Verify.TypedVaultAuditSpecs
import Percolator.Verify.TypedVaultExitLiveness
import Percolator.Verify.TypedOracleAmmSpecs
import LeanSVM.Verify.Hygiene

/-! Vault AMM exit (issue 91). The matcher has no `exitMode` (state is `exitRequestSlot`/`exitUnlockSlot`),
the IM leg is `remEq < 5 * totalIm` after the pending value leaves, and handler success needs the CPI,
so the `iff` is stated on the guards. -/
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep
open Percolator Percolator.OracleAdapter Percolator.OracleAmmMatcher Percolator.PercolatorVault LeanSVM.Math

namespace Percolator.Verify.TypedVaultAmmExit
open Percolator.Verify.TypedVaultAuditSpecs Percolator.Verify.TypedVaultExitLiveness

/-- Exact Nat trigger: pending value exceeds free cash, or post-exit equity is below `5 * totalIm`. -/
def Trigger (pend tot free locked im : Nat) : Prop :=
  free < pend * (free + locked) / tot ∨ free + locked - pend * (free + locked) / tot < 5 * im

/-- Parse and cursor facts shared by the Op 7 / Op 8 specs. -/
def ParseOk (input : Ptr) (s : SvmState) (n : UInt64) (vault vaultPfl : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) : Prop :=
  Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧ AccountView.nextCursor vault s = .ok vaultPfl s

/-- `Trigger` read off the vault and vault-portfolio fields of a state. -/
def TriggerAt (s : SvmState) (vault vaultPfl : AccountView) : Prop :=
  Trigger (s.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat
    (s.readU64 (dataPtr vault + PvOff.totalShares)).toNat (s.readU64 (dataPtr vaultPfl + PflOff.capital)).toNat
    (s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm)).toNat (s.readU64 (dataPtr vaultPfl + PflOff.totalIm)).toNat

theorem vault_amm_exit_trigger_iff (pendVal freeCap totIm remEq : UInt64) :
    (pendVal > freeCap ∨ (totIm > 0 ∧ totIm > remEq / 5)) ↔
      (freeCap.toNat < pendVal.toNat ∨ remEq.toNat < 5 * totIm.toNat) := by
  simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_div, show (5 : UInt64).toNat = 5 from rfl,
    show (0 : UInt64).toNat = 0 from rfl]
  omega

theorem vault_amm_exit_cancel_guard_iff (pendVal freeCap totIm remEq : UInt64) :
    (pendVal ≤ freeCap ∧ (totIm = 0 ∨ totIm ≤ remEq / 5)) ↔
      ¬ (pendVal > freeCap ∨ (totIm > 0 ∧ totIm > remEq / 5)) := by
  have hz : totIm = 0 ↔ totIm.toNat = 0 := ⟨fun h => by simp [h], fun h => UInt64.toNat_inj.mp h⟩
  simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_div, hz,
    show (5 : UInt64).toNat = 5 from rfl, show (0 : UInt64).toNat = 0 from rfl]
  omega

theorem remEq_toNat {a b pv : UInt64} (hadd : a.toNat + b.toNat < 2 ^ 64) :
    (if a + b ≥ pv then a + b - pv else 0).toNat = a.toNat + b.toNat - pv.toNat := by
  have hab : (a + b).toNat = a.toNat + b.toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt hadd
  split
  · rename_i hge
    rw [UInt64.toNat_sub_of_le _ _ hge, hab]
  · rename_i hlt
    have := UInt64.lt_iff_toNat_lt.mp (Nat.lt_of_not_ge hlt)
    simp only [UInt64.toNat_zero]
    omega

theorem trigger_iff_guard {a b pv : UInt64} {pend tot im : Nat} (hadd : a.toNat + b.toNat < 2 ^ 64)
    (hval : pv.toNat = pend * (a.toNat + b.toNat) / tot) :
    Trigger pend tot a.toNat b.toNat im ↔
      (a.toNat < pv.toNat ∨ (if a + b ≥ pv then a + b - pv else 0).toNat < 5 * im) := by
  rw [remEq_toNat hadd, hval]
  rfl

/-- Compiled spec of Op 7: success exposes the exact Nat trigger over the pre-state fields. -/
theorem vault_amm_exit_request_spec {input : Ptr} {s t : SvmState} (hSp : 8 ≤ s.stackSp.toNat)
    (h : handleRequestVaultAmmExit input s = .ok () t) :
    ∃ (n : UInt64) (vault vaultPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      ParseOk input s n vault vaultPfl ix progId ∧
      0 < (s.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat ∧
      s.readU64 (dataPtr vault + PvOff.totalPendingShares) ≤ s.readU64 (dataPtr vault + PvOff.totalShares) ∧
      (s.readU64 (dataPtr vaultPfl + PflOff.capital)).toNat +
        (s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm)).toNat < 2 ^ 64 ∧
      TriggerAt s vault vaultPfl := by
  obtain ⟨vault, vaultPfl, _, _, _, n, ix, progId, hparse, hcur, _, hpend, hle, ⟨pv, _, _, hval, hadd, hg⟩, -⟩ :=
    op7_full_preconditions_and_ungriefability hSp h
  refine ⟨n, vault, vaultPfl, ix, progId, ⟨hparse, hcur⟩, UInt64.lt_iff_toNat_lt.mp hpend, hle, hadd, ?_⟩
  exact (trigger_iff_guard hadd hval).mpr ((vault_amm_exit_trigger_iff _ _ _ _).mp hg)

/-- Explicit headroom: the pending value fits in free cash, and `5 * totalIm` still fits in the equity that
    remains after the pending value leaves. -/
def HeadroomAt (s : SvmState) (vault vaultPfl : AccountView) : Prop :=
  let pend := (s.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat
  let tot := (s.readU64 (dataPtr vault + PvOff.totalShares)).toNat
  let free := (s.readU64 (dataPtr vaultPfl + PflOff.capital)).toNat
  let locked := (s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm)).toNat
  let im := (s.readU64 (dataPtr vaultPfl + PflOff.totalIm)).toNat
  0 < tot ∧ pend * (free + locked) / tot ≤ free ∧ 5 * im + pend * (free + locked) / tot ≤ free + locked

/-- Dust resistance from cash plus explicit IM headroom: no trigger. -/
theorem dust_no_trigger_of_headroom {pend tot free locked im : Nat} (_htot : 0 < tot)
    (cash : pend * (free + locked) / tot ≤ free)
    (imRoom : 5 * im + pend * (free + locked) / tot ≤ free + locked) : ¬ Trigger pend tot free locked im := by
  unfold Trigger
  omega

/-- Anti-dust: a state with cash and IM headroom is rejected by Op 7 (no trigger). -/
theorem dust_request_cannot_trigger_amm_exit {input : Ptr} {s t : SvmState} (hSp : 8 ≤ s.stackSp.toNat)
    (calm : ∀ (n : UInt64) (vault vaultPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      ParseOk input s n vault vaultPfl ix progId → HeadroomAt s vault vaultPfl) :
    handleRequestVaultAmmExit input s ≠ .ok () t := by
  intro h
  obtain ⟨n, vault, vaultPfl, ix, progId, hparse, -, -, -, trig⟩ := vault_amm_exit_request_spec hSp h
  obtain ⟨htot, cash, imRoom⟩ := calm n vault vaultPfl ix progId hparse
  exact dust_no_trigger_of_headroom htot cash imRoom trig

/-- Small enough pending shares (`pend * equity < (free + 1) * totalShares`) keep the value within free cash. -/
theorem dust_value_le_free {pend tot free locked : Nat} (htot : 0 < tot)
    (small : pend * (free + locked) < (free + 1) * tot) : pend * (free + locked) / tot ≤ free := by
  have := (Nat.div_lt_iff_lt_mul htot).mpr small
  omega

/-- Op 8 compiled spec: success implies `pending = 0` or no trigger over the pre-state fields. The exact guard
    `iff` (the complement of Op 7's guard) is `vault_amm_exit_cancel_guard_iff`. This is only the one-directional
    spec of the compiled handler, and the CPI callee link is separate (`amm_cancel_clears_exit`). -/
theorem vault_amm_exit_cancel_spec {input : Ptr} {s t : SvmState} (hSp : 8 ≤ s.stackSp.toNat)
    (h : handleCancelVaultAmmExit input s = .ok () t) :
    ∃ (n : UInt64) (vault vaultPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      ParseOk input s n vault vaultPfl ix progId ∧
      (s.readU64 (dataPtr vault + PvOff.totalPendingShares) = 0 ∨
        (s.readU64 (dataPtr vault + PvOff.totalPendingShares) ≤ s.readU64 (dataPtr vault + PvOff.totalShares) ∧
        ¬ TriggerAt s vault vaultPfl)) := by
  obtain ⟨vault, vaultPfl, _, _, _, n, ix, progId, hparse, hcur, hc, -⟩ :=
    op8_full_preconditions_and_symmetric_ungriefability hSp h
  refine ⟨n, vault, vaultPfl, ix, progId, ⟨hparse, hcur⟩, hc.imp id fun ⟨_, hle, pv, _, _, hval, hadd, hcap, him⟩ =>
    ⟨hle, ?_⟩⟩
  exact fun hT => (vault_amm_exit_cancel_guard_iff pv _ _ _).mp ⟨hcap, him⟩
    ((vault_amm_exit_trigger_iff _ _ _ _).mpr ((trigger_iff_guard hadd hval).mp hT))

/-- Standalone matcher-side spec of Op 8's CPI target (`CancelAmmExit`): it clears `exitRequestSlot` /
    `exitUnlockSlot`, reopening normal quoting. It is not linked to the vault's CPI call site: the cross-program
    callee link (the vault's CPI reaching this matcher entry point) is separate work. -/
theorem amm_cancel_clears_exit :
    type_of% @Percolator.Verify.TypedVaultAmmRewards.compiled_amm_cancelExit_resets_start_slot :=
  @Percolator.Verify.TypedVaultAmmRewards.compiled_amm_cancelExit_resets_start_slot

private theorem readIf {α β : Type} {c : Prop} [Decidable c] {a : SolanaM α} {x y : α} {f : α → SolanaM β}
    {s t : SvmState} {v : β} (read : a s = .ok x s) (h : (if c then a >>= f else pure y >>= f) s = .ok v t) :
    f (if c then x else y) s = .ok v t := by
  split at h
  all_goals
    rename_i hc
    simpa [hc, Bind.bind, SolanaM.bind, read, pure, SolanaM.pure] using h

private theorem joinUnit {α β : Type} (c : Prop) [Decidable c] (m : SolanaM α) (k : α → SolanaM β) (a : α) :
    (if c then m >>= k else k a) = (if c then m else pure a) >>= k := by
  split
  all_goals rfl

/-- The matcher's `isReducing` test on the entry-state leg, as in `AmmRiskCaps`. -/
def AmmReducing (fData : Ptr) (invSlot : UInt64) (mode takerIsLong : UInt8) (s : SvmState) : Prop :=
  let leg := fData + PflOff.headerSize + invSlot * PflOff.legStride
  let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
  let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
  let buying := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
  ((buying && side == SIDE_LONG && inv > 0) || (!buying && side == SIDE_SHORT && inv > 0)) = true

/-- `requireAmmExitOpen` rejects once a requested exit has unlocked (`exitUnlockSlot ≤ now`). -/
theorem exit_gate_blocks {d : Ptr} {now : UInt64} {sY sX : SvmState} {u : Unit}
    (h : requireAmmExitOpen d now sY = .ok u sX) (hx : sY.readU64 (d + AmmOff.exitRequestSlot) ≠ 0)
    (hu : sY.readU64 (d + AmmOff.exitUnlockSlot) ≤ now) : False := by
  have key := Percolator.Verify.TypedVaultAmmRewards.compiled_amm_exitGate_fails_closed_after_unlock h
  have := UInt64.lt_iff_toNat_lt.mp (key hx)
  have := UInt64.le_iff_toNat_le.mp hu
  omega

private theorem pure_scale64 (a b : UInt64) : PureM (scaleU64ToE6 a b) := by
  unfold scaleU64ToE6
  exact SvmPeel.PureOp.pureM
private theorem pure_scale64c (a b : UInt64) : PureM (scaleU64ToE6Ceil a b) := by
  haveI : ∀ a b, SvmPeel.PureOp (scaleU64ToE6 a b) := fun a b => ⟨pure_scale64 a b⟩
  unfold scaleU64ToE6Ceil
  exact SvmPeel.PureOp.pureM
private theorem pure_div128 (a b c : UInt64) : PureM (divU128By64 a b c) := by
  unfold divU128By64
  exact SvmPeel.PureOp.pureM
private theorem pure_div128c (a b c : UInt64) : PureM (divU128By64Ceil a b c) := by
  haveI : ∀ a b c, SvmPeel.PureOp (divU128By64 a b c) := fun a b c => ⟨pure_div128 a b c⟩
  unfold divU128By64Ceil
  exact SvmPeel.PureOp.pureM
private theorem pure_scale128 (a b c : UInt64) : PureM (scaleU128ToE6 a b c) := by
  haveI : ∀ a b, SvmPeel.PureOp (scaleU64ToE6 a b) := fun a b => ⟨pure_scale64 a b⟩
  haveI : ∀ a b c, SvmPeel.PureOp (divU128By64 a b c) := fun a b c => ⟨pure_div128 a b c⟩
  unfold scaleU128ToE6
  exact SvmPeel.PureOp.pureM
private theorem pure_parse (feed : AccountView) (a b c : Ptr) (ft : UInt8) (p q : Bool) (m cs ct : UInt64) :
  PureM (parseOracleFeed feed a b c ft p q m cs ct) := by
  haveI : ∀ a b, SvmPeel.PureOp (scaleU64ToE6 a b) := fun a b => ⟨pure_scale64 a b⟩
  haveI : ∀ a b, SvmPeel.PureOp (scaleU64ToE6Ceil a b) := fun a b => ⟨pure_scale64c a b⟩
  haveI : ∀ a b c, SvmPeel.PureOp (divU128By64 a b c) := fun a b c => ⟨pure_div128 a b c⟩
  haveI : ∀ a b c, SvmPeel.PureOp (divU128By64Ceil a b c) := fun a b c => ⟨pure_div128c a b c⟩
  haveI : ∀ a b c, SvmPeel.PureOp (scaleU128ToE6 a b c) := fun a b c => ⟨pure_scale128 a b c⟩
  unfold parseOracleFeed
  dsimp only
  repeat'
    first
    | exact SvmPeel.PureOp.pureM
    | refine PureM.bind SvmPeel.PureOp.pureM fun _ => ?_
    | refine PureM.ite _ (fun _ => ?_) fun _ => ?_

open LeanSVM.Verify.WireAuto

private instance instPureParse (feed : AccountView) (a b c : Ptr) (ft : UInt8) (p q : Bool) (m cs ct : UInt64) :
    SvmPeel.PureOp (parseOracleFeed feed a b c ft p q m cs ct) := ⟨pure_parse feed a b c ft p q m cs ct⟩

private theorem room_after {s t : SvmState} {K j k : Nat} (hr : MathSpecs.StackRoom s K)
    (hs : MathSpecs.StackStep s t j) (hk : j + k ≤ K) : MathSpecs.StackRoom t k := by
  have h1 := hs.1
  have h2 := hs.2
  have h3 := hr.1
  have h4 := hr.2
  exact ⟨by omega, by omega⟩

private theorem cum {s t u : SvmState} {j k : Nat}
    (c : MemStackOr s t (fun _ => False) ∧ MathSpecs.StackStep s t j)
    (g : MemStackOr t u (fun _ => False) ∧ MathSpecs.StackStep t u k) :
    MemStackOr s u (fun _ => False) ∧ MathSpecs.StackStep s u (j + k) :=
  ⟨CpiBufAuto.stackOnly_trans c.1 g.1, c.2.trans g.2⟩

private theorem seg_mono {s t : SvmState} {j k : Nat}
    (c : MemStackOr s t (fun _ => False) ∧ MathSpecs.StackStep s t j) (h : j ≤ k) :
    MemStackOr s t (fun _ => False) ∧ MathSpecs.StackStep s t k :=
  ⟨c.1, by
    have := c.2.1
    have := c.2.2
    exact ⟨by omega, by omega⟩⟩

private theorem seg_refl (s : SvmState) (k : Nat) :
    MemStackOr s s (fun _ => False) ∧ MathSpecs.StackStep s s k :=
  ⟨CpiBufAuto.stackOnly_refl s, MathSpecs.StackStep.refl s k⟩

private theorem md_seg {a b c q : UInt64} {s t : SvmState} (hr : MathSpecs.StackRoom s 8)
    (h : Math.mulDiv64 a b c s = .ok q t) :
    MemStackOr s t (fun _ => False) ∧ MathSpecs.StackStep s t 8 := by
  refine ⟨CpiBufAuto.stackOnly_of_memEqOutside (WritesWithin.mulDiv64_stack_frame a b c q s t hr.1 hr.2 h), ?_⟩
  obtain ⟨-, -, hsp, -⟩ := Math.mulDiv64_ok_spec a b c q s t hr.1 h
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hr1 := hr.1
  have hsub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8]
  have h1 := hr.1
  unfold MathSpecs.StackStep
  rcases hsp with hsp | hsp
  all_goals rw [hsp]
  · exact ⟨by omega, Nat.le_refl _⟩
  · exact ⟨by omega, by omega⟩

private theorem mdc_seg {a b c q : UInt64} {s t : SvmState} (hr : MathSpecs.StackRoom s 8)
    (h : Math.mulDiv64Ceil a b c s = .ok q t) :
    MemStackOr s t (fun _ => False) ∧ MathSpecs.StackStep s t 8 := by
  refine ⟨CpiBufAuto.stackOnly_of_memEqOutside (WritesWithin.mulDiv64Ceil_stack_frame a b c q s t hr.1 hr.2 h), ?_⟩
  obtain ⟨-, -, hsp, -⟩ := Math.mulDiv64Ceil_ok_spec a b c q s t hr.1 h
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hr1 := hr.1
  have hsub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8]
  have h1 := hr.1
  unfold MathSpecs.StackStep
  rcases hsp with hsp | hsp
  all_goals rw [hsp]
  · exact ⟨by omega, Nat.le_refl _⟩
  · exact ⟨by omega, by omega⟩

/-- Entry-state reduce-only theorem. The prefix of `oracleAmmQuoteBody` before `requireAmmExitOpen` runs only
    `findPflLegSlotLoop`, `checkedAdd64`, `parseOracleFeed` (all pure), `getClockSlotAndTs` and `mulDiv64*`
    (stack-only, at most 96 bytes of stack), and it has no `storeU*`, so the matcher's `exitRequestSlot` /
    `exitUnlockSlot` (account memory, `inAccMem`) read the same in the entry state `s` and at the gate. Hence a
    requested exit that has unlocked (`exitUnlockSlot ≤ now`) forces `AmmReducing` on the entry state itself:
    every admitted quote after unlock reduces inventory. -/
theorem amm_exit_mode_reduce_only {d sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64} {mode takerIsLong isRamping : UInt8}
    {s s' : SvmState} (hroom : MathSpecs.StackRoom s 128)
    (hq : CpiBufAuto.inAccMem (d + AmmOff.exitRequestSlot) 8) (hu : CpiBufAuto.inAccMem (d + AmmOff.exitUnlockSlot) 8)
    (h : oracleAmmQuoteBody d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode
      takerIsLong isRamping s = .ok () s') :
    ∃ invSlot equity now ts beforeClock beforeFeed,
      findPflLegSlotLoop fData mid 0 s = .ok invSlot s ∧
      checkedAdd64 (s.readU64 (fData + PflOff.capital)) (s.readU64 (fData + PflOff.totalLockedMm)) s =
        .ok equity beforeClock ∧
      getClockSlotAndTs beforeClock = .ok (now, ts) beforeFeed ∧
      (s.readU64 (d + AmmOff.exitRequestSlot) ≠ 0 → s.readU64 (d + AmmOff.exitUnlockSlot) ≤ now →
        AmmReducing fData invSlot mode takerIsLong s) := by
  obtain ⟨invSlot, hSlot, h⟩ := (do_bind_pure_ok_iff SvmPeel.PureOp.pureM ..).mp h
  have h := readIf (a := loadU8 _ _) rfl h
  have h := readIf (a := loadU64 _ _) rfl h
  svm_symexec h 5
  obtain ⟨equity, beforeClock, hEq, h⟩ := step_bind h
  have hbc : beforeClock = s := SvmPeel.PureOp.pureM s _ _ hEq
  subst hbc
  obtain ⟨⟨now, ts⟩, beforeFeed, hClock, h⟩ := step_bind h
  have seg1 : MemStackOr beforeClock beforeFeed (fun _ => False) ∧ MathSpecs.StackStep beforeClock beforeFeed 40 := by
    svm_symexec hClock using [getClockSlotAndTs] with hF hS
    refine ⟨?_, hS⟩
    svm_frame_close
  svm_symexec h 4
  obtain ⟨⟨feedP, feedC⟩, afterFeed, hFeed, h⟩ := step_bind h
  have ehFeed := (SvmPeel.PureOp.pureM _ _ _ hFeed).symm
  subst ehFeed
  obtain ⟨maxC, afterConf, hMax, h⟩ := step_bind h
  have seg2 := cum seg1 (md_seg (room_after hroom seg1.2 (by omega)) hMax)
  obtain ⟨hConf, h⟩ := step_require h
  svm_symexec h 4
  rw [← TypedEwmaAndOcoSpecs.ite_bind_solana] at h
  obtain ⟨x1, t1, hx1, h⟩ := step_bind h
  have p1 : MemStackOr afterConf t1 (fun _ => False) ∧ MathSpecs.StackStep afterConf t1 8 := by
    have hr := room_after hroom seg2.2 (k := 8) (by omega)
    svm_symexec +split hx1 with hF hS
    all_goals first
      | (subst hpost
         exact ⟨CpiBufAuto.stackOnly_refl _, MathSpecs.StackStep.refl _ _⟩)
      | (refine ⟨?_, by
           have := hS.1
           have := hS.2
           exact ⟨by omega, by omega⟩⟩
         svm_frame_close)
  have seg3 := cum seg2 p1
  obtain ⟨x2, t2, hx2, h⟩ := step_bind h
  have seg4 := cum seg3 (md_seg (room_after hroom seg3.2 (by omega)) hx2)
  obtain ⟨x3, t3, hx3, h⟩ := step_bind h
  have ehx3 := (SvmPeel.PureOp.pureM _ _ _ hx3).symm
  subst ehx3
  obtain ⟨x4, t4, hx4, h⟩ := step_bind h
  have ehx4 := (SvmPeel.PureOp.pureM _ _ _ hx4).symm
  subst ehx4
  obtain ⟨x5, t5, hx5, h⟩ := step_bind h
  have ehx5 := (SvmPeel.PureOp.pureM _ _ _ hx5).symm
  subst ehx5
  extract_lets -underBinder +onlyGivenNames next at h
  simp only [← bind_assoc, joinUnit] at h
  obtain ⟨y0, u0, hy0, tail⟩ := step_bind h
  have ehy0 := (SvmPeel.PureOp.pureM _ _ _ hy0).symm
  subst ehy0
  obtain ⟨y1, u1, hy1, tail⟩ := step_bind tail
  have ehy1 := (SvmPeel.PureOp.pureM _ _ _ hy1).symm
  subst ehy1
  obtain ⟨y2, u2, hy2, tail⟩ := step_bind tail
  have ehy2 := (SvmPeel.PureOp.pureM _ _ _ hy2).symm
  subst ehy2
  obtain ⟨y3, u3, hy3, tail⟩ := step_bind tail
  have ehy3 := (SvmPeel.PureOp.pureM _ _ _ hy3).symm
  subst ehy3
  obtain ⟨y4, u4, hy4, tail⟩ := step_bind tail
  have ehy4 := (SvmPeel.PureOp.pureM _ _ _ hy4).symm
  subst ehy4
  obtain ⟨y5, u5, hy5, tail⟩ := step_bind tail
  have ehy5 := (SvmPeel.PureOp.pureM _ _ _ hy5).symm
  subst ehy5
  extract_lets -underBinder +onlyGivenNames mag buying dt flow at tail
  simp only [← bind_assoc, ← TypedEwmaAndOcoSpecs.ite_bind_solana] at tail
  obtain ⟨z0, v0, hz0, tail⟩ := step_bind tail
  have p2 : MemStackOr t2 v0 (fun _ => False) ∧ MathSpecs.StackStep t2 v0 16 := by
    have hr := room_after hroom seg4.2 (k := 16) (by omega)
    svm_symexec +split hz0 with hF hS
    all_goals first
      | (subst hpost
         exact ⟨CpiBufAuto.stackOnly_refl _, MathSpecs.StackStep.refl _ _⟩)
      | (refine ⟨?_, by
           have := hS.1
           have := hS.2
           exact ⟨by omega, by omega⟩⟩
         svm_frame_close)
  have seg5 := cum seg4 p2
  dsimp (config := { zeta := false }) only [flow] at tail
  extract_lets -underBinder +onlyGivenNames price at tail
  simp only [← bind_assoc, ← TypedEwmaAndOcoSpecs.ite_bind_solana] at tail
  obtain ⟨w0, r0, hw0, h⟩ := step_bind tail
  have p3 : MemStackOr v0 r0 (fun _ => False) ∧ MathSpecs.StackStep v0 r0 16 := by
    have hr := room_after hroom seg5.2 (k := 16) (by omega)
    split at hw0
    · obtain ⟨xa, ta, h1, h2⟩ := step_bind hw0
      have q1 : MemStackOr v0 ta (fun _ => False) ∧ MathSpecs.StackStep v0 ta 8 := by
        split at h1
        · obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h1
          exact seg_refl _ _
        · split at h1
          all_goals split at h1
          all_goals
            obtain ⟨xc, tc, h5, h6⟩ := step_bind h1
            obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h6
            exact mdc_seg (MathSpecs.StackRoom.mono hr (by omega)) h5
      have hr2 := room_after hr q1.2 (k := 8) (by omega)
      split at h2
      · obtain ⟨xb, tb, h3, h4⟩ := step_bind h2
        have q2 := md_seg hr2 h3
        split at h4
        all_goals
          obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h4
          exact cum q1 q2
      · obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h2
        exact seg_mono q1 (by omega)
    · obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hw0
      exact seg_refl _ _
  have seg6 := cum seg5 p3
  refine ⟨invSlot, equity, now, ts, beforeClock, beforeFeed, hSlot, hEq, hClock, ?_⟩
  rcases (do_ite_ok_iff ..).mp h with ⟨red, h⟩ | ⟨red, h⟩
  · exact fun _ _ => red
  · intro hx hu'
    simp only [Bool.eq_false_iff.mpr red, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, sX, hOpen, _⟩ := step_bind h
    refine (exit_gate_blocks hOpen ?_ ?_).elim
    · rw [CpiBufAuto.stackOnly_preserves_readU64 seg6.1 hq]
      exact hx
    · rw [CpiBufAuto.stackOnly_preserves_readU64 seg6.1 hu]
      exact hu'

/-- Ledger of one vault: `total` is `totalPendingShares`, `recs` the receipts' `pendingWithdrawShares`. -/
structure Ledger where
  total : Nat
  recs : List Nat

/-- One vault instruction. Only Ops 3, 5, 6 store `totalPendingShares` (the source has no other store), so
    Ops 1, 4, 7, 8 and a top-up `DepositVault` are `frame` steps, and `InitVault` yields the initial ledger. -/
inductive Step : Ledger → Ledger → Prop
  | frame (L : Ledger) : Step L L
  | openReceipt (t : Nat) (rs : List Nat) : Step ⟨t, rs⟩ ⟨t, 0 :: rs⟩
  | request (t r : Nat) (a b : List Nat) : Step ⟨t, a ++ 0 :: b⟩ ⟨t + r, a ++ r :: b⟩
  | cancel (t p : Nat) (a b : List Nat) : Step ⟨t, a ++ p :: b⟩ ⟨t - p, a ++ 0 :: b⟩
  | withdraw (t p burn : Nat) (a b : List Nat) :
      Step ⟨t, a ++ p :: b⟩ ⟨t - min burn p, a ++ (p - min burn p) :: b⟩
  | close (t : Nat) (a b : List Nat) : Step ⟨t, a ++ 0 :: b⟩ ⟨t, a ++ b⟩

/-- Ledgers reachable from a fresh `InitVault`. -/
inductive Reach : Ledger → Prop
  | init : Reach ⟨0, []⟩
  | step {L L' : Ledger} : Reach L → Step L L' → Reach L'

/-- Conservation on the abstract vault ledger model: `Reach` is built from `Step`, which mirrors the three compiled
    vault-side deltas of `vault_pending_deltas_compiled` (Ops 3, 5, 6). It proves `totalPendingShares` equals the sum
    of the receipts' `pendingWithdrawShares` on that model only. A refinement from the compiled receipt map (the
    on-chain receipt accounts) to `Ledger` is separate work and is not proved here. -/
theorem vault_totalPendingShares_conserved {L : Ledger} (reach : Reach L) : L.total = L.recs.sum := by
  induction reach with
  | init => rfl
  | step _ st ih =>
    cases st
    all_goals try simp only [List.sum_append, List.sum_cons] at ih ⊢
    all_goals omega

/-- The vault-side deltas of the three storing ops are the compiled ones used by `Step`. -/
theorem vault_pending_deltas_compiled :
    type_of% @handleRequestWithdrawVault_totalPendingShares ∧ type_of% @handleCancelWithdrawVault_totalPendingShares ∧
    type_of% @handleWithdrawVault_totalPendingShares :=
  ⟨@handleRequestWithdrawVault_totalPendingShares, @handleCancelWithdrawVault_totalPendingShares,
    @handleWithdrawVault_totalPendingShares⟩

theorem pv_exit_gate_le_fifth {fData : Ptr} {payout equity : UInt64} {s t : SvmState}
    (im : s.readU64 (fData + PflOff.totalIm) ≤ equity / 5)
    (add : checkedAdd64 (s.readU64 (fData + PflOff.capital))
      (s.readU64 (fData + PflOff.totalLockedMm)) s = .ok equity t) :
    pvRequireExitGate fData payout s = .ok () t := by
  unfold pvRequireExitGate
  change (checkedAdd64 (s.readU64 (fData + PflOff.capital))
    (s.readU64 (fData + PflOff.totalLockedMm)) >>= fun postEq =>
      SolanaM.require (payout == 0 || s.readU64 (fData + PflOff.totalIm) == 0 ||
        s.readU64 (fData + PflOff.totalIm) <= postEq / 5) VErr.imCapExceeded) s = .ok () t
  rw [LeanSVM.Verify.bind_ok_iff]
  refine ⟨equity, t, add, ?_⟩
  apply LeanSVM.Verify.require_succeeds
  simp [im]

/-- Assuming `UnwindProgress` of the inventory measure, some `k ≤ inventory 0` is flat. On that
    SAME post-unwind state `st k`, a flat LP passes the 20% exit gate for every payout, and a queued, matured burn
    within the pending request passes the cap. This proves simultaneous satisfaction of both withdrawal gates on one
    state. The existence of a full compiled `handleWithdrawVault` run is separate (issue 82). -/
theorem vault_amm_exit_enables_lp_withdraw {rData fData : Ptr} {burn live now : UInt64}
    {inventory totalIm : Nat → Nat} {st : Nat → SvmState}
    (progress : UnwindProgress inventory) (flatIm : ∀ k, inventory k = 0 → totalIm k = 0)
    (im : ∀ k, (st k).readU64 (fData + PflOff.totalIm) = (totalIm k).toUInt64)
    (add : ∀ k, ∃ equity t, checkedAdd64 ((st k).readU64 (fData + PflOff.capital))
      ((st k).readU64 (fData + PflOff.totalLockedMm)) (st k) = .ok equity t)
    (pending : ∀ k, (st k).readU64 (rData + PvRecOff.pendingWithdrawShares) > 0)
    (bounded : ∀ k, burn ≤ (st k).readU64 (rData + PvRecOff.pendingWithdrawShares))
    (mature : ∀ k, (st k).readU64 (rData + PvRecOff.withdrawUnlockSlot) ≤ now)
    (arith : ∀ k, ∃ limit t0, Math.mulDiv64 burn ((st k).readU64 (rData + PvRecOff.exitCapPayout))
      ((st k).readU64 (rData + PvRecOff.pendingWithdrawShares)) (st k) = .ok limit t0) :
    ∃ k, k ≤ inventory 0 ∧ inventory k = 0 ∧ (∀ payout, ∃ t, pvRequireExitGate fData payout (st k) = .ok () t) ∧
      ∃ limit t0, pvExitCapLimit rData burn live now (st k) = .ok (min live limit) t0 := by
  obtain ⟨k, hk, hinv, hzero⟩ := pv_amm_unwind_reaches_zero_im inventory totalIm progress flatIm
  obtain ⟨equity, t, hadd⟩ := add k
  obtain ⟨limit, t0, har⟩ := arith k
  exact ⟨k, hk, hinv, fun payout => ⟨t, pv_exit_gate_zero_im (by simp [im k, hzero]) hadd⟩, limit, t0,
    pv_exit_cap_constructive (pending k) (bounded k) (mature k) har⟩

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultAmmExit."

end Percolator.Verify.TypedVaultAmmExit
