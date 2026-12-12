import Percolator.Verify.TypedInsuranceSpecs
import Percolator.Verify.TypedVaultAmmRewards

/-!
Withdraw-queue non-interference (percolator-lean#84), pure trace layer
plus compiled receipt footprints for Insurance Ops 3/4/5 and Vault Op 6 (remaining 9 CPI/loop ops in Part 2).
Pure trace state `(I, S, P)` models cash NAV (`F = 0`, zero fronted claims), total shares, and total pending shares.
A protected receipt holds `b` shares (`p` pending) with a fixed payout cap `xCap` (for a full burn of `p` shares;
partial burns prorate `xCap`). Every step is another user's operation using `insDepositMintNat` / `insWithdrawPayoutNat`.
-/
namespace Percolator.Verify.TypedWithdrawQueueNi
open LeanSVM LeanSVM.Verify Percolator InsuranceModule TypedInsuranceSpecs

/-- One operation by another user, leaving the protected `b` shares and `p` pending shares untouched. -/
inductive OtherStep (b p : Nat) : Nat × Nat × Nat → Nat × Nat × Nat → Prop
  | deposit (I S P amt : Nat) :
      OtherStep b p (I, S, P) (I + amt, S + insDepositMintNat S I amt, P)
  | request (I S P r : Nat) (hFit : P + r ≤ S) : OtherStep b p (I, S, P) (I, S, P + r)
  | cancel (I S P c : Nat) (hFit : c + p ≤ P) : OtherStep b p (I, S, P) (I, S, P - c)
  | withdraw (I S P w q : Nat) (hBurn : w + b ≤ S) (hPend : w + p ≤ P) (hPay : q ≤ insWithdrawPayoutNat w I S) :
      OtherStep b p (I, S, P) (I - q, S - w, P - w)

/-- Arbitrary interleaving of other users' operations. -/
abbrev OtherTrace (b p : Nat) := Star (OtherStep b p)

/-- The protected holder's payout from a matured request: live pro-rata value capped by the snapshot. -/
def payout (b I S xCap : Nat) : Nat := min (b * I / S) xCap

private theorem step_inv {b p I₀ S₀ : Nat} {x y : Nat × Nat × Nat} (hb : 0 < b)
    (hI : b ≤ x.2.1 ∧ p ≤ x.2.2 ∧ x.2.2 ≤ x.2.1 ∧ I₀ * x.2.1 ≤ x.1 * S₀) (hst : OtherStep b p x y) :
    b ≤ y.2.1 ∧ p ≤ y.2.2 ∧ y.2.2 ≤ y.2.1 ∧ I₀ * y.2.1 ≤ y.1 * S₀ := by
  obtain ⟨hbS, hpP, hPS, hr⟩ := hI
  cases hst with
  | deposit I S P amt =>
    dsimp only at hbS hpP hPS hr ⊢
    have hSpos : 0 < S := Nat.lt_of_lt_of_le hb hbS
    simp only [insDepositMintNat, Nat.pos_iff_ne_zero.mp hSpos, ite_false]
    by_cases hz : I = 0
    · have h0 : I₀ = 0 := by
        subst hz
        have : I₀ * S = 0 := Nat.le_zero.mp (by simpa using hr)
        exact (Nat.mul_eq_zero.mp this).resolve_right (Nat.pos_iff_ne_zero.mp hSpos)
      simp only [hz, h0, ite_true, Nat.zero_mul, Nat.zero_le, and_true]
      omega
    · have hMono := SharePool.mint_nav_monotone amt S I hSpos (Nat.pos_of_ne_zero hz)
      simp only [hz, ite_false]
      refine ⟨Nat.le_add_right_of_le hbS, hpP, Nat.le_add_right_of_le hPS, Nat.le_of_mul_le_mul_right (c := S) ?_ hSpos⟩
      calc I₀ * (S + amt * S / I) * S = (I₀ * S) * (S + amt * S / I) := by ac_rfl
        _ ≤ (I * S₀) * (S + amt * S / I) := Nat.mul_le_mul_right _ hr
        _ = S₀ * (I * (S + amt * S / I)) := by ac_rfl
        _ ≤ S₀ * ((I + amt) * S) := Nat.mul_le_mul_left _ hMono
        _ = (I + amt) * S₀ * S := by ac_rfl
  | request I S P r hFit =>
    dsimp only at hbS hpP hPS hr ⊢
    exact ⟨hbS, Nat.le_add_right_of_le hpP, hFit, hr⟩
  | cancel I S P c hFit =>
    dsimp only at hbS hpP hPS hr ⊢
    exact ⟨hbS, by omega, by omega, hr⟩
  | withdraw I S P w q hBurn hPend hPay =>
    dsimp only at hbS hpP hPS hr ⊢
    have hSpos : 0 < S := Nat.lt_of_lt_of_le hb hbS
    have hq : q ≤ (w * I) / S := by simpa [insWithdrawPayoutNat, Nat.pos_iff_ne_zero.mp hSpos] using hPay
    obtain ⟨-, hC, -⟩ := withdraw_capped_preserves_both I 0 S w q hSpos (by omega) hq
    refine ⟨by omega, by omega, by omega, Nat.le_of_mul_le_mul_right (c := S) ?_ hSpos⟩
    calc I₀ * (S - w) * S = (I₀ * S) * (S - w) := by ac_rfl
      _ ≤ (I * S₀) * (S - w) := Nat.mul_le_mul_right _ hr
      _ = S₀ * (I * (S - w)) := by ac_rfl
      _ ≤ S₀ * ((I - q) * S) := Nat.mul_le_mul_left _ hC
      _ = (I - q) * S₀ * S := by ac_rfl

/-- Across any interleaving of other users' deposits, requests, cancels and withdrawals: the protected shares and
pending shares stay covered by the totals, and the cash-per-share ratio never decreases. -/
theorem otherTrace_conserves_and_ratio_monotone {b p : Nat} {x y : Nat × Nat × Nat} (hb : 0 < b)
    (h : OtherTrace b p x y) (hbS : b ≤ x.2.1) (hpP : p ≤ x.2.2) (hPS : x.2.2 ≤ x.2.1) :
    b ≤ y.2.1 ∧ p ≤ y.2.2 ∧ y.2.2 ≤ y.2.1 ∧ x.1 * y.2.1 ≤ y.1 * x.2.1 := by
  induction h with
  | refl => exact ⟨hbS, hpP, hPS, Nat.le_refl _⟩
  | snoc _ hst ih => exact step_inv hb ih hst

/-- **Queue/NAV non-interference.** Other users' interleaved operations never shrink the protected payout
`min(floor(b * I / S), xCap)` below its starting value. -/
theorem protected_payout_never_shrinks {b p xCap : Nat} {x y : Nat × Nat × Nat} (hb : 0 < b)
    (h : OtherTrace b p x y) (hbS : b ≤ x.2.1) (hpP : p ≤ x.2.2) (hPS : x.2.2 ≤ x.2.1) :
    payout b x.1 x.2.1 xCap ≤ payout b y.1 y.2.1 xCap := by
  obtain ⟨hbS', -, -, hr⟩ := otherTrace_conserves_and_ratio_monotone hb h hbS hpP hPS
  have hS₀ : 0 < x.2.1 := Nat.lt_of_lt_of_le hb hbS
  have hS : 0 < y.2.1 := Nat.lt_of_lt_of_le hb hbS'
  have hdiv : b * x.1 / x.2.1 ≤ b * y.1 / y.2.1 :=
    (Nat.le_div_iff_mul_le hS).mpr (Nat.le_of_mul_le_mul_right (c := x.2.1) ?_ hS₀)
  · unfold payout
    omega
  calc b * x.1 / x.2.1 * y.2.1 * x.2.1 = (b * x.1 / x.2.1 * x.2.1) * y.2.1 := by ac_rfl
    _ ≤ (b * x.1) * y.2.1 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = b * (x.1 * y.2.1) := by ac_rfl
    _ ≤ b * (y.1 * x.2.1) := Nat.mul_le_mul_left _ hr
    _ = b * y.1 * x.2.1 := by ac_rfl

/-- A request is mature when its unlock slot and the deposit cooldown have both passed. -/
def Matured (unlock lastDeposit cooldown cur : Nat) : Prop := unlock ≤ cur ∧ lastDeposit + cooldown ≤ cur

/-- Maturity is monotone in the clock. -/
theorem matured_mono {u d c t t' : Nat} (h : Matured u d c t) (ht : t ≤ t') : Matured u d c t' :=
  ⟨Nat.le_trans h.1 ht, Nat.le_trans h.2 ht⟩

/-! ### Receipt-field non-interference on the compiled handlers -/
section Frame
open LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep

private theorem ins_getClock {r : UInt64} {s s' : SvmState} (h : InsuranceModule.getClockSlot s = .ok r s') :
    LeanSVM.getClockSlot s = .ok r s' := by
  unfold InsuranceModule.getClockSlot at h
  unfold LeanSVM.getClockSlot LeanSVM.getClock
  simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using h

private theorem ins_clock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (InsuranceModule.getClockSlot >>= f) s = .ok r t) :
    ∃ u, u.cpiHandler = s.cpiHandler ∧ SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 40 ∧
      f s.slot u = .ok r t :=
  let ⟨v, u, hc, hf⟩ := (bind_ok_iff ..).mp run
  let ⟨w, hw, hF, hS, hn⟩ := AgaveAuto.step_getClockSlot room ((bind_ok_iff ..).mpr ⟨v, u, ins_getClock hc, hf⟩)
  ⟨w, SvmMetaPres.getClockSlot.cpiHandler hw, hF, hS, hn⟩

/-- Protected receipt data `[R, R + wR)` lies in account memory and avoids every written address `W`. -/
def Apart (R wR : Ptr) (W : Ptr → Prop) : Prop := SpanValid R wR ∧ ∀ x, inSpan R wR x → ¬ W x

/-- The transaction's signer account `owner` is not the protected owner key stored at `p`. -/
def NotSignedBy (s : SvmState) (p : Ptr) (owner : AccountView) : Prop :=
  s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 → readPubkey s p ≠ readPubkey s owner.keyPtr

/-- The protected receipt `R` is either apart from every write, or it is the operated receipt `rc` whose stored
owner differs from the transaction's signer `owner` (refuted by the handler's owner check). -/
def Shielded (s : SvmState) (R wR : Ptr) (W : Ptr → Prop) (rc ownOff : Ptr) (owner : AccountView) : Prop :=
  Apart R wR W ∨ (R = rc ∧ NotSignedBy s (R + ownOff) owner)

private theorem keep_span {R wR off n : Ptr} {W : Ptr → Prop}
    (hA : Apart R wR W) (fit : off.toNat + n.toNat ≤ wR.toNat) (x : Ptr) (hx : inSpan (R + off) n x) :
    ¬ stackOrRegion W x := by
  obtain ⟨⟨hlo, hhi⟩, hd⟩ := hA
  have hnw : (R + off).toNat = R.toNat + off.toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [inSpan, hnw] at hx
  rintro (hlt | hw)
  · omega
  · exact hd x ⟨by omega, by omega⟩ hw

/-- Fields of a receipt that must survive: `u64s` are word offsets and `keys` are pubkey offsets. -/
def Kept (s t : SvmState) (R : Ptr) (u64s keys : List UInt64) : Prop :=
  (∀ o ∈ u64s, t.readU64 (R + o) = s.readU64 (R + o)) ∧ ∀ o ∈ keys, readPubkey t (R + o) = readPubkey s (R + o)

/-- Insurance receipt: `shares`, `pendingWithdrawShares`, `withdrawUnlockSlot`, `exitCapPayout`, `lastDepositSlot`,
`owner`, `pool`. -/
def InsRecKept (s t : SvmState) (R : Ptr) : Prop :=
  Kept s t R [InsRecOff.shares, InsRecOff.pendingWithdrawShares, InsRecOff.withdrawUnlockSlot,
    InsRecOff.exitCapPayout, InsRecOff.lastDepositSlot] [InsRecOff.owner, InsRecOff.pool]

/-- Vault receipt: the same fields with `vault` in place of `pool`. -/
def PvRecKept (s t : SvmState) (R : Ptr) : Prop :=
  Kept s t R [PercolatorVault.PvRecOff.shares, PercolatorVault.PvRecOff.pendingWithdrawShares,
    PercolatorVault.PvRecOff.withdrawUnlockSlot, PercolatorVault.PvRecOff.exitCapPayout,
    PercolatorVault.PvRecOff.lastDepositSlot] [PercolatorVault.PvRecOff.owner, PercolatorVault.PvRecOff.vault]

theorem kept_of_apart {s t : SvmState} {R wR : Ptr} {W : Ptr → Prop} {u64s keys : List UInt64}
    (h : MemStackOr s t W) (hA : Apart R wR W) (f8' : u64s.all (·.toNat + 8 ≤ wR.toNat) = true)
    (f32' : keys.all (·.toNat + 32 ≤ wR.toNat) = true) : Kept s t R u64s keys := by
  have f8 : ∀ o ∈ u64s, o.toNat + 8 ≤ wR.toNat := fun o ho => of_decide_eq_true (List.all_eq_true.mp f8' o ho)
  have f32 : ∀ o ∈ keys, o.toNat + 32 ≤ wR.toNat := fun o ho => of_decide_eq_true (List.all_eq_true.mp f32' o ho)
  refine ⟨fun o ho => ?_, fun o ho => ?_⟩
  · have hnw : (R + o).toNat + 8 ≤ 2 ^ 64 := by
      have h1 := hA.1.2
      have h2 := f8 o ho
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
    exact readU64_eq_of_mem_eq_outside hnw h (keep_span hA (n := 8) (f8 o ho))
  · have hnw : (R + o).toNat + 32 ≤ 2 ^ 64 := by
      have h1 := hA.1.2
      have h2 := f32 o ho
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
    exact readPubkey_eq_of_mem_eq_outside hnw h (keep_span hA (n := 32) (f32 o ho))

/-- Insurance Op 5 (`CancelWithdraw`). -/
theorem insCancel_receipt_ni {input : Ptr} {s s' : SvmState} (hSpLo : 40 < s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleCancelWithdraw input s = .ok () s') :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (receipt.dataPtr + InsRecOff.owner) = readPubkey s owner.keyPtr ∧
      ∀ R, SpanValid receipt.dataPtr InsRecOff.size →
        Shielded s R InsRecOff.size (inSpan receipt.dataPtr InsRecOff.size)
          receipt.dataPtr InsRecOff.owner owner →
        InsRecKept s s' R := by
  unfold InsuranceModule.handleCancelWithdraw at h
  svm_symexec h using [ins_clock]
  refine ⟨receipt, owner, _, progId, hparse, hreq_1, hreq_5, fun R hv hR => ?_⟩
  have hF : MemStackOr s s' (inSpan receipt.dataPtr InsRecOff.size) := by svm_frame_close
  rcases hR with hA | ⟨rfl, hNS⟩
  · exact kept_of_apart hF hA (by decide +kernel) (by decide +kernel)
  · exact absurd hreq_5 (hNS hreq_1)

/-- Insurance Op 3 (`CloseReceipt`): writes the receipt data and two lamport words. -/
theorem insClose_receipt_ni {input : Ptr} {s s' : SvmState} (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleCloseReceipt input s = .ok () s') :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (receipt.dataPtr + InsRecOff.owner) = readPubkey s owner.keyPtr ∧
      ∀ R, SpanValid receipt.dataPtr InsRecOff.size →
        Shielded s R InsRecOff.size (fun x => inSpan receipt.dataPtr InsRecOff.size x ∨
          inSpan (owner + ABI.accLamportsOffset) 8 x ∨ inSpan (receipt + ABI.accLamportsOffset) 8 x)
          receipt.dataPtr InsRecOff.owner owner → InsRecKept s s' R := by
  unfold InsuranceModule.handleCloseReceipt at h
  svm_symexec h
  refine ⟨receipt, owner, _, progId, hparse, hreq_2, hreq_6, fun R hv hR => ?_⟩
  have hF : MemStackOr s s' (fun x => inSpan receipt.dataPtr InsRecOff.size x ∨
      inSpan (owner + ABI.accLamportsOffset) 8 x ∨ inSpan (receipt + ABI.accLamportsOffset) 8 x) := by
    svm_frame_close
  rcases hR with hA | ⟨rfl, hNS⟩
  · exact kept_of_apart hF hA (by decide +kernel) (by decide +kernel)
  · exact absurd hreq_6 (hNS hreq_2)

/-- Insurance Op 4 (`RequestWithdraw`), any pool kind. -/
theorem insRequest_receipt_ni {input : Ptr} {k : UInt8} {s s' : SvmState} (hSpLo : 48 < s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : InsuranceModule.handleRequestWithdrawK k input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (receipt.dataPtr + InsRecOff.owner) = readPubkey s owner.keyPtr ∧
      ∀ R, SpanValid receipt.dataPtr InsRecOff.size →
        Shielded s R InsRecOff.size (inSpan receipt.dataPtr InsRecOff.size)
          receipt.dataPtr InsRecOff.owner owner →
        InsRecKept s s' R := by
  unfold InsuranceModule.handleRequestWithdrawK at h
  svm_symexec +split h using [checkInsPool, ins_clock, requireMarketId, requestNav]
  all_goals
    refine ⟨pool, receipt, owner, mkt, _, progId, hparse, hreq_2, hreq_10, fun R hv hR => ?_⟩
    have hF : MemStackOr s s' (inSpan receipt.dataPtr InsRecOff.size) := by svm_frame_close
    rcases hR with hA | ⟨rfl, hNS⟩
    · exact kept_of_apart hF hA (by decide +kernel) (by decide +kernel)
    · exact absurd hreq_10 (hNS hreq_2)

/-- Vault Op 6 (`CancelWithdrawVault`): writes the receipt and the vault's `totalPendingShares`. -/
theorem pvCancel_receipt_ni {input : Ptr} {s s' : SvmState} (hSpLo : 40 < s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : PercolatorVault.handleCancelWithdrawVault input s = .ok () s') :
    ∃ (vault receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseStrict3 input PErr.aliasedAccounts s = .ok (vault, receipt, owner, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (receipt.dataPtr + PercolatorVault.PvRecOff.owner) = readPubkey s owner.keyPtr ∧
      ∀ R, SpanValid receipt.dataPtr PercolatorVault.PvRecOff.size →
        SpanValid vault.dataPtr PercolatorVault.PvOff.size →
        Shielded s R PercolatorVault.PvRecOff.size (fun x => inSpan receipt.dataPtr PercolatorVault.PvRecOff.size x ∨
          inSpan (vault.dataPtr + PercolatorVault.PvOff.totalPendingShares) 8 x)
          receipt.dataPtr PercolatorVault.PvRecOff.owner owner → PvRecKept s s' R := by
  unfold PercolatorVault.handleCancelWithdrawVault at h
  svm_symexec h using [PercolatorVault.checkPvVault]
  obtain ⟨curSlot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
  have ⟨hSlot, _, _, _, _⟩ := do_getSlot_ok hSpLo hSpHi (TypedVaultAmmRewards.pv_getClockSlot_eq _ _ _ hClk)
  svm_symexec h using [PercolatorVault.accruePvReceipt]
  refine ⟨vault, receipt, owner, _, progId, hparse, hreq_1, hreq_9, fun R hv hv' hR => ?_⟩
  have hF : MemStackOr s s' (fun x => inSpan receipt.dataPtr PercolatorVault.PvRecOff.size x ∨
      inSpan (vault.dataPtr + PercolatorVault.PvOff.totalPendingShares) 8 x) := by svm_frame_close
  rcases hR with hA | ⟨rfl, hNS⟩
  · exact kept_of_apart hF hA (by decide +kernel) (by decide +kernel)
  · exact absurd hreq_9 (hNS hreq_1)

end Frame
end Percolator.Verify.TypedWithdrawQueueNi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWithdrawQueueNi."
