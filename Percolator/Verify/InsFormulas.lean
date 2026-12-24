import Percolator.Insurance.Impl.Layout

/-!
# Percolator.Verify.InsFormulas

The arithmetic of a pool on plain numbers: the shares that a deposit mints and the cash that a withdrawal pays.
-/
set_option autoImplicit false

namespace Percolator.InsuranceModule

/-- Exact shares minted on deposit `amount` at combined NAV `nav = I + F`. -/
def insDepositMintNat (totSh nav amount : Nat) : Nat :=
  if totSh = 0 then
    amount - DEAD_INS_SHARES.toNat
  else if nav = 0 then
    0
  else
    (amount * totSh) / nav

/-- Exact cash-only pro-rata payout on burning `burnShares` against unencumbered cash `I`. -/
def insWithdrawPayoutNat (burnShares ins totSh : Nat) : Nat :=
  if totSh = 0 then 0 else (burnShares * ins) / totSh

/-- **THEOREM 1 (`firstDeposit_locks_dead_shares`)**:
    On the first deposit (`amount > DEAD_INS_SHARES`), `minted = amount - DEAD_INS_SHARES > 0`
    and `newTotalShares = nav + amount`, at least `DEAD_INS_SHARES` more than was minted. -/
theorem firstDeposit_locks_dead_shares (nav amount : Nat) (hAmt : amount > DEAD_INS_SHARES.toNat) :
    let minted := insDepositMintNat 0 nav amount
    let newTotSh := nav + amount
    minted > 0 ∧ minted + DEAD_INS_SHARES.toNat ≤ newTotSh ∧ DEAD_INS_SHARES.toNat ≤ newTotSh - minted := by
  dsimp only [insDepositMintNat]
  simp only [↓reduceIte]
  omega

/-- **THEOREM 2 (`subsequent_deposit_zero_dilution`)**:
    For any subsequent deposit (`totSh > 0`) priced at any `nav = I + F > 0`, floor rounding never favors
    the new LP: `minted * (I + F) ≤ amount * totSh`. `Deposit` refuses an insurance pool while `F > 0`. -/
theorem subsequent_deposit_zero_dilution (totSh ins fronted amount : Nat)
    (hTot : totSh > 0) (hNav : ins + fronted > 0) :
    insDepositMintNat totSh (ins + fronted) amount * (ins + fronted) ≤ amount * totSh := by
  unfold insDepositMintNat
  have h1 : totSh ≠ 0 := by omega
  have h2 : ins + fronted ≠ 0 := by omega
  simp only [h1, h2, ↓reduceIte]
  exact Nat.div_mul_le_self (amount * totSh) (ins + fronted)

/-- **THEOREM 3 (`withdraw_cash_only_le_I_and_liveness`)**:
    For ANY LP burning `burnShares ≤ receiptShares ≤ totSh - DEAD_INS_SHARES`:
    1. The payout does not exceed the cash that is there: `payout ≤ I`.
    2. At least `DEAD_INS_SHARES` shares remain: `totSh - burnShares ≥ DEAD_INS_SHARES`.
    This is arithmetic. That a withdrawal succeeds is `WithdrawLive`. -/
theorem withdraw_cash_only_le_I_and_liveness (burnShares ins totSh : Nat)
    (hLive : burnShares + DEAD_INS_SHARES.toNat ≤ totSh) :
    insWithdrawPayoutNat burnShares ins totSh ≤ ins ∧
    DEAD_INS_SHARES.toNat ≤ totSh - burnShares := by
  unfold insWithdrawPayoutNat
  have hPos : 0 < totSh := by
    have : DEAD_INS_SHARES.toNat = 1_000 := rfl
    omega
  have hNe : totSh ≠ 0 := by omega
  simp only [hNe, ↓reduceIte]
  have hMul : burnShares * ins ≤ totSh * ins := Nat.mul_le_mul_right ins (by omega)
  have hDiv : (burnShares * ins) / totSh ≤ ins := by
    have := Nat.div_le_div_right (c := totSh) hMul
    rwa [Nat.mul_div_cancel_left ins hPos] at this
  exact ⟨hDiv, by omega⟩

/-- **THEOREM 4 (`staying_lp_cash_per_share_non_decreasing`)**:
    When a departing LP burns `b` shares (`0 < b < S`) for cash-only `payout = floor(b * I / S)`,
    the staying LPs' cash-per-share ratio does not decrease:
      `(I - payout) * S ≥ I * (S - b)`. -/
theorem staying_lp_cash_per_share_non_decreasing (b ins totSh : Nat)
    (hLe : b ≤ totSh) (hPos : totSh > 0) :
    (ins - insWithdrawPayoutNat b ins totSh) * totSh ≥ ins * (totSh - b) := by
  unfold insWithdrawPayoutNat
  have hNe : totSh ≠ 0 := by omega
  simp only [hNe, ↓reduceIte]
  have hDm : (b * ins) / totSh * totSh ≤ b * ins := Nat.div_mul_le_self (b * ins) totSh
  have hPayLe : (b * ins) / totSh ≤ ins := by
    have hMul : b * ins ≤ totSh * ins := Nat.mul_le_mul_right ins hLe
    have := Nat.div_le_div_right (c := totSh) hMul
    rwa [Nat.mul_div_cancel_left ins hPos] at this
  have h1 : (ins - (b * ins) / totSh) * totSh + (b * ins) / totSh * totSh = ins * totSh := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hPayLe]
  have h2 : ins * (totSh - b) + b * ins = ins * totSh := by
    rw [Nat.mul_comm b ins, ← Nat.mul_add, Nat.sub_add_cancel hLe]
  omega

end Percolator.InsuranceModule
