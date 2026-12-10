/-
Insurance share pricing, compiled insurance-handler contracts, and directed rounding.
-/
import Percolator.Verify.TypedInsuranceSpecs
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedTradeAndLiqSpecs
import Percolator.Verify.TypedVaultSpecs
import Percolator.Verify.TypedSimpleSpecs
import LeanSVM.Verify.ProRata
import LeanSVM.Verify.SharePool
import LeanSVM.Verify.MathSpecs
import LeanSVM.Verify.TypedMath
import LeanSVM.Verify.TypedStruct
import LeanSVM.Verify.TypedAccounts
import LeanSVM.Verify.TypedCpi

namespace Percolator.Verify.TypedModuleMathAndIns

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs
open InsuranceModule TypedInsuranceSpecs
open SharePool

/-! ### Share pricing -/

/-- Virtual assets and shares stay in the pricing denominator after an LP exits. -/
theorem virtual_offset_share_bounds (amount shares assets assetOffset shareOffset burn : Nat)
    (ha : 0 < assetOffset) (hs : 0 < shareOffset) (hb : burn ≤ shares)
    (hBacking : shares * assetOffset ≤ assets * shareOffset) :
    let A := assets + assetOffset
    let S := shares + shareOffset
    let mint := sharesOf amount S A
    let payout := redemptionOf burn S A
    mint * A ≤ amount * S ∧
    A * (S + mint) ≤ (A + amount) * S ∧
    payout ≤ assets ∧ payout * S ≤ burn * A ∧
    A * (S - burn) ≤ (A - payout) * S ∧
    redemptionOf mint (S + mint) (A + amount) ≤ amount := by
  intro A S mint payout
  have hA : 0 < A := by dsimp [A]; omega
  have hS : 0 < S := by dsimp [S]; omega
  have hBurn : burn ≤ S := by dsimp [S]; omega
  refine ⟨sharesOf_mul_le _ _ _, mint_nav_monotone _ _ _ hS hA, ?_,
    redemptionOf_mul_le _ _ _, burn_nav_monotone _ _ _ hBurn hS,
    SharePool.lp_roundtrip_no_profit _ _ _ hS hA⟩
  apply mulDivNat_le_of_mul_le hS
  calc
    burn * A ≤ shares * A := Nat.mul_le_mul_right _ hb
    _ = assets * shares + shares * assetOffset := by
      rw [show A = assets + assetOffset from rfl, Nat.mul_add, Nat.mul_comm shares assets]
    _ ≤ assets * S := by
      rw [show S = shares + shareOffset from rfl, Nat.mul_add]
      exact Nat.add_le_add_left hBacking _

/-- A donation of any size, including one atom, cannot make an attacker's
    deposit affordable to redeem for more than the deposit and donation combined. -/
theorem virtual_offset_donation_no_profit (amount assets shares assetOffset shareOffset donation : Nat)
    (ha : 0 < assetOffset) (hs : 0 < shareOffset) :
    let A := assets + assetOffset
    let S := shares + shareOffset
    let mint := sharesOf amount S A
    redemptionOf mint (S + mint) (A + amount + donation) ≤ amount + donation := by
  intro A S mint
  have hA : 0 < A := by dsimp [A]; omega
  have hS : 0 < S := by dsimp [S]; omega
  apply mulDivNat_le_of_mul_le (d := S + mint) (by omega)
  change mint * (A + amount + donation) ≤ (amount + donation) * (S + mint)
  have hm := sharesOf_mul_le amount S A
  change mint * A ≤ amount * S at hm
  simp only [Nat.mul_add, Nat.add_mul] at ⊢ hm
  rw [Nat.mul_comm amount mint, Nat.mul_comm donation mint]
  omega

/-- After a one-atom donation to an initially balanced pool, every deposit
    of at least two atoms still mints shares. A zero mint is rejected by deposit. -/
theorem one_atom_donation_preserves_positive_mint (amount effectiveShares : Nat)
    (hAmount : 2 ≤ amount) (hShares : 0 < effectiveShares) :
    1 ≤ sharesOf amount effectiveShares (effectiveShares + 1) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < effectiveShares + 1)).mpr
  have h := Nat.mul_le_mul_right effectiveShares hAmount
  omega

/-- An attacker who seeds an empty virtual-offset pool, donates, and redeems
    after a victim deposit cannot recover more than the attacker's own spend. -/
theorem virtual_offset_seed_donate_victim_no_profit (seed donation victim virtualShares : Nat)
    (hVirtual : 0 < virtualShares) :
    let attacker := seed * virtualShares
    let assets := seed + donation + 1
    let total := attacker + virtualShares
    let mint := sharesOf victim total assets
    redemptionOf attacker (total + mint) (assets + victim) ≤ seed + donation := by
  intro attacker assets total mint
  have ht : 0 < total + mint :=
    Nat.lt_of_lt_of_le hVirtual (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul ht).mpr
  change attacker * (assets + victim) < (seed + donation + 1) * (total + mint)
  change attacker * (assets + victim) < assets * (total + mint)
  have hFloor := (floorMulDiv_exact_sandwich victim total assets (by dsimp [assets]; omega)).2
  change victim * total < (mint + 1) * assets at hFloor
  have hVictim : attacker * victim ≤ victim * total := by
    rw [Nat.mul_comm attacker victim]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hOffset : assets ≤ assets * virtualShares := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left assets hVirtual
  calc
    attacker * (assets + victim) = assets * attacker + attacker * victim := by
      rw [Nat.mul_add, Nat.mul_comm attacker assets]
    _ < assets * attacker + (mint + 1) * assets := Nat.add_lt_add_left (Nat.lt_of_le_of_lt hVictim hFloor) _
    _ ≤ assets * (total + mint) := by
      change assets * attacker + (mint + 1) * assets ≤ assets * (attacker + virtualShares + mint)
      rw [Nat.add_mul mint 1 assets, Nat.one_mul, Nat.mul_add assets (attacker + virtualShares) mint,
        Nat.mul_add assets attacker virtualShares, Nat.mul_comm mint assets]
      omega

theorem first_ins_deposit_locks_donation (donation amount : Nat)
    (h : DEAD_INS_SHARES.toNat < amount) :
    let S := donation + amount
    let mint := insDepositMintNat 0 donation amount
    0 < mint ∧ DEAD_INS_SHARES.toNat ≤ S - mint ∧ redemptionOf mint S S = mint := by
  intro S mint
  change 0 < amount - DEAD_INS_SHARES.toNat ∧
    DEAD_INS_SHARES.toNat ≤ S - (amount - DEAD_INS_SHARES.toNat) ∧
    redemptionOf (amount - DEAD_INS_SHARES.toNat) S S = amount - DEAD_INS_SHARES.toNat
  exact ⟨by omega, by dsimp [S]; omega,
    (SharePool.first_deposit_locks_donation_redemption donation amount _ h).2.1⟩

theorem insurance_burn_preserves_backing (cash fronted total burn : Nat)
    (ht : 0 < total) (hb : burn ≤ total) :
    let payout := redemptionOf burn total cash
    payout ≤ cash ∧ cash * (total - burn) ≤ (cash - payout) * total ∧
    (cash + fronted) * (total - burn) ≤ (cash - payout + fronted) * total ∧
    (0 < fronted → 0 < burn →
      (cash + fronted) * (total - burn) < (cash - payout + fronted) * total) := by
  intro payout
  have hCash : cash * (total - burn) ≤ (cash - payout) * total :=
    burn_nav_monotone burn total cash hb ht
  refine ⟨redemptionOf_le_nav _ _ _ ht hb, hCash, ?_, ?_⟩
  · simp only [Nat.add_mul]
    exact Nat.add_le_add hCash (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  · intro hf hburn
    simp only [Nat.add_mul]
    exact Nat.add_lt_add_of_le_of_lt hCash (Nat.mul_lt_mul_of_pos_left (by omega) hf)

theorem insurance_mint_preserves_backing (cash fronted total amount : Nat)
    (ht : 0 < total) (hn : 0 < cash + fronted) :
    let mint := sharesOf amount total (cash + fronted)
    (cash + fronted) * (total + mint) ≤ (cash + amount + fronted) * total ∧
    cash * (total + mint) ≤ (cash + amount) * total := by
  intro mint
  refine ⟨by simpa [Nat.add_right_comm] using mint_nav_monotone amount total (cash + fronted) ht hn, ?_⟩
  have hm : cash * mint ≤ amount * total := calc
    cash * mint ≤ (cash + fronted) * mint := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    _ = mint * (cash + fronted) := Nat.mul_comm _ _
    _ ≤ amount * total := sharesOf_mul_le _ _ _
  rw [Nat.mul_add, Nat.add_mul]
  exact Nat.add_le_add_left hm _

/-! ### Late-depositor floor across interleaved pool and Core transitions -/

private theorem backing_of_cap (cash fronted bps : Nat)
    (_hb : bps ≤ 10_000) (hc : fronted * 10_000 ≤ (cash + fronted) * bps) :
    (cash + fronted) * (10_000 - bps) ≤ cash * 10_000 := by
  rw [Nat.mul_sub, Nat.add_mul]
  omega

private theorem traceBacking {cash fronted total cap : Nat}
    (hb : cap ≤ 10_000) (ht : 0 < total)
    (hc : fronted * 10_000 ≤ (cash + fronted) * cap)
    {last : Nat × Nat × Nat × Bool}
    (h : InsPoolTrace cap (cash, fronted, total, false) last) :
    0 < last.2.2.1 ∧
    (last.2.2.2 = false → (cash + fronted) * last.2.2.1 ≤ (last.1 + last.2.1) * total) ∧
    ((cash + fronted) * (10_000 - cap)) * last.2.2.1 ≤ (last.1 * 10_000) * total := by
  have cashStep {I S J T : Nat} (hS : 0 < S)
      (hBase : ((cash + fronted) * (10_000 - cap)) * S ≤ (I * 10_000) * total)
      (hStep : I * T ≤ J * S) :
      ((cash + fronted) * (10_000 - cap)) * T ≤ (J * 10_000) * total := by
    apply SharePool.nav_monotone_trans hBase _ hS
    simpa only [Nat.mul_right_comm _ 10_000] using Nat.mul_le_mul_right 10_000 hStep
  induction h with
  | refl =>
    exact ⟨ht, fun _ => Nat.le_refl _, Nat.mul_le_mul_right _ (backing_of_cap _ _ _ hb hc)⟩
  | @step pre post _ step ih =>
    rcases pre with ⟨I, F, S, res⟩
    rcases post with ⟨J, G, T, res'⟩
    obtain ⟨hS, hNav, hCash⟩ := ih
    dsimp only at hS hNav hCash ⊢
    cases step with
    | deposit _ _ _ amount _ hn =>
      have ⟨hN, hC⟩ := insurance_mint_preserves_backing I F S amount hS hn
      exact ⟨Nat.lt_of_lt_of_le hS (Nat.le_add_right _ _),
        fun hR => SharePool.nav_monotone_trans (hNav hR) hN hS, cashStep hS hCash hC⟩
    | donate _ _ _ amount _ =>
      exact ⟨hS, fun hR => Nat.le_trans (hNav hR) (Nat.mul_le_mul_right _ (by omega)),
        cashStep hS hCash (Nat.mul_le_mul_right _ (Nat.le_add_right _ amount))⟩
    | withdraw _ _ _ burn pay _ hLt hP =>
      obtain ⟨_, hC, hN⟩ := withdraw_capped_preserves_both I F S burn pay hS (Nat.le_of_lt hLt) hP
      exact ⟨by omega,
        fun hR => SharePool.nav_monotone_trans (hNav hR) hN hS, cashStep hS hCash hC⟩
    | fronting _ _ _ moved hLe hCap =>
      have hEq : I - moved + (F + moved) = I + F := by omega
      have hFloor := backing_of_cap (I - moved) (F + moved) cap hb (by rwa [hEq])
      refine ⟨hS, fun _ => by rw [hEq]; exact hNav rfl, ?_⟩
      calc
        (cash + fronted) * (10_000 - cap) * S = ((cash + fronted) * S) * (10_000 - cap) := by ac_rfl
        _ ≤ ((I + F) * total) * (10_000 - cap) := Nat.mul_le_mul_right _ (hNav rfl)
        _ = ((I - moved + (F + moved)) * (10_000 - cap)) * total := by rw [hEq]; ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ hFloor
    | repay _ _ _ rep _ hLe =>
      have hEq : I + rep + (F - rep) = I + F := by omega
      exact ⟨hS, fun hR => by rw [hEq]; exact hNav hR,
        cashStep hS hCash (Nat.mul_le_mul_right _ (Nat.le_add_right _ rep))⟩
    | resolveSweep => exact ⟨hS, fun hR => Bool.noConfusion hR, hCash⟩

private theorem lateFloor {cash fronted total finalCash finalTotal : Nat}
    (amount scale retained : Nat) (ht : 0 < total) (hFinal : 0 < finalTotal)
    (hNav : 0 < cash + fronted)
    (h : ((cash + fronted) * retained) * finalTotal ≤ finalCash * (scale * total))
    (hScale : 0 < scale) :
    let mint := sharesOf amount total (cash + fronted)
    (mint * (cash + fronted) * retained) / (scale * total) ≤
      redemptionOf mint finalTotal finalCash ∧
    amount * total < (mint + 1) * (cash + fronted) ∧
    retained * (amount * total) * finalTotal ≤
      scale * (mint * finalCash) * total + retained * (cash + fronted) * finalTotal := by
  intro mint
  have hd := (floorMulDiv_exact_sandwich amount total (cash + fronted) hNav).2
  change amount * total < (mint + 1) * (cash + fronted) at hd
  refine ⟨?_, hd, ?_⟩
  · simpa [redemptionOf, Nat.mul_assoc] using
      SharePool.nav_monotone_implies_redemption_monotone mint (Nat.mul_pos hScale ht) hFinal h
  · calc
      retained * (amount * total) * finalTotal
        ≤ retained * ((mint + 1) * (cash + fronted)) * finalTotal :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_lt hd))
      _ = mint * (((cash + fronted) * retained) * finalTotal) +
          retained * (cash + fronted) * finalTotal := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.add_mul]
          congr 1 <;> ac_rfl
      _ ≤ mint * (finalCash * (scale * total)) + retained * (cash + fronted) * finalTotal :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
      _ = _ := by ac_rfl

/-- The floor prices minted shares at the pre-deposit combined NAV, even after
    subsequent fronting, repayments, cash exits, deposits, and resolution. -/
theorem insModule_late_depositor_unconditional_cash_floor
    {cash fronted total finalCash finalFronted finalTotal cap amount : Nat} {resolved : Bool}
    (hCapBps : cap ≤ 10_000) (hCap : fronted * 10_000 ≤ (cash + fronted) * cap)
    (hTotal : 0 < total) (hNav : 0 < cash + fronted)
    (hTrace : InsPoolTrace cap (cash, fronted, total, false)
      (finalCash, finalFronted, finalTotal, resolved)) :
    let minted := sharesOf amount total (cash + fronted)
    0 < finalTotal ∧
    (resolved = false → (cash + fronted) * finalTotal ≤ (finalCash + finalFronted) * total) ∧
    (minted * (cash + fronted) * (10_000 - cap)) / (10_000 * total) ≤
      redemptionOf minted finalTotal finalCash ∧
    amount * total < (minted + 1) * (cash + fronted) ∧
    (10_000 - cap) * (amount * total) * finalTotal ≤
      10_000 * (minted * finalCash) * total + (10_000 - cap) * (cash + fronted) * finalTotal := by
  obtain ⟨hp, hn, hf⟩ := traceBacking hCapBps hTotal hCap hTrace
  exact ⟨hp, hn, lateFloor amount _ _ hTotal hp hNav (by simpa [Nat.mul_assoc] using hf) (by decide)⟩

theorem insModule_late_depositor_ins5000_floor
    {cash fronted total finalCash finalFronted finalTotal cap amount : Nat} {resolved : Bool}
    (hCapBps : cap ≤ 5000) (hCap : fronted * 10_000 ≤ (cash + fronted) * cap)
    (hTotal : 0 < total) (hNav : 0 < cash + fronted)
    (hTrace : InsPoolTrace cap (cash, fronted, total, false)
      (finalCash, finalFronted, finalTotal, resolved)) :
    let minted := sharesOf amount total (cash + fronted)
    0 < finalTotal ∧
    (minted * (cash + fronted)) / (2 * total) ≤ redemptionOf minted finalTotal finalCash ∧
    (amount * total) * finalTotal ≤ 2 * (minted * finalCash) * total + (cash + fronted) * finalTotal := by
  have hb : cap ≤ 10_000 := by omega
  obtain ⟨hp, _, hf⟩ := traceBacking hb hTotal hCap hTrace
  have hmul := Nat.mul_le_mul_right finalTotal
    (Nat.mul_le_mul_left (cash + fronted) (show 5000 ≤ 10_000 - cap by omega))
  have hhalf : (cash + fronted) * finalTotal ≤ finalCash * (2 * total) := by
    apply Nat.le_of_mul_le_mul_right (c := 5000)
    · calc
        (cash + fronted) * finalTotal * 5000 = (cash + fronted) * 5000 * finalTotal := by ac_rfl
        _ ≤ (cash + fronted) * (10_000 - cap) * finalTotal := hmul
        _ ≤ finalCash * 10_000 * total := hf
        _ = finalCash * (2 * total) * 5000 := by
          rw [show (10_000 : Nat) = 2 * 5000 by decide]
          ac_rfl
    · decide
  obtain ⟨hPayout, _, hTrunc⟩ := lateFloor amount 2 1 hTotal hp hNav
    (by simpa only [Nat.mul_one] using hhalf) (by decide)
  exact ⟨hp, by simpa only [Nat.mul_one] using hPayout, by simpa only [Nat.one_mul] using hTrunc⟩

/-! ### Core `Op 8/9/24/25` discharge `MktInsStepLaw` (Issue #55 #2)

`CombinedInsStep.coreMktStep` takes the per-account law `MktInsStepLaw` as a hypothesis for a Core
transition of the pool's market. For the four Core vault handlers that move a market bucket the law is a theorem
about the committed account database of the Agave transaction. The `handle*_gen` specs of `TypedVaultSpecs` give
the exact committed `Market` record of the rewritten market (`b.key 1`), the committed DEX and SPL token
accounts, and owner/data preservation of every other key:

* `Op 8 DepositInsurance`: `I' = I + amount` in `Nat` (Core's checked add), `F' = F`, status unchanged and
  active or winding down. This is the law's no-withdrawal arm (`I ≤ I'`, `F' ≤ F`).
* `Op 9 WithdrawInsurance`: `I' + amount = I`, `F' = F`, status unchanged, signed by the nonzero
  `insuranceAuth`. This is the law's withdrawal arm.
* `Op 24 DepositBuffer` / `Op 25 WithdrawBuffer`: only `buffer` moves, so `I`, `F` and status are unchanged.

Every other key satisfies the law too: the DEX and the token accounts are not market-sized, and untouched keys keep
owner and data.

`ResolveMarket` with open PnL (`handleResolveMarket_spec`) also satisfies the law at the resolved market: status
`WINDDOWN → RESOLVED`, `F' = 0`, `I` unchanged. The repayment and fronting kernels satisfy it at record level under
their exact side conditions: `creditMarketFromLoser` (`F' = F - r`, `I' = I + r`) needs `I + r` not to wrap, and
`realizeFrontedPnl` (`I' = I - x`, `F' = F + x`) needs an unresolved market, `x ≤ I`, no wrap of `F + x` and the
post-fronting cap `F' * BPS_DEN ≤ (I' + F') * maxFrontBps`.

These record lemmas take no handler run: they state the side conditions, not a discharge.

**Still external.** These writers have no committed-database spec of the market `(I, F, status)` transition yet,
so for them `MktInsStepLaw` stays a hypothesis of `CombinedInsStep.coreMktStep`:

* `settleAndRefreshLeg` (fronting via `realizeWinnerPnl`, repayment and write-off via `settleFirewallLoss` /
  `writeOffShortfall`, wind-down `set_status`) in Op 10 `RefreshLeg`, Op 11 `Trade` (`tradeCore`),
  Op 12 `Liquidate`, Op 13 `ClearDeadLeg` and Op 23 `TradeWithMatcher`.
* The wind-down `set_status` of Op 12 and Op 14 `StartWindDown`.
* `sweepResolvedDust` (zeroes `I` only when `insuranceAuth = 0`) in the zero-PnL branch of Op 16 `ResolveMarket`
  and in Op 17 `ClaimResolved`.
* Op 2 `CreateMarket`. -/

section CoreMktInsLaw

open Percolator.Verify.TypedVaultSpecs Percolator.Core.VaultOps
open Percolator.Verify.TypedSimpleSpecs (handleResolveMarket_spec)
open Percolator.Core.SimpleOps (handleResolveMarket)
open Percolator.Core.Kernels.Specs (minU minU_toNat)

/-- Every account key present before and after a transition satisfies `MktInsStepLaw`. -/
def CoreMktInsStep (progId : Pubkey) (signers : List Pubkey) (c c' : Chain) : Prop :=
  ∀ k m1 m2, c.accts k = some m1 → c'.accts k = some m2 → MktInsStepLaw progId signers m1 m2

/-- The market a Core vault handler rewrote is live before and after, and moves by `P`. -/
def CoreMktTouched (progId : Pubkey) (c c' : Chain) (P : ChainAcct → ChainAcct → Prop) : Prop :=
  ∃ k m1 m2, c.accts k = some m1 ∧ c'.accts k = some m2 ∧ isLiveMktAcct progId m1 ∧
    isLiveMktAcct progId m2 ∧ P m1 m2

private theorem law_mono {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (hS : acctMktStatus m2 = acctMktStatus m1)
    (hF : (acctMktInsFronted m2).toNat ≤ (acctMktInsFronted m1).toNat)
    (hI : (acctMktInsurance m1).toNat ≤ (acctMktInsurance m2).toNat)
    (hSum : (acctMktInsurance m1).toNat + (acctMktInsFronted m1).toNat ≤
      (acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) : MktInsStepLaw pid sg m1 m2 := by
  intro _ _
  dsimp only
  rw [hS]
  refine ⟨id, fun h1 h2 => ?_, Or.inr ⟨fun _ => ⟨hSum, Or.inl ⟨hI, hF⟩⟩, fun _ _ => hI⟩⟩
  have := h2.resolve_left (not_not_intro h1)
  omega

private theorem law_keep {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (hS : acctMktStatus m2 = acctMktStatus m1) (hF : acctMktInsFronted m2 = acctMktInsFronted m1)
    (hI : (acctMktInsurance m1).toNat ≤ (acctMktInsurance m2).toNat) : MktInsStepLaw pid sg m1 m2 :=
  law_mono hS (Nat.le_of_eq (congrArg _ hF)) hI (by
    rw [hF]
    omega)

private theorem law_front {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (hS : acctMktStatus m2 = acctMktStatus m1) (hNR : acctMktStatus m1 ≠ STATUS_RESOLVED)
    (hSum : (acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat =
      (acctMktInsurance m1).toNat + (acctMktInsFronted m1).toNat)
    (hCap : (acctMktInsFronted m2).toNat * BPS_DEN.toNat ≤
      ((acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) * (acctMktMaxFrontBps m1).toNat) :
    MktInsStepLaw pid sg m1 m2 := by
  intro _ _
  dsimp only
  rw [hS]
  exact ⟨fun h => absurd h hNR, fun h => absurd h hNR,
    Or.inr ⟨fun _ => ⟨Nat.le_of_eq hSum.symm, Or.inr ⟨hSum, hCap⟩⟩, fun h => absurd h hNR⟩⟩

private theorem law_auth {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (hS : acctMktStatus m2 = acctMktStatus m1) (hF : acctMktInsFronted m2 = acctMktInsFronted m1)
    (hI : (acctMktInsurance m2).toNat ≤ (acctMktInsurance m1).toNat)
    (hA : acctMktInsuranceAuth m1 ≠ Pubkey.zero) (hSg : acctMktInsuranceAuth m1 ∈ sg) :
    MktInsStepLaw pid sg m1 m2 := by
  intro _ _
  dsimp only
  rw [hS, hF]
  exact ⟨id, fun h1 h2 => h2.resolve_left (not_not_intro h1), Or.inl ⟨hA, hSg, rfl, hI⟩⟩

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- The law at every key, given it at the rewritten market (`b.key 1`): the DEX (`b.key 0`) and the token
accounts are not market-sized, and every other key keeps owner and data. -/
private theorem law_all {b : TxSlotBundle c metas signers ix pid 7} {src dst mint : Fin 7} {amount : UInt64}
    {du : Dex → Dex} {au : Market → Market} {post : SvmState}
    (Pre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (P : PostGen (svm_codec Market) b src dst mint amount du au post)
    (hMkt : ∀ m2, (commitTx c metas signers post).accts (b.key 1) = some m2 →
      MktInsStepLaw pid signers (b.acct 1) m2) :
    CoreMktInsStep pid signers c (commitTx c metas signers post) := by
  intro k m1 m2 h1 h2
  by_cases k1 : k = b.key 1
  · subst k1
    obtain rfl := Option.some.inj (Pre.stPresent.symm.trans h1)
    exact hMkt m2 h2
  by_cases k0 : k = b.key 0
  · subst k0
    obtain rfl := Option.some.inj (Pre.dexPresent.symm.trans h1)
    exact fun hL _ => absurd (hL.2.1.symm.trans Pre.dexSize) (by decide)
  by_cases ks : k = b.key src
  · subst ks
    obtain ⟨a, ha, -, hsz, -⟩ := P.srcCommit
    obtain rfl := Option.some.inj (ha.symm.trans h2)
    exact fun _ hL => absurd (hL.2.1.symm.trans hsz) (by decide)
  by_cases kd : k = b.key dst
  · subst kd
    obtain ⟨a, ha, -, hsz, -⟩ := P.dstCommit
    obtain rfl := Option.some.inj (ha.symm.trans h2)
    exact fun _ hL => absurd (hL.2.1.symm.trans hsz) (by decide)
  obtain ⟨a, ha, -, hD⟩ := P.others k m1 k0 k1 ks kd h1
  obtain rfl := Option.some.inj (ha.symm.trans h2)
  exact law_keep (by simp only [acctMktStatus, hD]) (by simp only [acctMktInsFronted, hD])
    (by simp only [acctMktInsurance, hD, Nat.le_refl])

/-- A Core vault handler whose market update `au` keeps the magic and satisfies `Q` on the committed record,
where `Q` implies the law, discharges `MktInsStepLaw` at every key and exhibits the live touched market. -/
private theorem law_inst {b : TxSlotBundle c metas signers ix pid 7} {src dst mint : Fin 7} {amount : UInt64}
    {du : Dex → Dex} {au : Market → Market} {post : SvmState} {Q : ChainAcct → ChainAcct → Prop}
    (Pre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (P : PostGen (svm_codec Market) b src dst mint amount du au post) (hMag : ∀ m, (au m).magic = m.magic)
    (hQ : ∀ a, Market.readBytes a.data = au (Market.readBytes (b.acct 1).data) → Q (b.acct 1) a)
    (hLaw : ∀ m1 m2, Q m1 m2 → MktInsStepLaw pid signers m1 m2) :
    CoreMktInsStep pid signers c (commitTx c metas signers post) ∧
      CoreMktTouched pid c (commitTx c metas signers post) Q := by
  obtain ⟨a, ha, hO, hS, hR⟩ := P.stateCommit
  have hQa := hQ a hR
  refine ⟨law_all Pre P fun m2 h2 => ?_, b.key 1, b.acct 1, a, Pre.stPresent, ha,
    ⟨Pre.stOwner, Pre.stSize, Pre.stMagic⟩, ⟨hO.trans Pre.stOwner, hS.trans Pre.stSize, ?_⟩, hQa⟩
  · obtain rfl := Option.some.inj (ha.symm.trans h2)
    exact hLaw _ _ hQa
  · exact ((congrArg Market.magic hR).trans (hMag _)).trans Pre.stMagic

/-- **Core `Op 8 DepositInsurance` satisfies `MktInsStepLaw` at every key.** The deposited market is live
before and after, not resolved, and moves by `I' = I + amount` (no wrap), `F' = F`, same status. -/
theorem core_depositInsurance_mktInsStepLaw (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    CoreMktInsStep pid signers c (commitTx c metas signers post) ∧
      CoreMktTouched pid c (commitTx c metas signers post) fun m1 m2 =>
        0 < (byteArrayReadU64 ix 1).toNat ∧ acctMktStatus m1 ≠ STATUS_RESOLVED ∧
        (acctMktInsurance m2).toNat = (acctMktInsurance m1).toNat + (byteArrayReadU64 ix 1).toNat ∧
        acctMktInsFronted m2 = acctMktInsFronted m1 ∧ acctMktStatus m2 = acctMktStatus m1 := by
  obtain ⟨b, -, hPos, -, hSt, -, Pre, P, hNW⟩ := handleDepositInsurance_gen_noWrap hB hPol h
  have hRd : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := Pre.stRead
  rw [← hRd] at hSt
  refine law_inst Pre P (fun _ => rfl) (fun a hR => ?_) fun _ _ q =>
    law_keep q.2.2.2.2 q.2.2.2.1 (by omega)
  have hR : Market.readBytes a.data = _ := hR
  refine ⟨UInt64.lt_iff_toNat_lt.mp hPos, fun e => ?_, ?_, congrArg Market.insFronted hR,
    congrArg Market.status hR⟩
  · rcases hSt with h' | h'
    · exact absurd (h'.symm.trans e) (by decide)
    · exact absurd (h'.symm.trans e) (by decide)
  · rw [show acctMktInsurance a = _ from congrArg Market.insurance hR]
    exact u64_add_toNat_noWrap hNW

/-- **Core `Op 9 WithdrawInsurance` satisfies `MktInsStepLaw` at every key, through the law's withdrawal arm.**
The market's nonzero `insuranceAuth` signed, and the market moves by `I' + amount = I`, `F' = F`, same status. -/
theorem core_withdrawInsurance_mktInsStepLaw (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    CoreMktInsStep pid signers c (commitTx c metas signers post) ∧
      CoreMktTouched pid c (commitTx c metas signers post) fun m1 m2 =>
        acctMktInsuranceAuth m1 ≠ Pubkey.zero ∧ acctMktInsuranceAuth m1 ∈ signers ∧
        0 < (byteArrayReadU64 ix 1).toNat ∧
        (acctMktInsurance m2).toNat + (byteArrayReadU64 ix 1).toNat = (acctMktInsurance m1).toNat ∧
        acctMktInsFronted m2 = acctMktInsFronted m1 ∧ acctMktStatus m2 = acctMktStatus m1 := by
  obtain ⟨b, auth, -, hNz, hAu, hPos, hLe, -, -, Pre, P⟩ := handleWithdrawInsurance_gen hB hPol h
  have hRd : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := Pre.stRead
  refine law_inst Pre P (fun _ => rfl) (fun a hR => ?_) fun _ _ q =>
    law_auth q.2.2.2.2.2 q.2.2.2.2.1 (by omega) q.1 q.2.1
  have hR : Market.readBytes a.data = _ := hR
  have hLe' := UInt64.le_iff_toNat_le.mp hLe
  rw [← hRd] at hNz hAu hLe'
  refine ⟨hNz, (show acctMktInsuranceAuth (b.acct 1) = b.key 2 from hAu) ▸ auth.signer,
    UInt64.lt_iff_toNat_lt.mp hPos, ?_, congrArg Market.insFronted hR, congrArg Market.status hR⟩
  rw [show acctMktInsurance a = _ from congrArg Market.insurance hR,
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLe')]
  exact Nat.sub_add_cancel hLe'

/-- **Core `Op 24 DepositBuffer` satisfies `MktInsStepLaw` at every key:** only `buffer` moves (by the positive
deposit), so the touched market keeps `I`, `F` and status. -/
theorem core_depositBuffer_mktInsStepLaw (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    CoreMktInsStep pid signers c (commitTx c metas signers post) ∧
      CoreMktTouched pid c (commitTx c metas signers post) fun m1 m2 =>
        acctMktInsurance m2 = acctMktInsurance m1 ∧ acctMktInsFronted m2 = acctMktInsFronted m1 ∧
        acctMktStatus m2 = acctMktStatus m1 ∧ 0 < (byteArrayReadU64 ix 1).toNat ∧
        (Market.readBytes m2.data).buffer = (Market.readBytes m1.data).buffer + byteArrayReadU64 ix 1 := by
  obtain ⟨b, -, hPos, -, -, -, Pre, P⟩ := handleDepositBuffer_gen hB hPol h
  refine law_inst Pre P (fun _ => rfl) (fun a hR => ?_) fun _ _ q =>
    law_keep q.2.2.1 q.2.1 (Nat.le_of_eq (congrArg _ q.1.symm))
  have hR : Market.readBytes a.data = _ := hR
  exact ⟨congrArg Market.insurance hR, congrArg Market.insFronted hR, congrArg Market.status hR,
    UInt64.lt_iff_toNat_lt.mp hPos, congrArg Market.buffer hR⟩

/-- **Core `Op 25 WithdrawBuffer` satisfies `MktInsStepLaw` at every key:** only `buffer` moves (down by the
positive, funded amount), so the touched market keeps `I`, `F` and status. -/
theorem core_withdrawBuffer_mktInsStepLaw (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) {post : SvmState}
    (h : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    CoreMktInsStep pid signers c (commitTx c metas signers post) ∧
      CoreMktTouched pid c (commitTx c metas signers post) fun m1 m2 =>
        acctMktInsurance m2 = acctMktInsurance m1 ∧ acctMktInsFronted m2 = acctMktInsFronted m1 ∧
        acctMktStatus m2 = acctMktStatus m1 ∧ 0 < (byteArrayReadU64 ix 1).toNat ∧
        (Market.readBytes m2.data).buffer.toNat + (byteArrayReadU64 ix 1).toNat =
          (Market.readBytes m1.data).buffer.toNat := by
  obtain ⟨b, -, -, -, -, hPos, hLe, -, -, Pre, P⟩ := handleWithdrawBuffer_gen hB hPol h
  have hRd : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := Pre.stRead
  refine law_inst Pre P (fun _ => rfl) (fun a hR => ?_) fun _ _ q =>
    law_keep q.2.2.1 q.2.1 (Nat.le_of_eq (congrArg _ q.1.symm))
  have hR : Market.readBytes a.data = _ := hR
  have hLe' := UInt64.le_iff_toNat_le.mp hLe
  rw [← hRd] at hLe'
  refine ⟨congrArg Market.insurance hR, congrArg Market.insFronted hR, congrArg Market.status hR,
    UInt64.lt_iff_toNat_lt.mp hPos, ?_⟩
  rw [congrArg Market.buffer hR, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLe')]
  exact Nat.sub_add_cancel hLe'

/-- **Repayment (`creditMarketFromLoser`), record level.** A committed market whose record is the kernel's exact
update (`creditMarketFromLoser_spec`: `F' = F - r`, `I' = I + r`, `r = min capDeb F`) satisfies `MktInsStepLaw`
whenever `I + r` does not wrap (Core's checked `Market.add_insurance`). -/
theorem mktInsStepLaw_of_repayRecord {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    {capDeb : UInt64}
    (hR : Market.readBytes m2.data = { Market.readBytes m1.data with
      insFronted := (Market.readBytes m1.data).insFronted - minU capDeb (Market.readBytes m1.data).insFronted,
      insurance := (Market.readBytes m1.data).insurance + minU capDeb (Market.readBytes m1.data).insFronted,
      cumRepaid := (Market.readBytes m1.data).cumRepaid + minU capDeb (Market.readBytes m1.data).insFronted,
      realizedPool := (Market.readBytes m1.data).realizedPool +
        (capDeb - minU capDeb (Market.readBytes m1.data).insFronted) })
    (hNW : (acctMktInsurance m1).toNat + (minU capDeb (acctMktInsFronted m1)).toNat < 2 ^ 64) :
    MktInsStepLaw pid sg m1 m2 := by
  have hr := minU_toNat capDeb (acctMktInsFronted m1)
  have hLe : minU capDeb (acctMktInsFronted m1) ≤ acctMktInsFronted m1 :=
    UInt64.le_iff_toNat_le.mpr (by omega)
  have hI : (acctMktInsurance m2).toNat = (acctMktInsurance m1).toNat + (minU capDeb (acctMktInsFronted m1)).toNat :=
    (congrArg UInt64.toNat (congrArg Market.insurance hR)).trans (u64_add_toNat_noWrap hNW)
  have hF : (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat - (minU capDeb (acctMktInsFronted m1)).toNat :=
    (congrArg UInt64.toNat (congrArg Market.insFronted hR)).trans (UInt64.toNat_sub_of_le _ _ hLe)
  exact law_mono (congrArg Market.status hR) (by omega) (by omega) (by omega)

/-- **Fronting (`realizeFrontedPnl`), record level.** A committed market whose record is the kernel's exact
update (`realizeFrontedPnl_spec`: `I' = I - x`, `F' = F + x`) satisfies `MktInsStepLaw` when the market is not
resolved, `x ≤ I`, `F + x` does not wrap, and the post-fronting cap `F' * BPS_DEN ≤ (I' + F') * maxFrontBps`
holds: these are exactly the obligations the callers' `availIns` computation must discharge. -/
theorem mktInsStepLaw_of_frontRecord {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    {posPnl rPool : UInt64}
    (hR : Market.readBytes m2.data = { Market.readBytes m1.data with
      realizedPool := (Market.readBytes m1.data).realizedPool - minU posPnl rPool,
      insurance := (Market.readBytes m1.data).insurance - (posPnl - minU posPnl rPool),
      insFronted := (Market.readBytes m1.data).insFronted + (posPnl - minU posPnl rPool),
      cumFronted := (Market.readBytes m1.data).cumFronted + (posPnl - minU posPnl rPool),
      totalPosPnl := (Market.readBytes m1.data).totalPosPnl - posPnl })
    (hNR : acctMktStatus m1 ≠ STATUS_RESOLVED)
    (hLe : (posPnl - minU posPnl rPool).toNat ≤ (acctMktInsurance m1).toNat)
    (hNW : (acctMktInsFronted m1).toNat + (posPnl - minU posPnl rPool).toNat < 2 ^ 64)
    (hCap : (acctMktInsFronted m2).toNat * BPS_DEN.toNat ≤
      ((acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) * (acctMktMaxFrontBps m1).toNat) :
    MktInsStepLaw pid sg m1 m2 := by
  have hI : (acctMktInsurance m2).toNat = (acctMktInsurance m1).toNat - (posPnl - minU posPnl rPool).toNat :=
    (congrArg UInt64.toNat (congrArg Market.insurance hR)).trans
      (UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLe))
  have hF : (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat + (posPnl - minU posPnl rPool).toNat :=
    (congrArg UInt64.toNat (congrArg Market.insFronted hR)).trans (u64_add_toNat_noWrap hNW)
  exact law_front (congrArg Market.status hR) hNR (by omega) hCap

/-- **Core `ResolveMarket` with open PnL satisfies `MktInsStepLaw` at the resolved market.** The market was
winding down. With `totalPosPnl ≠ 0` the committed market is resolved with `insFronted = 0` and unchanged
`insurance` (the zero-PnL branch runs `sweepResolvedDust` and is not covered here). -/
theorem core_resolveMarket_mktInsStepLaw {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ k m1, c.accts k = some m1 ∧ acctMktStatus m1 = STATUS_WINDDOWN ∧
      ((Market.readBytes m1.data).totalPosPnl ≠ 0 → ∃ m2, (commitTx c metas signers t).accts k = some m2 ∧
        acctMktStatus m2 = STATUS_RESOLVED ∧ acctMktInsFronted m2 = 0 ∧
        acctMktInsurance m2 = acctMktInsurance m1 ∧ MktInsStepLaw p signers m1 m2) := by
  obtain ⟨b, _, m, _, hm, _, hSt, _, _, _, _, _, hRes⟩ := handleResolveMarket_spec bounds run
  refine ⟨b.mktKey, m, hm, hSt, fun hP => ?_⟩
  obtain ⟨-, m', -, hm', -, hR⟩ := hRes hP
  have hS2 : acctMktStatus m' = STATUS_RESOLVED := congrArg Market.status hR
  have hF2 : acctMktInsFronted m' = 0 := congrArg Market.insFronted hR
  have hI2 : acctMktInsurance m' = acctMktInsurance m := congrArg Market.insurance hR
  refine ⟨m', hm', hS2, hF2, hI2, fun _ _ => ?_⟩
  dsimp only
  rw [hS2, hF2, hI2]
  exact ⟨fun _ => rfl, fun _ _ => rfl, Or.inr ⟨fun h => absurd rfl h, fun _ _ => Nat.le_refl _⟩⟩

/-- A discharged Core transition is a `CombinedInsStep.coreMktStep` of every live market the pool guards
(`insuranceAuth = poolKey`, pool key not a transaction signer), so it refines to a pool trace. -/
theorem coreMktInsStep_combinedInsStep {poolKey : Pubkey} {c' : Chain} {k : Pubkey} {m1 m2 : ChainAcct}
    {S : Nat} (hStep : CoreMktInsStep pid signers c c') (h1 : c.accts k = some m1) (h2 : c'.accts k = some m2)
    (hL1 : isLiveMktAcct pid m1) (hL2 : isLiveMktAcct pid m2) (hAuth : acctMktInsuranceAuth m1 = poolKey)
    (hPoolNZ : poolKey ≠ Pubkey.zero) (hNoSig : poolKey ∉ signers) :
    CombinedInsStep pid poolKey (acctMktMaxFrontBps m1).toNat
      ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S, decide (acctMktStatus m1 = STATUS_RESOLVED))
      ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S, decide (acctMktStatus m2 = STATUS_RESOLVED)) :=
  .coreMktStep (hStep k m1 m2 h1 h2) hL1 hL2 hAuth hPoolNZ hNoSig rfl

end CoreMktInsLaw

/-! ### Compiled initialization -/

svm_struct InsPoolHeader where
  magic : u32 @ 0
  bump : u8 @ 4
  poolKind : u8 @ 5
  cooldownSlots : u64 @ 8
  totalShares : u64 @ 16
  percProg : pubkey @ 24
  dex : pubkey @ 56
  market : pubkey @ 88
  quoteMint : pubkey @ 120
  withdrawDelaySlots : u64 @ 152
  marketId : u64 @ 160

/-- The source key lies outside the initialized pool's data region. -/
def InitKeySpan (base src : Ptr) : Prop :=
  SpanValid src 32 ∧ spansDisjoint base InsPoolHeader.size src 32

private theorem InitKeySpan.field {base src off : Ptr} (hs : InitKeySpan base src)
    (hv : SpanValid base InsPoolHeader.size) (hf : off.toNat + 32 ≤ InsPoolHeader.size.toNat) :
    spansDisjoint (base + off) 32 src 32 :=
  spansDisjoint_sub_left hv hf hs.2

private theorem initKey_after_write {base src off width : Ptr} {s s' : SvmState}
    (hs : InitKeySpan base src) (hv : SpanValid base InsPoolHeader.size)
    (hf : off.toNat + width.toNat ≤ InsPoolHeader.size.toNat)
    (hw : StructMemWrites base [⟨off, width⟩] s s') :
    readPubkey s' src = readPubkey s src :=
  readPubkey_eq_of_structWrites_disj hs.1 hv
    (by intro f hfMem; simp only [List.mem_singleton] at hfMem; subst f; exact hf)
    (spansDisjoint_symm hs.2) hw

private theorem initKey_after_zero {base src : Ptr} {s s' : SvmState}
    (hs : InitKeySpan base src) (hv : SpanValid base InsPoolHeader.size)
    (h : CPI.zeroWords base 0 (InsPoolOff.size >>> 3) s = .ok () s') :
    readPubkey s' src = readPubkey s src := by
  have hUnch : AccMemUnchanged s s' src 32 := by
    intro x hx
    have hw := WritesWithin.zeroWords base 0 (InsPoolOff.size >>> 3)
      (by rw [u64_add_0]; exact Nat.le_of_lt hv.2) (by decide) s () s' h
    symm
    apply hw
    rw [u64_add_0]
    intro hIn
    change inSpan base InsPoolHeader.size x at hIn
    rcases hs.2 with hLeft | hRight <;>
      unfold inSpan inSpanNat at * <;> omega
  simpa only [u64_add_0] using readPubkey_eq_of_accUnch hUnch hs.1 (off := 0) (by decide)

/-- The only external effects before initialization are the three System
    Program calls. The caller supplies the frame for their source keys. -/
def initSystemCalls (pool payer mkt sysProg : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) (bump : UInt8) (delay rent balance : UInt64) (kind : UInt8) : SolanaM Unit := do
  if balance < rent then
    CPI.systemTransfer sysProg payer pool (rent - balance)
  systemAllocateInsPoolSigned sysProg pool InsPoolOff.size (AccountView.keyPtr mkt) (ix.ptr + 2) delay bump
    (poolTag kind)
  systemAssignInsPoolSigned sysProg pool progId (AccountView.keyPtr mkt) (ix.ptr + 2) delay bump
    (poolTag kind)

private theorem initSystemCalls_split {s s' : SvmState} {cond : Prop} [Decidable cond]
    {a b c d : SolanaM Unit}
    (h : (if cond then (do a; b; c; d) else (do b; c; d)) s = .ok () s') :
    ∃ sm, (if cond then (do a; b; c) else (do b; c)) s = .ok () sm ∧ d sm = .ok () s' := by
  by_cases hc : cond
  · simp only [ite_eq_left hc] at h ⊢
    obtain ⟨_, s1, ha, h⟩ := (do_bind_ok_iff ..).mp h
    obtain ⟨_, s2, hb, h⟩ := (do_bind_ok_iff ..).mp h
    obtain ⟨_, s3, hc, hd⟩ := (do_bind_ok_iff ..).mp h
    exact ⟨s3, (do_bind_ok_iff ..).mpr ⟨(), s1, ha, (do_bind_ok_iff ..).mpr ⟨(), s2, hb, hc⟩⟩, hd⟩
  · simp only [ite_eq_right hc] at h ⊢
    obtain ⟨_, s1, hb, h⟩ := (do_bind_ok_iff ..).mp h
    obtain ⟨_, s2, hc, hd⟩ := (do_bind_ok_iff ..).mp h
    exact ⟨s2, (do_bind_ok_iff ..).mpr ⟨(), s1, hb, hc⟩, hd⟩

local macro "skip_pure " h:ident " using " proof:term : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := (do_bind_pure_ok_iff $proof _ _ _ _).mp $h)

/-- Successful initialization pins all four keys, records the instruction's
    bump and cooldown with zero outstanding shares, and binds the market's
    pre-state `marketId` (Issue #54 #5). The System CPI frame is required only
    for the four source key ranges. -/
theorem insModule_init_pins_authorities
    {input : Ptr} {s s' : SvmState} {pool payer mkt dex mint perc sys : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : parseStrict7 input PErr.aliasedAccounts s =
      .ok (pool, payer, mkt, dex, mint, perc, sys, ix, progId) s)
    (hRun : handleInitPool input s = .ok () s')
    (hPool : SpanValid (AccountView.dataPtr pool) InsPoolHeader.size)
    (hKeys : ∀ a ∈ [perc, dex, mkt, mint],
      InitKeySpan (AccountView.dataPtr pool) (AccountView.keyPtr a))
    (hSystem : ∀ sm, initSystemCalls pool payer mkt sys ix progId
      (s.readU8 (ix.ptr + 1)) (if ix.len ≥ 26 then s.readU64 (ix.ptr + 18) else 0)
      (s.readU64 (ix.ptr + 10))
      (s.readU64 (pool + ABI.accLamportsOffset)) (if ix.len ≥ 27 then s.readU8 (ix.ptr + 26) else 0) s = .ok () sm →
      ∀ a ∈ [perc, dex, mkt, mint],
        readPubkey sm (AccountView.keyPtr a) = readPubkey s (AccountView.keyPtr a)) :
    InsPoolHeader.read s' (AccountView.dataPtr pool) =
      ⟨MAGIC_INS_POOL, s.readU8 (ix.ptr + 1), (if ix.len ≥ 27 then s.readU8 (ix.ptr + 26) else 0),
        s.readU64 (ix.ptr + 2), 0,
        readPubkey s (AccountView.keyPtr perc), readPubkey s (AccountView.keyPtr dex),
        readPubkey s (AccountView.keyPtr mkt), readPubkey s (AccountView.keyPtr mint),
        if ix.len ≥ 26 then s.readU64 (ix.ptr + 18) else 0,
        s.readU64 (AccountView.dataPtr mkt + MktOff.marketId)⟩ := by
  unfold handleInitPool at hRun
  obtain ⟨_, _, hp, h⟩ := (do_bind_ok_iff ..).mp hRun
  rw [hParse] at hp
  cases hp
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.isSigner _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.isWritable _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.isWritable _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.checkSystemProg _)
  skip_pure h using (PureM.isSigner _)
  skip_pure h using (PureM.require _ _)
  obtain ⟨_, _, hb, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff ..).mp hb
  obtain ⟨_, _, hc, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp hc
  obtain ⟨_, _, hr, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp hr
  replace h := peel_optLoad h
  replace h := peel_optLoadU8 h
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.pubkeyEq _ _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.dataLen _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.pubkeyEq _ _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.dataLen _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.loadU32 _ _)
  skip_pure h using (PureM.require _ _)
  obtain ⟨_, _, hId, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp hId
  skip_pure h using (PureM.pubkeyEq _ _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.pubkeyEq _ _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.pubkeyEq _ _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.dataLen _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.loadU32 _ _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.pubkeyEq _ _)
  skip_pure h using (PureM.require _ _)
  obtain ⟨_, _, hb, h⟩ := (do_bind_ok_iff ..).mp h
  change rawLoadU64 (pool + ABI.accLamportsOffset) _ = .ok _ _ at hb
  obtain ⟨rfl, rfl⟩ := (rawLoadU64_ok_iff ..).mp hb
  obtain ⟨sm, hSys, h⟩ := initSystemCalls_split h
  obtain ⟨_, _, hZero, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨_, _, hMagic, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨_, _, hBump, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨_, _, hKind, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨_, _, hCd, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨_, _, hTotal, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨_, _, hDelay, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨_, _, hMid, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨_, _, hPerc, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨_, _, hDex, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨_, _, hMarket, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨_, sWritten, hMint, h⟩ := (do_bind_ok_iff ..).mp h
  unfold log64 sysLog64 at h
  cases h
  have hp := hKeys perc (by simp)
  have hd := hKeys dex (by simp)
  have hm := hKeys mkt (by simp)
  have hq := hKeys mint (by simp)
  obtain ⟨rMagic, wMagic⟩ := InsPoolHeader.read_after_set_magic _ _ _ _ hPool hMagic
  obtain ⟨rBump, wBump⟩ := InsPoolHeader.read_after_set_bump _ _ _ _ hPool hBump
  obtain ⟨rKind, wKind⟩ := InsPoolHeader.read_after_set_poolKind _ _ _ _ hPool hKind
  obtain ⟨rCd, wCd⟩ := InsPoolHeader.read_after_set_cooldownSlots _ _ _ _ hPool hCd
  obtain ⟨rTotal, wTotal⟩ := InsPoolHeader.read_after_set_totalShares _ _ _ _ hPool hTotal
  obtain ⟨rDelay, wDelay⟩ := InsPoolHeader.read_after_set_withdrawDelaySlots _ _ _ _ hPool hDelay
  obtain ⟨rMid, wMid⟩ := InsPoolHeader.read_after_set_marketId _ _ _ _ hPool hMid
  obtain ⟨rPerc, wPerc⟩ := InsPoolHeader.read_after_copy_percProg _ _ _ _ hPool
    (hp.field hPool (by decide)) (Nat.le_of_lt hp.1.2) hPerc
  obtain ⟨rDex, wDex⟩ := InsPoolHeader.read_after_copy_dex _ _ _ _ hPool
    (hd.field hPool (by decide)) (Nat.le_of_lt hd.1.2) hDex
  obtain ⟨rMarket, wMarket⟩ := InsPoolHeader.read_after_copy_market _ _ _ _ hPool
    (hm.field hPool (by decide)) (Nat.le_of_lt hm.1.2) hMarket
  obtain ⟨rMint, _⟩ := InsPoolHeader.read_after_copy_quoteMint _ _ _ _ hPool
    (hq.field hPool (by decide)) (Nat.le_of_lt hq.1.2) hMint
  have keyBefore := hSystem sm hSys
  change InsPoolHeader.read sWritten _ = _
  rw [rMint, rMarket, rDex, rPerc, rMid, rDelay, rTotal, rCd, rKind, rBump, rMagic]
  simp only [initKey_after_write hp hPool (by decide) wMagic,
    initKey_after_write hp hPool (by decide) wBump,
    initKey_after_write hp hPool (by decide) wCd,
    initKey_after_write hp hPool (by decide) wKind,
    initKey_after_write hp hPool (by decide) wDelay,
    initKey_after_write hp hPool (by decide) wMid,
    initKey_after_write hp hPool (by decide) wTotal,
    initKey_after_write hd hPool (by decide) wPerc,
    initKey_after_write hd hPool (by decide) wMid,
    initKey_after_write hd hPool (by decide) wDelay,
    initKey_after_write hd hPool (by decide) wTotal,
    initKey_after_write hd hPool (by decide) wCd,
    initKey_after_write hd hPool (by decide) wKind,
    initKey_after_write hd hPool (by decide) wBump,
    initKey_after_write hd hPool (by decide) wMagic,
    initKey_after_write hm hPool (by decide) wDex,
    initKey_after_write hm hPool (by decide) wPerc,
    initKey_after_write hm hPool (by decide) wMid,
    initKey_after_write hm hPool (by decide) wDelay,
    initKey_after_write hm hPool (by decide) wTotal,
    initKey_after_write hm hPool (by decide) wCd,
    initKey_after_write hm hPool (by decide) wKind,
    initKey_after_write hm hPool (by decide) wBump,
    initKey_after_write hm hPool (by decide) wMagic,
    initKey_after_write hq hPool (by decide) wMarket,
    initKey_after_write hq hPool (by decide) wDex,
    initKey_after_write hq hPool (by decide) wPerc,
    initKey_after_write hq hPool (by decide) wMid,
    initKey_after_write hq hPool (by decide) wDelay,
    initKey_after_write hq hPool (by decide) wTotal,
    initKey_after_write hq hPool (by decide) wCd,
    initKey_after_write hq hPool (by decide) wKind,
    initKey_after_write hq hPool (by decide) wBump,
    initKey_after_write hq hPool (by decide) wMagic,
    initKey_after_zero hp hPool hZero, initKey_after_zero hd hPool hZero,
    initKey_after_zero hm hPool hZero, initKey_after_zero hq hPool hZero,
    keyBefore perc (by simp), keyBefore dex (by simp), keyBefore mkt (by simp),
    keyBefore mint (by simp)]

/-- **`InitPool` creates the pool at its exact seed PDA (Issue #55 #2).** A successful compiled `InitPool` (pool not a
transaction signer, as the handler requires) proves the pool key IS the PDA of the calling program with seeds
`[tag, mkt, cooldownSlots, (withdrawDelaySlots if ≠ 0), bump]`, where `tag` is `"ins_pool"` for `poolKind = 0` and
`"buf_pool"` otherwise: the legacy 4-seed form for a zero delay and the 5-seed form exactly when the queued-withdraw
delay is nonzero. Agave's CPI privilege check on the PDA-signed System `Allocate` forces this. `hTopUp` is the frame
of the optional System `Transfer` rent top-up (it moves lamports only). -/
theorem compiled_initPool_pool_is_seed_pda
    {input : Ptr} {s s' : SvmState} {pool payer mkt dex mint perc sys : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : parseStrict7 input PErr.aliasedAccounts s =
      .ok (pool, payer, mkt, dex, mint, perc, sys, ix, progId) s)
    (hRun : handleInitPool input s = .ok () s')
    (hSpLo : 512 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPool : inAccMem pool 88) (hMkt : inAccMem mkt 88) (hCd : inAccMem (ix.ptr + 2) 8)
    (hTopUp : ∀ amt sm, CPI.systemTransfer sys payer pool amt s = .ok () sm →
      sm.callerProgramId = s.callerProgramId ∧ s.stackSp.toNat ≤ sm.stackSp.toNat + 200 ∧
      sm.stackSp.toNat ≤ s.stackSp.toNat ∧
      readPubkey sm (AccountView.keyPtr pool) = readPubkey s (AccountView.keyPtr pool) ∧
      readPubkey sm (AccountView.keyPtr mkt) = readPubkey s (AccountView.keyPtr mkt) ∧
      sm.readU64 (ix.ptr + 2) = s.readU64 (ix.ptr + 2) ∧
      sm.readU8 (pool + ABI.accIsSignerOffset) = s.readU8 (pool + ABI.accIsSignerOffset)) :
    let kind : UInt8 := if ix.len ≥ 27 then s.readU8 (ix.ptr + 26) else 0
    let delay : UInt64 := if ix.len ≥ 26 then s.readU64 (ix.ptr + 18) else 0
    pdaDerive (u64ToLeBytes (poolTag kind) ++ pubkeyToBytes (accKey s mkt) ++
      u64ToLeBytes (s.readU64 (ix.ptr + 2)) ++ (if delay = 0 then [] else u64ToLeBytes delay) ++
      [s.readU8 (ix.ptr + 1)]) s.callerProgramId = pubkeyToBytes (accKey s pool) := by
  intro kind delay
  unfold handleInitPool at hRun
  obtain ⟨_, _, hp, h⟩ := (do_bind_ok_iff ..).mp hRun
  rw [hParse] at hp
  cases hp
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.isSigner _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.isWritable _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.isWritable _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.checkSystemProg _)
  obtain ⟨b, hPs, h⟩ := (do_bind_pure_ok_iff (PureM.isSigner _) _ _ _ _).mp h
  have hbv : b = (s.mem (pool + ABI.accIsSignerOffset) != 0) :=
    (SvmStep.ok.inj (hPs.symm.trans (rfl : AccountView.isSigner pool s = .ok _ s))).1
  obtain ⟨_, hRq, h⟩ := (do_bind_pure_ok_iff (PureM.require _ _) _ _ _ _).mp h
  have hNS := ((do_require_ok_iff ..).mp hRq).1
  rw [hbv] at hNS
  obtain ⟨_, _, hb, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨rfl, e1⟩ := (loadU8_ok_iff ..).mp hb
  rw [e1] at h
  obtain ⟨_, _, hc, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨rfl, e2⟩ := (loadU64_ok_iff ..).mp hc
  rw [e2] at h
  obtain ⟨_, _, hr, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨rfl, e3⟩ := (loadU64_ok_iff ..).mp hr
  rw [e3] at h
  replace h := peel_optLoad h
  replace h := peel_optLoadU8 h
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.pubkeyEq _ _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.dataLen _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.pubkeyEq _ _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.dataLen _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.loadU32 _ _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.loadU64 _ _)
  skip_pure h using (PureM.pubkeyEq _ _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.pubkeyEq _ _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.pubkeyEq _ _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.dataLen _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.loadU32 _ _)
  skip_pure h using (PureM.require _ _)
  skip_pure h using (PureM.pubkeyEq _ _)
  skip_pure h using (PureM.require _ _)
  obtain ⟨_, _, hb, h⟩ := (do_bind_ok_iff ..).mp h
  change rawLoadU64 (pool + ABI.accLamportsOffset) _ = .ok _ _ at hb
  obtain ⟨rfl, e4⟩ := (rawLoadU64_ok_iff ..).mp hb
  rw [e4] at h
  obtain ⟨sm, hSys, -⟩ := initSystemCalls_split h
  have hNS' : s.readU8 (pool + ABI.accIsSignerOffset) = 0 := by simpa [SvmState.readU8] using hNS
  have hMk : inAccMem (AccountView.keyPtr mkt) 32 := inAccMem_sub (off := ABI.accKeyOffset) hMkt (by decide)
  by_cases hc : s.readU64 (pool + ABI.accLamportsOffset) < s.readU64 (ix.ptr + 10)
  · rw [ite_eq_left hc] at hSys
    obtain ⟨_, s1, hT, hSys⟩ := (do_bind_ok_iff ..).mp hSys
    obtain ⟨_, s2, hA, -⟩ := (do_bind_ok_iff ..).mp hSys
    obtain ⟨ecp, eLo, eHi, ePool, eMkt, eCd, eNS⟩ := hTopUp _ _ hT
    have hD := systemAllocateInsPoolSigned_pda (by omega) (by omega) hPool hMk hCd (eNS.trans hNS') hA
    rw [ecp, eMkt, eCd] at hD
    exact hD.trans (congrArg pubkeyToBytes ePool)
  · rw [ite_eq_right hc] at hSys
    obtain ⟨_, s2, hA, -⟩ := (do_bind_ok_iff ..).mp hSys
    exact systemAllocateInsPoolSigned_pda (by omega) hSpHi hPool hMk hCd hNS' hA

/-! ### Compiled deposits and withdrawals -/

/-- Accounts in cursor order for the two ten-account instructions. -/
structure InsLiquidityAccounts where
  count : UInt64
  pool : AccountView
  receipt : AccountView
  owner : AccountView
  dex : AccountView
  market : AccountView
  token : AccountView
  mint : AccountView
  vault : AccountView
  tokenProgram : AccountView
  core : AccountView
  ix : LeanSVM.ByteSlice
  program : Ptr

def InsLiquidityAccounts.Parsed (a : InsLiquidityAccounts) (input : Ptr) (s : SvmState) : Prop :=
  parseIxOnly input s = .ok (a.count, a.pool, a.ix, a.program) s ∧
  10 ≤ a.count.toNat ∧ 9 ≤ a.ix.len.toNat ∧
  AccountView.nextCursor a.pool s = .ok a.receipt s ∧
  AccountView.nextCursor a.receipt s = .ok a.owner s ∧
  AccountView.nextCursor a.owner s = .ok a.dex s ∧
  AccountView.nextCursor a.dex s = .ok a.market s ∧
  AccountView.nextCursor a.market s = .ok a.token s ∧
  AccountView.nextCursor a.token s = .ok a.mint s ∧
  AccountView.nextCursor a.mint s = .ok a.vault s ∧
  AccountView.nextCursor a.vault s = .ok a.tokenProgram s ∧
  AccountView.nextCursor a.tokenProgram s = .ok a.core s

private theorem InsLiquidityAccounts.Parsed.unique {a b : InsLiquidityAccounts} {input : Ptr}
    {s : SvmState} (ha : a.Parsed input s) (hb : b.Parsed input s) : a = b := by
  cases a
  cases b
  obtain ⟨hp, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ha
  obtain ⟨hp', _, _, h1', h2', h3', h4', h5', h6', h7', h8', h9'⟩ := hb
  rw [hp] at hp'; cases hp'
  rw [h1] at h1'; cases h1'
  rw [h2] at h2'; cases h2'
  rw [h3] at h3'; cases h3'
  rw [h4] at h4'; cases h4'
  rw [h5] at h5'; cases h5'
  rw [h6] at h6'; cases h6'
  rw [h7] at h7'; cases h7'
  rw [h8] at h8'; cases h8'
  rw [h9] at h9'; cases h9'
  rfl

/-- Issue #35/#36 guards on the actual deposit handler, including the receipt's
    own signature when its initial discriminator is zero. -/
theorem insModule_deposit_fresh_receipt_requires_signer {input : Ptr} {s s' : SvmState}
    (hStack : StackRoom s 16) (hK : peekPoolKind input s = .ok 0 s)
    (hRun : handleDeposit input s = .ok () s') :
    ∃ a : InsLiquidityAccounts, a.Parsed input s ∧
      let r := AccountView.dataPtr a.receipt
      let m := AccountView.dataPtr a.market
      let cash := (s.readU64 (m + MktOff.insurance)).toNat
      let fronted := (s.readU64 (m + MktOff.insFronted)).toNat
      let cap := (s.readU16 (m + MktOff.maxFrontBps)).toNat
      s.readU8 (m + MktOff.status) = STATUS_ACTIVE ∧
      fronted * 10_000 ≤ (cash + fronted) * cap ∧
      (inAccMem a.receipt 88 → inAccMem r InsRecOff.size.toNat →
        s.readU32 (r + InsRecOff.magic) = 0 →
        AccountView.isSigner a.receipt s = .ok true s) := by
  obtain ⟨n, pool, receipt, owner, dex, market, tok, mint, vault, tokProg, core, ix, prog,
    hParse, hCount, hLen, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, _, _, _,
    hActive, hSigner, _, _, hCap, _, _⟩ := compiled_deposit_pricing_and_cpi hStack hK hRun
  refine ⟨⟨n, pool, receipt, owner, dex, market, tok, mint, vault, tokProg, core, ix, prog⟩,
    ⟨hParse, hCount, hLen, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩,
    hActive, hCap, hSigner⟩

def InsDepositSpec (input : Ptr) (s s' : SvmState) : Prop :=
  ∃ a : InsLiquidityAccounts, a.Parsed input s ∧
    (InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token
      a.mint a.vault a.tokenProgram a.core →
    CoreInsDepositCpiContract (accKey s a.core) s.cpiHandler →
    let p := AccountView.dataPtr a.pool
    let r := AccountView.dataPtr a.receipt
    let m := AccountView.dataPtr a.market
    let amount := (s.readU64 (a.ix.ptr + 1)).toNat
    let cash := (s.readU64 (m + MktOff.insurance)).toNat
    let fronted := (s.readU64 (m + MktOff.insFronted)).toNat
    let total := (s.readU64 (p + InsPoolOff.totalShares)).toNat
    let prior := if s.readU32 (r + InsRecOff.magic) = 0 then 0
      else (s.readU64 (r + InsRecOff.shares)).toNat
    let minted := insDepositMintNat total (cash + fronted) amount
    0 < minted ∧
    (s'.readU64 (r + InsRecOff.shares)).toNat = prior + minted ∧
    (s'.readU64 (p + InsPoolOff.totalShares)).toNat =
      (if total = 0 then cash + fronted + amount else total + minted) ∧
    (s'.readU64 (m + MktOff.insurance)).toNat = cash + amount ∧
    (s'.readU64 (m + MktOff.insFronted)).toNat = fronted)

/-- A successful deposit credits the same mint to the target receipt and to
    total shares. On the first deposit, total shares also include the locked
    shares and any pre-existing backing. -/
theorem insModule_deposit_share_mint {input : Ptr} {s s' : SvmState}
    (hStack : 672 < s.stackSp.toNat) (hStackHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (hRun : handleDeposit input s = .ok () s') :
    InsDepositSpec input s s' := by
  obtain ⟨n, pool, receipt, owner, dex, market, tok, mint, vault, tokProg, core, ix, prog,
    hParse, hCount, hLen, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    _, _, _, _, _, _, _, hRef⟩ := compiled_insDeposit_refines_insPoolStep hStack hStackHi hK hRun
  refine ⟨⟨n, pool, receipt, owner, dex, market, tok, mint, vault, tokProg, core, ix, prog⟩,
    ⟨hParse, hCount, hLen, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, fun hLayout hCore => ?_⟩
  obtain ⟨_, _, _, hCash, hFronted, _, _, hRec, _, _, hMint⟩ := hRef hLayout hCore
  dsimp only
  rcases hMint with ⟨hZero, hAmt, hMint, hTotal, _, _⟩ | ⟨hTotalPos, hNav, hPos, hMint, hTotal, _⟩
  · simp only [insDepositMintNat, hZero, ite_true, ← hMint]
    exact ⟨by omega, hRec, hTotal, hCash, hFronted⟩
  · simp only [insDepositMintNat, Nat.ne_of_gt hTotalPos, Nat.ne_of_gt hNav, ite_false, ← hMint]
    exact ⟨hPos, hRec, hTotal, hCash, hFronted⟩

def InsWithdrawSpec (input : Ptr) (s s' : SvmState) : Prop :=
  ∃ a : InsLiquidityAccounts, a.Parsed input s ∧
    (accOwner s a.market = accKey s a.core →
    MktOff.size.toNat ≤ (s.readU64 (a.market + ABI.accDataLenOffset)).toNat →
    s.readU32 (AccountView.dataPtr a.market + MktOff.magic) = MAGIC_MARKET →
    InsWithdrawLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token
      a.mint a.vault a.tokenProgram a.core →
    CoreInsWithdrawCpiContract (accKey s a.core) s.cpiHandler →
    let p := AccountView.dataPtr a.pool
    let r := AccountView.dataPtr a.receipt
    let m := AccountView.dataPtr a.market
    let burn := (s.readU64 (a.ix.ptr + 1)).toNat
    let shares := (s.readU64 (r + InsRecOff.shares)).toNat
    let total := (s.readU64 (p + InsPoolOff.totalShares)).toNat
    let cash := (s.readU64 (m + MktOff.insurance)).toNat
    let cd := (s.readU64 (p + InsPoolOff.cooldownSlots)).toNat
    let payout := redemptionOf burn total cash
    0 < burn ∧ burn ≤ shares ∧ shares ≤ total ∧
    (0 < cd → (s.readU64 (r + InsRecOff.lastDepositSlot)).toNat + cd ≤ s.slot.toNat) ∧
    payout ≤ cash ∧
    (s'.readU64 (r + InsRecOff.shares)).toNat = shares - burn ∧
    (s'.readU64 (p + InsPoolOff.totalShares)).toNat = total - burn ∧
    ∃ pay : Nat, pay ≤ payout ∧
      ((s.readU64 (p + InsPoolOff.withdrawDelaySlots)).toNat = 0 → pay = payout) ∧
      (s'.readU64 (m + MktOff.insurance)).toNat = cash - pay)

/-- A live market's cash payout is floored. The pool and receipt burn exactly
    the same shares, and a nonzero cooldown is enforced before any burn. -/
theorem insModule_withdraw_share_burn {input : Ptr} {s s' : SvmState}
    (hStack : 888 < s.stackSp.toNat) (hStackHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (hRun : handleWithdraw input s = .ok () s') :
    InsWithdrawSpec input s s' := by
  obtain ⟨n, pool, receipt, owner, dex, market, tok, mint, vault, tokProg, core, ix, prog,
    hParse, hCount, hLen, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    _, _, _, _, _, _, _, _, _, hRef⟩ :=
    compiled_insWithdraw_refines_insPoolStep hStack hStackHi hK hRun
  refine ⟨⟨n, pool, receipt, owner, dex, market, tok, mint, vault, tokProg, core, ix, prog⟩,
    ⟨hParse, hCount, hLen, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩,
    fun hOwner hLen hMagic hLayout hCore => ?_⟩
  obtain ⟨pw, hBurn, hShares, hLe, _, hCooldown, ⟨hPriceLe, hPriceEq, _⟩, hPay, hCash, _, hTotal, _, hRec, _⟩ :=
    hRef hOwner hLen hMagic hLayout hCore
  exact ⟨hBurn, hShares, hLe, hCooldown,
    SharePool.redemptionOf_le_nav _ _ _ (by omega) (Nat.le_trans hShares hLe), hRec, hTotal, pw.toNat,
    hPriceLe, hPriceEq, hCash⟩

/-- Only a signed owner can close a live receipt with an empty share balance. -/
theorem insModule_close_requires_empty_receipt {input : Ptr} {s s' : SvmState}
    (h : handleCloseReceipt input s = .ok () s') :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, prog) s ∧
      AccountView.isSigner owner s = .ok true s ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = 0 := by
  obtain ⟨receipt, owner, ix, prog, hp, hs, _, _, hOwner, hEmpty, _⟩ :=
    compiled_closeReceipt_auth h
  refine ⟨receipt, owner, ix, prog, hp, ?_, hOwner, hEmpty⟩
  change SvmStep.ok (s.readU8 (owner + ABI.accIsSignerOffset) != 0) s = .ok true s
  rw [bne_iff_ne.mpr hs]

/-- The handler supplies the share and cooldown equations. On commit, every
    read-only key is preserved. Writable accounts whose entire committed
    region is framed also retain the original account, including lamports. -/
theorem insModule_deposit_withdraw_share_conserved
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {cpi : VerifyCpiHandler} {sPost : SvmState}
    (hb : AgaveTxBounds c metas signers ix)
    (hRun : let s := serializeTxWithCpi c metas signers ix progId cpi;
      (672 < s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
        peekPoolKind ACC_MEM_LO s = .ok 0 s ∧ handleDeposit ACC_MEM_LO s = .ok () sPost) ∨
      (888 < s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
        peekPoolKind ACC_MEM_LO s = .ok 0 s ∧ handleWithdraw ACC_MEM_LO s = .ok () sPost)) :
    (let s := serializeTxWithCpi c metas signers ix progId cpi;
      InsDepositSpec ACC_MEM_LO s sPost ∨ InsWithdrawSpec ACC_MEM_LO s sPost) ∧
    (∀ k, metaIsWritable metas k = false → (commitTx c metas signers sPost).accts k = c.accts k) ∧
    (∀ k old, c.accts k = some old →
      (∀ j (hj : j < metas.length), (metas[j]'hj).key = k →
        ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
        ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40)
          (48 + old.data.size) x →
          sPost.mem x = (serializeTxWithCpi c metas signers ix progId cpi).mem x) →
      (commitTx c metas signers sPost).accts k = some old) := by
  refine ⟨?_, fun k h => commitTx_readOnly_eq c metas signers sPost h, ?_⟩
  · rcases hRun with ⟨hLo, hHi, hK, h⟩ | ⟨hLo, hHi, hK, h⟩
    · exact Or.inl (insModule_deposit_share_mint hLo hHi hK h)
    · exact Or.inr (insModule_withdraw_share_burn hLo hHi hK h)
  · intro k old hOld hFrame
    exact commitTx_acct_unchanged_of_mem_agree c metas signers ix progId sPost k old hb hOld hFrame

/-- Start the trace with a real late deposit. Positivity and pricing come from
    the compiled deposit, and the rest of the trace may include resolution. -/
theorem insModule_compiled_late_deposit_cash_floor {input : Ptr} {s s' : SvmState}
    {a : InsLiquidityAccounts} {finalCash finalFronted finalTotal : Nat} {resolved : Bool}
    (hp : a.Parsed input s) (hStack : 672 < s.stackSp.toNat)
    (hStackHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hK : peekPoolKind input s = .ok 0 s)
    (hRun : handleDeposit input s = .ok () s')
    (hLayout : InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token
      a.mint a.vault a.tokenProgram a.core)
    (hCore : CoreInsDepositCpiContract (accKey s a.core) s.cpiHandler) :
    let p := AccountView.dataPtr a.pool
    let m := AccountView.dataPtr a.market
    let amount := (s.readU64 (a.ix.ptr + 1)).toNat
    let cash := (s.readU64 (m + MktOff.insurance)).toNat
    let fronted := (s.readU64 (m + MktOff.insFronted)).toNat
    let total := (s.readU64 (p + InsPoolOff.totalShares)).toNat
    let cap := (s.readU16 (m + MktOff.maxFrontBps)).toNat
    let mint := sharesOf amount total (cash + fronted)
    0 < total → cap ≤ 10_000 →
    CombinedInsTrace (accKey s a.core) (accKey s a.pool) cap
      ((s'.readU64 (m + MktOff.insurance)).toNat, (s'.readU64 (m + MktOff.insFronted)).toNat,
        (s'.readU64 (p + InsPoolOff.totalShares)).toNat, false)
      (finalCash, finalFronted, finalTotal, resolved) →
    0 < mint ∧ 0 < finalTotal ∧
    (mint * (cash + fronted) * (10_000 - cap)) / (10_000 * total) ≤
      redemptionOf mint finalTotal finalCash := by
  intro p m amount cash fronted total cap mint hTotal hBps hTail
  obtain ⟨b, hb, facts⟩ := insModule_deposit_share_mint hStack hStackHi hK hRun
  cases hp.unique hb
  obtain ⟨hMint, _, hPostTotal, hPostCash, hPostFronted⟩ := facts hLayout hCore
  change 0 < insDepositMintNat total (cash + fronted) amount at hMint
  have hNav : 0 < cash + fronted := by
    by_cases hz : cash + fronted = 0
    · simp [insDepositMintNat, Nat.ne_of_gt hTotal, hz] at hMint
    · omega
  have hPrice : insDepositMintNat total (cash + fronted) amount = mint := by
    simp only [insDepositMintNat, Nat.ne_of_gt hTotal, Nat.ne_of_gt hNav, ite_false, mint, sharesOf]
  rw [hPrice] at hMint
  change (s'.readU64 (p + InsPoolOff.totalShares)).toNat =
    (if total = 0 then cash + fronted + amount else
      total + insDepositMintNat total (cash + fronted) amount) at hPostTotal
  rw [ite_eq_right (Nat.ne_of_gt hTotal), hPrice] at hPostTotal
  change (s'.readU64 (m + MktOff.insurance)).toNat = cash + amount at hPostCash
  change (s'.readU64 (m + MktOff.insFronted)).toNat = fronted at hPostFronted
  rw [hPostCash, hPostFronted, hPostTotal] at hTail
  have hTail' := combinedInsTrace_refines_insPoolTrace hTail (fun hr => by cases hr)
  have hTrace := (InsPoolTrace.single (.deposit cash fronted total amount false hNav)).trans hTail'
  have hs : StackRoom s 16 := ⟨by omega, hStackHi⟩
  obtain ⟨b, hb, _, hCap, _⟩ := insModule_deposit_fresh_receipt_requires_signer hs hK hRun
  cases hp.unique hb
  obtain ⟨hFinal, _, hPay, _⟩ :=
    insModule_late_depositor_unconditional_cash_floor (amount := amount) hBps hCap hTotal hNav hTrace
  exact ⟨hMint, hFinal, hPay⟩

/-! ### Directed rounding and solvency -/

theorem compiled_floor_rounding {a b d q : UInt64} {s s' : SvmState}
    (hStack : 8 ≤ s.stackSp.toNat) (h : Math.mulDiv64 a b d s = .ok q s') :
    q.toNat * d.toNat ≤ a.toNat * b.toNat ∧
    a.toNat * b.toNat < (q.toNat + 1) * d.toNat ∧
    (a.toNat * b.toNat % d.toNat ≠ 0 → q.toNat * d.toNat < a.toNat * b.toNat) := by
  obtain ⟨hd, hq, _, _⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ hStack h
  rw [hq]
  have ⟨hLower, hUpper⟩ := floorMulDiv_exact_sandwich a.toNat b.toNat d.toNat hd
  refine ⟨hLower, hUpper, fun hRem => ?_⟩
  have hSplit := Nat.mod_add_div (a.toNat * b.toNat) d.toNat
  change (a.toNat * b.toNat / d.toNat) * d.toNat < _
  rw [Nat.mul_comm]
  omega

theorem compiled_ceil_rounding {a b d q : UInt64} {s s' : SvmState}
    (hStack : 8 ≤ s.stackSp.toNat) (h : Math.mulDiv64Ceil a b d s = .ok q s') :
    a.toNat * b.toNat ≤ q.toNat * d.toNat ∧
    q.toNat * d.toNat < a.toNat * b.toNat + d.toNat ∧
    (a.toNat * b.toNat % d.toNat ≠ 0 → a.toNat * b.toNat < q.toNat * d.toNat) := by
  obtain ⟨hd, hq, _, _⟩ := Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ hStack h
  rw [hq]
  have ⟨hLower, hUpper⟩ := ceilMulDiv_exact_sandwich a.toNat b.toNat d.toNat hd
  refine ⟨hLower, hUpper, fun hRem => ?_⟩
  apply Nat.lt_of_le_of_ne hLower
  intro he
  apply hRem
  rw [he, Nat.mul_mod_left]

/-- Both divisions in the compiled margin requirement round up. -/
theorem compiled_margin_rounds_up {eff mark bps q : UInt64} {s s' : SvmState}
    (hStack : StackRoom s 16)
    (h : Core.Kernels.computeMarginReq eff mark bps s = .ok q s') :
    eff.toNat * mark.toNat * bps.toNat ≤ q.toNat * (POS_SCALE.toNat * BPS_DEN.toNat) := by
  rw [(Core.Kernels.Specs.computeMarginReq_spec hStack h).1]
  unfold Core.Kernels.Specs.marginReqNat
  split
  · rename_i hz
    simp [hz]
  · exact ceilMulDiv_chained_ge _ _ _ _ _ (by decide) (by decide)

/-- Compiled losses use a ceiling when representable and the maximal
    UInt64 charge when the ceiling would overflow. -/
theorem compiled_loss_rounding {a b d q : UInt64} {s s' : SvmState}
    (hd : 0 < d.toNat) (hStack : StackRoom s 8)
    (h : Core.Kernels.mulDiv64CeilSat a b d s = .ok q s') :
    q.toNat = min (2 ^ 64 - 1) (ceilMulDiv a.toNat b.toNat d.toNat) ∧
    (ceilMulDiv a.toNat b.toNat d.toNat ≤ 2 ^ 64 - 1 →
      a.toNat * b.toNat ≤ q.toNat * d.toNat) := by
  have hq := (Core.Kernels.Specs.mulDiv64CeilSat_spec hd hStack h).1
  refine ⟨hq, fun hFit => ?_⟩
  rw [show q.toNat = min (2 ^ 64 - 1) (ceilMulDiv a.toNat b.toNat d.toNat) from hq,
    Nat.min_eq_right hFit]
  exact ceilMulDiv_mul_ge _ _ _ hd

/-- The gain path floors the quotient and caps it at the representable maximum. -/
theorem compiled_gain_rounding {a b d q : UInt64} {s s' : SvmState}
    (hd : 0 < d.toNat) (hStack : StackRoom s 8)
    (h : Core.Kernels.mulDiv64Sat a b d s = .ok q s') :
    q.toNat = min (2 ^ 64 - 1) (floorMulDiv a.toNat b.toNat d.toNat) ∧
    q.toNat * d.toNat ≤ a.toNat * b.toNat := by
  have hq : q.toNat = min (2 ^ 64 - 1) (floorMulDiv a.toNat b.toNat d.toNat) :=
    (Core.Kernels.Specs.mulDiv64Sat_spec hd hStack h).1
  refine ⟨hq, ?_⟩
  rw [hq]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right _ _))
    (floorMulDiv_mul_le _ _ _ hd)

/-- The actual resolved-claim handler computes a floor and checks that the
    cash payout is covered by the realized pool immediately before payment.
    The slot index, the zero-basis check and the whole post-payment store chain
    (`posPnl := 0`, slot free, dust sweep) are pinned to the same accounts and end
    in the handler's own post-state `s'`, so the claim cannot be met by an
    unrelated cursor or by a fabricated empty pool. -/
theorem compiled_resolved_claim_le_realized_pool {input : Ptr} {s s' : SvmState}
    (h : Core.TradeAndLiqOps.handleClaimResolved input s = .ok () s') :
    ∃ (dex market portfolio : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (parsed checked beforePay beforeZero afterZero afterFree : SvmState) (i pay : UInt64),
      Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack input s = .ok (dex, market, portfolio, slice, pid) parsed ∧
      i.toNat < 8 ∧
      (Market.read checked (AccountView.dataPtr market)).status = STATUS_RESOLVED ∧
      (TypedTradeAndLiqSpecs.legAt checked (AccountView.dataPtr portfolio) i).side = SIDE_FLAT ∧
      (TypedTradeAndLiqSpecs.legAt checked (AccountView.dataPtr portfolio) i).rawBasis = 0 ∧
      (8 ≤ checked.stackSp.toNat → pay.toNat =
        TypedTradeAndLiqSpecs.resolvedPayout (Market.read checked (AccountView.dataPtr market))
          (TypedTradeAndLiqSpecs.legAt checked (AccountView.dataPtr portfolio) i)) ∧
      pay.toNat ≤ (Market.read beforePay (AccountView.dataPtr market)).realizedPool.toNat ∧
      Leg.set_posPnl (Core.Kernels.legPtrAt (AccountView.dataPtr portfolio) i) 0 beforeZero = .ok () afterZero ∧
      Core.Kernels.freeLegIfEmpty (AccountView.dataPtr portfolio) i afterZero = .ok () afterFree ∧
      Core.Kernels.sweepResolvedDust (AccountView.dataPtr dex) (AccountView.dataPtr market) afterFree = .ok () s' := by
  obtain ⟨dex, market, portfolio, slice, pid, parsed, checked, i, hUnpack, hI, hRes, hSide, hBasis,
    pay, beforePay, beforeZero, afterZero, afterFree, hFloor, hBound, hSet, hFree, hDust⟩ :=
    TypedTradeAndLiqSpecs.handleClaimResolved_spec h
  exact ⟨dex, market, portfolio, slice, pid, parsed, checked, beforePay, beforeZero, afterZero, afterFree,
    i, pay, hUnpack, hI, hRes, hSide, hBasis, hFloor, hBound, hSet, hFree, hDust.1⟩

/-- Splitting losses and gains across legs preserves the zero-sum bound,
    including the dust created independently at each leg. -/
theorem rounded_losses_cover_gains (winners losers : List Nat) (winRate lossRate scale : Nat)
    (hScale : 0 < scale) (hCover : winners.sum * winRate ≤ losers.sum * lossRate) :
    (winners.map (fun shares => mulDivNat shares winRate scale)).sum ≤
      (losers.map (fun shares => mulDivCeilNat shares lossRate scale)).sum := by
  apply Nat.le_of_mul_le_mul_right _ hScale
  exact Nat.le_trans (sum_mulDivNat_le winners winRate scale)
    (Nat.le_trans hCover (sum_le_mulDivCeilNat losers lossRate scale hScale))

/-- The oracle's asymmetric funding step bounds total gains by total
    losses even when every leg rounds independently. -/
theorem rounded_oracle_payments_zero_sum (scale oiWin oiLose rawWin rawLose delta : Nat)
    (hScale : 0 < scale) (hOi : oiWin ≤ oiLose) (hLose : 0 < rawLose) :
    let winRate := payStepWinDelta scale ADL_ONE.toNat oiWin rawWin delta
    let lossRate := payStepLoseDelta scale oiLose rawLose delta
    ∀ winners losers : List Nat, winners.sum ≤ rawWin → rawLose ≤ losers.sum →
      (winners.map (fun b => mulDivNat b winRate (POS_SCALE.toNat * scale))).sum ≤
      (losers.map (fun b => mulDivCeilNat b lossRate (POS_SCALE.toNat * scale))).sum :=
  (payStep_asymmetric_zero_sum scale ADL_ONE.toNat POS_SCALE.toNat oiWin oiLose rawWin rawLose
    delta hScale (by decide) (by decide) hOi hLose).2.2

/-- Pro-rata claims can share the realized pot without overdrawing it. -/
theorem rounded_payouts_le_realized_pool (claims : List Nat) (realizedPool total : Nat)
    (ht : 0 < total) (hClaims : claims.sum ≤ total) :
    (claims.map (fun claim => mulDivNat claim realizedPool total)).sum ≤ realizedPool :=
  SharePool.redemptionOf_sum_le_nav claims total realizedPool ht hClaims

/-- A funded debit and a matching or smaller rounded credit preserve the
    five-bucket bound. The credit can be any collection of rounded gains. -/
theorem rounded_transfer_preserves_vault_bound (C I R F B V debit credit : Nat)
    (hSolvent : C + I + R + F + B ≤ V) (hDebit : debit ≤ C) (hCredit : credit ≤ debit) :
    (C - debit) + I + (R + credit) + F + B ≤ V := by
  have hMove := two_bucket_transfer C R debit hDebit
  omega

/-- The compiled firewall loss path preserves the sum of the five DEX buckets
    and the vault balance, so it preserves any pre-existing solvency bound. -/
theorem compiled_loss_preserves_vault_bound {d m p lp : Ptr} {s s' : SvmState}
    {pnl loss : UInt64} {allowBankrupt : Bool} {ret : UInt64 × UInt64}
    (hFrame : Core.Kernels.Specs.Frame d m p lp)
    (hRun : Core.Kernels.settleFirewallLoss d m p lp pnl loss allowBankrupt s = .ok ret s')
    (hSolvent : Core.Kernels.Specs.bucketSum (Dex.read s d) ≤ (Dex.read s d).vaultBalance.toNat) :
    Core.Kernels.Specs.bucketSum (Dex.read s' d) ≤ (Dex.read s' d).vaultBalance.toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, ctx, _, _, _, hV, _, _, hBuckets, _⟩ :=
    Core.Kernels.Specs.settleFirewallLoss_spec hFrame pnl loss allowBankrupt s s' ret
      rfl rfl rfl rfl hRun
  rw [ctx.rd, hBuckets, hV]
  exact hSolvent

end Percolator.Verify.TypedModuleMathAndIns
