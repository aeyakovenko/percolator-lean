import Percolator.Verify.TypedInsuranceSpecs
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedTradeAndLiqSpecs
import LeanSVM.Verify.ProRata
import LeanSVM.Verify.SharePool
import LeanSVM.Verify.MathSpecs
import LeanSVM.Verify.TypedMath
import LeanSVM.Verify.TypedStruct
import LeanSVM.Verify.TypedAccounts
import LeanSVM.Verify.TypedCpi
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.HandlerAuto

namespace Percolator.Verify.TypedModuleMathAndIns

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs InsuranceModule TypedInsuranceSpecs SharePool

/-! ### Share pricing -/

theorem virtual_offset_share_bounds (amount shares assets assetOffset shareOffset burn : Nat)
    (ha : 0 < assetOffset) (hs : 0 < shareOffset) (hb : burn ≤ shares)
    (hBacking : shares * assetOffset ≤ assets * shareOffset) :
    let A := assets + assetOffset
    let S := shares + shareOffset
    let mint := sharesOf amount S A
    let payout := redemptionOf burn S A
    mint * A ≤ amount * S ∧ A * (S + mint) ≤ (A + amount) * S ∧ payout ≤ assets ∧
    payout * S ≤ burn * A ∧ A * (S - burn) ≤ (A - payout) * S ∧
    redemptionOf mint (S + mint) (A + amount) ≤ amount := by
  intro A S mint payout
  have hA : 0 < A := by omega
  have hS : 0 < S := by omega
  refine ⟨sharesOf_mul_le _ _ _, mint_nav_monotone _ _ _ hS hA, ?_,
    redemptionOf_mul_le _ _ _, burn_nav_monotone _ _ _ (by omega) hS,
    SharePool.lp_roundtrip_no_profit _ _ _ hS hA⟩
  apply mulDivNat_le_of_mul_le hS
  have h1 := Nat.mul_le_mul_right A hb
  have h2 : shares * A = assets * shares + shares * assetOffset := by
    rw [show A = assets + assetOffset from rfl, Nat.mul_add, Nat.mul_comm shares assets]
  have h3 : assets * shares + assets * shareOffset = assets * S := (Nat.mul_add assets shares shareOffset).symm
  omega

theorem virtual_offset_donation_no_profit (amount assets shares assetOffset shareOffset donation : Nat)
    (_ha : 0 < assetOffset) (hs : 0 < shareOffset) :
    let A := assets + assetOffset
    let S := shares + shareOffset
    let mint := sharesOf amount S A
    redemptionOf mint (S + mint) (A + amount + donation) ≤ amount + donation := by
  intro A S mint
  apply mulDivNat_le_of_mul_le (d := S + mint) (by omega)
  have hm := sharesOf_mul_le amount S A
  change mint * A ≤ amount * S at hm
  change mint * (A + amount + donation) ≤ (amount + donation) * (S + mint)
  simp only [Nat.mul_add, Nat.add_mul] at ⊢ hm
  rw [Nat.mul_comm amount mint, Nat.mul_comm donation mint]
  omega

theorem one_atom_donation_preserves_positive_mint (amount effectiveShares : Nat)
    (hAmount : 2 ≤ amount) (hShares : 0 < effectiveShares) :
    1 ≤ sharesOf amount effectiveShares (effectiveShares + 1) := by
  have := Nat.mul_le_mul_right effectiveShares hAmount
  exact (Nat.le_div_iff_mul_le (by omega : 0 < effectiveShares + 1)).mpr (by omega)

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
  have hFloor := (floorMulDiv_exact_sandwich victim total assets (by omega)).2
  change victim * total < (mint + 1) * assets at hFloor
  have hVictim : attacker * victim ≤ victim * total :=
    (Nat.mul_comm attacker victim).symm ▸ Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have h1 : attacker * (assets + victim) = assets * attacker + attacker * victim := by
    rw [Nat.mul_add, Nat.mul_comm attacker assets]
  have h2 : assets * attacker + (mint + 1) * assets ≤ assets * (total + mint) := by
    have : assets ≤ assets * virtualShares := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left assets hVirtual
    change assets * attacker + (mint + 1) * assets ≤ assets * (attacker + virtualShares + mint)
    rw [Nat.add_mul mint 1 assets, Nat.one_mul, Nat.mul_add assets (attacker + virtualShares) mint,
      Nat.mul_add assets attacker virtualShares, Nat.mul_comm mint assets]
    omega
  change attacker * (assets + victim) < assets * (total + mint)
  omega

theorem first_ins_deposit_locks_donation (donation amount : Nat) (h : DEAD_INS_SHARES.toNat < amount) :
    let S := donation + amount
    let mint := insDepositMintNat 0 donation amount
    0 < mint ∧ DEAD_INS_SHARES.toNat ≤ S - mint ∧ redemptionOf mint S S = mint := by
  intro S mint
  change 0 < amount - DEAD_INS_SHARES.toNat ∧
    DEAD_INS_SHARES.toNat ≤ S - (amount - DEAD_INS_SHARES.toNat) ∧
    redemptionOf (amount - DEAD_INS_SHARES.toNat) S S = amount - DEAD_INS_SHARES.toNat
  refine ⟨by omega, ?_, (SharePool.first_deposit_locks_donation_redemption donation amount _ h).2.1⟩
  dsimp [S]
  omega

theorem insurance_burn_preserves_backing (cash fronted total burn : Nat) (ht : 0 < total) (hb : burn ≤ total) :
    let payout := redemptionOf burn total cash
    payout ≤ cash ∧ cash * (total - burn) ≤ (cash - payout) * total ∧
    (cash + fronted) * (total - burn) ≤ (cash - payout + fronted) * total ∧
    (0 < fronted → 0 < burn → (cash + fronted) * (total - burn) < (cash - payout + fronted) * total) := by
  intro payout
  have hCash := burn_nav_monotone burn total cash hb ht
  refine ⟨redemptionOf_le_nav _ _ _ ht hb, hCash, ?_, fun hf hb0 => ?_⟩
  · simp only [Nat.add_mul]
    exact Nat.add_le_add hCash (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  · simp only [Nat.add_mul]
    exact Nat.add_lt_add_of_le_of_lt hCash (Nat.mul_lt_mul_of_pos_left (by omega) hf)

theorem insurance_mint_preserves_backing (cash fronted total amount : Nat)
    (ht : 0 < total) (hn : 0 < cash + fronted) :
    let mint := sharesOf amount total (cash + fronted)
    (cash + fronted) * (total + mint) ≤ (cash + amount + fronted) * total ∧
    cash * (total + mint) ≤ (cash + amount) * total := by
  intro mint
  refine ⟨by simpa [Nat.add_right_comm] using mint_nav_monotone amount total (cash + fronted) ht hn, ?_⟩
  have hm : cash * mint ≤ amount * total :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (Nat.mul_comm _ _ ▸ sharesOf_mul_le _ _ _)
  rw [Nat.mul_add, Nat.add_mul]
  exact Nat.add_le_add_left hm _

/-! ### Late-depositor floor across interleaved pool and Core transitions -/

private theorem traceBacking {cash fronted total cap : Nat} (_hb : cap ≤ 10_000) (ht : 0 < total)
    (hc : fronted * 10_000 ≤ (cash + fronted) * cap) {last : Nat × Nat × Nat × Bool}
    (h : InsPoolTrace cap (cash, fronted, total, false) last) :
    0 < last.2.2.1 ∧
    (last.2.2.2 = false → (cash + fronted) * last.2.2.1 ≤ (last.1 + last.2.1) * total) ∧
    ((cash + fronted) * (10_000 - cap)) * last.2.2.1 ≤ (last.1 * 10_000) * total := by
  have backCap {I F : Nat} (hC : F * 10_000 ≤ (I + F) * cap) : (I + F) * (10_000 - cap) ≤ I * 10_000 := by
    rw [Nat.mul_sub, Nat.add_mul]
    omega
  have cashStep {I S J T : Nat} (hS : 0 < S)
      (hBase : ((cash + fronted) * (10_000 - cap)) * S ≤ (I * 10_000) * total) (hStep : I * T ≤ J * S) :
      ((cash + fronted) * (10_000 - cap)) * T ≤ (J * 10_000) * total :=
    SharePool.nav_monotone_trans hBase
      (by simpa only [Nat.mul_right_comm _ 10_000] using Nat.mul_le_mul_right 10_000 hStep) hS
  induction h with
  | refl => exact ⟨ht, fun _ => Nat.le_refl _, Nat.mul_le_mul_right _ (backCap hc)⟩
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
      exact ⟨by omega, fun hR => SharePool.nav_monotone_trans (hNav hR) hN hS, cashStep hS hCash hC⟩
    | fronting _ _ _ moved _ hCap =>
      have hEq : I - moved + (F + moved) = I + F := by omega
      have hFloor := backCap (by rwa [hEq])
      refine ⟨hS, fun _ => ?_, ?_⟩
      · rw [hEq]
        exact hNav rfl
      calc (cash + fronted) * (10_000 - cap) * S
          = ((cash + fronted) * S) * (10_000 - cap) := by ac_rfl
        _ ≤ ((I + F) * total) * (10_000 - cap) := Nat.mul_le_mul_right _ (hNav rfl)
        _ = ((I - moved + (F + moved)) * (10_000 - cap)) * total := by
            rw [hEq]
            ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ hFloor
    | repay _ _ _ rep _ _ =>
      have hEq : I + rep + (F - rep) = I + F := by omega
      exact ⟨hS, fun hR => by
        rw [hEq]
        exact hNav hR, cashStep hS hCash (Nat.mul_le_mul_right _ (Nat.le_add_right _ rep))⟩
    | resolveSweep => exact ⟨hS, fun hR => Bool.noConfusion hR, hCash⟩

private theorem lateFloor {cash fronted total finalCash finalTotal : Nat}
    (amount scale retained : Nat) (ht : 0 < total) (hFinal : 0 < finalTotal) (hNav : 0 < cash + fronted)
    (h : ((cash + fronted) * retained) * finalTotal ≤ finalCash * (scale * total)) (hScale : 0 < scale) :
    let mint := sharesOf amount total (cash + fronted)
    (mint * (cash + fronted) * retained) / (scale * total) ≤ redemptionOf mint finalTotal finalCash ∧
    amount * total < (mint + 1) * (cash + fronted) ∧
    retained * (amount * total) * finalTotal ≤
      scale * (mint * finalCash) * total + retained * (cash + fronted) * finalTotal := by
  intro mint
  have hd := (floorMulDiv_exact_sandwich amount total (cash + fronted) hNav).2
  change amount * total < (mint + 1) * (cash + fronted) at hd
  refine ⟨by simpa [redemptionOf, Nat.mul_assoc] using
      SharePool.nav_monotone_implies_redemption_monotone mint (Nat.mul_pos hScale ht) hFinal h, hd, ?_⟩
  have h1 := Nat.mul_le_mul_right finalTotal (Nat.mul_le_mul_left retained (Nat.le_of_lt hd))
  have h2 := Nat.mul_le_mul_left mint h
  have h3 : retained * ((mint + 1) * (cash + fronted)) * finalTotal =
      mint * (((cash + fronted) * retained) * finalTotal) + retained * (cash + fronted) * finalTotal := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.add_mul]
    congr 1 <;> ac_rfl
  calc retained * (amount * total) * finalTotal
      ≤ mint * (finalCash * (scale * total)) + retained * (cash + fronted) * finalTotal := by omega
    _ = _ := by ac_rfl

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
    0 < finalTotal ∧ (minted * (cash + fronted)) / (2 * total) ≤ redemptionOf minted finalTotal finalCash ∧
    (amount * total) * finalTotal ≤ 2 * (minted * finalCash) * total + (cash + fronted) * finalTotal := by
  obtain ⟨hp, _, hf⟩ := traceBacking (by omega) hTotal hCap hTrace
  have hmul := Nat.mul_le_mul_right finalTotal
    (Nat.mul_le_mul_left (cash + fronted) (show 5000 ≤ 10_000 - cap by omega))
  have hhalf : (cash + fronted) * finalTotal ≤ finalCash * (2 * total) := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 5000)
    have : (cash + fronted) * (10_000 - cap) * finalTotal ≤ finalCash * (2 * total) * 5000 := by
      rw [Nat.mul_assoc finalCash, show (2 * total) * 5000 = 10_000 * total from by ac_rfl, ← Nat.mul_assoc]
      exact hf
    calc (cash + fronted) * finalTotal * 5000
        = (cash + fronted) * 5000 * finalTotal := by ac_rfl
      _ ≤ _ := Nat.le_trans hmul this
  obtain ⟨hPayout, _, hTrunc⟩ :=
    lateFloor amount 2 1 hTotal hp hNav (by simpa only [Nat.mul_one] using hhalf) (by decide)
  exact ⟨hp, by simpa only [Nat.mul_one] using hPayout, by simpa only [Nat.one_mul] using hTrunc⟩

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

def InitKeySpan (base src : Ptr) : Prop :=
  SpanValid src 32 ∧ spansDisjoint base InsPoolHeader.size src 32

private theorem InitKeySpan.field {base src off : Ptr} (hs : InitKeySpan base src)
    (hv : SpanValid base InsPoolHeader.size) (hf : off.toNat + 32 ≤ InsPoolHeader.size.toNat) :
    spansDisjoint (base + off) 32 src 32 :=
  spansDisjoint_sub_left hv hf hs.2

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
    (h : (if cond then (do
        a
        b
        c
        d) else (do
        b
        c
        d)) s = .ok () s') :
    ∃ sm, (if cond then (do
        a
        b
        c) else (do
        b
        c)) s = .ok () sm ∧ d sm = .ok () s' := by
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

open HandlerAuto SymExec in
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
        if ix.len ≥ 26 then s.readU64 (ix.ptr + 18) else 0⟩ := by
  unfold handleInitPool at hRun
  obtain ⟨_, _, hp, h⟩ := (do_bind_ok_iff ..).mp hRun
  rw [hParse] at hp
  cases hp
  dsimp only at h
  svm_peel_fast h
  replace h := peel_optLoad h
  replace h := peel_optLoadU8 h
  svm_peel_fast h
  obtain ⟨sm, hSys, h⟩ := initSystemCalls_split h
  obtain ⟨_, s0, hZero, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨_, _, hMagic, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨_, _, hBump, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨_, _, hKind, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨_, _, hCd, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨_, _, hTotal, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨_, _, hDelay, h⟩ := (do_bind_ok_iff ..).mp h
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
  obtain ⟨rPerc, wPerc⟩ := InsPoolHeader.read_after_copy_percProg _ _ _ _ hPool
    (hp.field hPool (by decide)) (Nat.le_of_lt hp.1.2) hPerc
  obtain ⟨rDex, wDex⟩ := InsPoolHeader.read_after_copy_dex _ _ _ _ hPool
    (hd.field hPool (by decide)) (Nat.le_of_lt hd.1.2) hDex
  obtain ⟨rMarket, wMarket⟩ := InsPoolHeader.read_after_copy_market _ _ _ _ hPool
    (hm.field hPool (by decide)) (Nat.le_of_lt hm.1.2) hMarket
  obtain ⟨rMint, _⟩ := InsPoolHeader.read_after_copy_quoteMint _ _ _ _ hPool
    (hq.field hPool (by decide)) (Nat.le_of_lt hq.1.2) hMint
  have lift {off width : Ptr} {sa sb : SvmState}
      (hf : off.toNat + width.toNat ≤ InsPoolHeader.size.toNat)
      (hw : StructMemWrites (AccountView.dataPtr pool) [⟨off, width⟩] sa sb) :
      StructMemWrites (AccountView.dataPtr pool) [⟨0, InsPoolHeader.size⟩] sa sb :=
    hw.weaken_spans fun x ⟨g, hg, hin⟩ => by
      simp only [List.mem_singleton] at hg
      subst g
      have hx : (AccountView.dataPtr pool + off).toNat =
          (AccountView.dataPtr pool).toNat + off.toNat := by
        have hNW : (AccountView.dataPtr pool).toNat + off.toNat < 2 ^ 64 := by
          have := hPool.2
          omega
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt hNW]
      unfold inFieldSpan inSpan at hin
      dsimp only at hin
      exact ⟨⟨0, InsPoolHeader.size⟩, List.mem_singleton.mpr rfl, by
        unfold inFieldSpan inSpan
        dsimp only
        rw [u64_add_0]
        omega⟩
  have w0 : StructMemWrites (AccountView.dataPtr pool) [⟨0, InsPoolHeader.size⟩] sm s0 :=
    StructMemWrites.of_memStackOr_subset (MemStackOr.of_acc_writesWithin (WritesWithin.zeroWords
      (AccountView.dataPtr pool) 0 (InsPoolOff.size >>> 3) (by
        rw [u64_add_0]
        exact Nat.le_of_lt hPool.2) (by decide)) hZero) fun x hin =>
        ⟨⟨0, InsPoolHeader.size⟩, List.mem_singleton.mpr rfl, by
          unfold inSpanNat at hin
          unfold inFieldSpan inSpan
          dsimp only
          rw [u64_add_0] at hin ⊢
          exact hin⟩
  have w6 := (((((w0.trans (lift (by decide) wMagic)).trans (lift (by decide) wBump)).trans
    (lift (by decide) wKind)).trans (lift (by decide) wCd)).trans
    (lift (by decide) wTotal)).trans (lift (by decide) wDelay)
  have w7 := w6.trans (lift (by decide) wPerc)
  have w8 := w7.trans (lift (by decide) wDex)
  have w9 := w8.trans (lift (by decide) wMarket)
  have keyAt {t : SvmState}
      (wt : StructMemWrites (AccountView.dataPtr pool) [⟨0, InsPoolHeader.size⟩] sm t)
      {a : AccountView} (ha : a ∈ [perc, dex, mkt, mint]) :
      readPubkey t (AccountView.keyPtr a) = readPubkey s (AccountView.keyPtr a) := by
    have hk := hKeys a ha
    have he := readPubkey_eq_of_structWrites_disj hk.1 hPool
      (fun g hg => by
        simp only [List.mem_singleton] at hg
        rw [hg]
        decide) (spansDisjoint_symm hk.2) wt
    exact he.trans (hSystem sm hSys a ha)
  change InsPoolHeader.read sWritten _ = _
  rw [rMint, rMarket, rDex, rPerc, rDelay, rTotal, rCd, rKind, rBump, rMagic,
    keyAt w6 (by simp), keyAt w7 (by simp), keyAt w8 (by simp), keyAt w9 (by simp)]

/-! ### Compiled deposits and withdrawals -/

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
  rcases ha with ⟨hp, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rcases hb with ⟨hp', _, _, h1', h2', h3', h4', h5', h6', h7', h8', h9'⟩
  simp only [hp, SvmStep.ok.injEq, Prod.mk.injEq] at hp'
  rcases hp' with ⟨⟨e1, e2, e3, e4⟩, -⟩
  subst e1 e2 e3 e4
  cases h1.symm.trans h1'
  cases h2.symm.trans h2'
  cases h3.symm.trans h3'
  cases h4.symm.trans h4'
  cases h5.symm.trans h5'
  cases h6.symm.trans h6'
  cases h7.symm.trans h7'
  cases h8.symm.trans h8'
  cases h9.symm.trans h9'
  rfl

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
  exact ⟨⟨n, pool, receipt, owner, dex, market, tok, mint, vault, tokProg, core, ix, prog⟩,
    ⟨hParse, hCount, hLen, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hActive, hCap, hSigner⟩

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
  rcases hMint with ⟨hZero, _, hMint, hTotal, _, _⟩ | ⟨hTotalPos, hNav, hPos, hMint, hTotal, _⟩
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

theorem insModule_withdraw_share_burn {input : Ptr} {s s' : SvmState}
    (hStack : 888 < s.stackSp.toNat) (hStackHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (hRun : handleWithdraw input s = .ok () s') :
    InsWithdrawSpec input s s' := by
  obtain ⟨n, pool, receipt, owner, dex, market, tok, mint, vault, tokProg, core, ix, prog,
    hParse, hCount, hLen, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    _, _, _, _, _, _, _, _, _, hRef⟩ := compiled_insWithdraw_refines_insPoolStep hStack hStackHi hK hRun
  refine ⟨⟨n, pool, receipt, owner, dex, market, tok, mint, vault, tokProg, core, ix, prog⟩,
    ⟨hParse, hCount, hLen, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩,
    fun hOwner hLen hMagic hLayout hCore => ?_⟩
  obtain ⟨pw, hBurn, hShares, hLe, _, hCooldown, ⟨hPriceLe, hPriceEq, _⟩, hPay, hCash, _, hTotal, _, hRec, _⟩ :=
    hRef hOwner hLen hMagic hLayout hCore
  exact ⟨hBurn, hShares, hLe, hCooldown,
    SharePool.redemptionOf_le_nav _ _ _ (by omega) (Nat.le_trans hShares hLe), hRec, hTotal, pw.toNat,
    hPriceLe, hPriceEq, hCash⟩

theorem insModule_close_requires_empty_receipt {input : Ptr} {s s' : SvmState}
    (h : handleCloseReceipt input s = .ok () s') :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, prog) s ∧
      AccountView.isSigner owner s = .ok true s ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = 0 := by
  obtain ⟨receipt, owner, ix, prog, hp, hs, _, _, hOwner, hEmpty, _⟩ := compiled_closeReceipt_auth h
  exact ⟨receipt, owner, ix, prog, hp,
    by rw [AccountView.isSigner, bind_ok_iff]
       exact ⟨_, s, (rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩, (pure_ok_iff ..).mpr ⟨(bne_iff_ne.mpr hs).symm, rfl⟩⟩,
    hOwner, hEmpty⟩

theorem insModule_deposit_withdraw_share_conserved
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {cpi : VerifyCpiHandler} {sPost : SvmState} (hb : AgaveTxBounds c metas signers ix)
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
        ((txAccSpecs c metas signers)[j]'(txAccSpecs_length c metas signers ▸ hj)).isDup = false →
        ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) (48 + old.data.size) x →
          sPost.mem x = (serializeTxWithCpi c metas signers ix progId cpi).mem x) →
      (commitTx c metas signers sPost).accts k = some old) :=
  ⟨hRun.elim (fun ⟨hLo, hHi, hK, h⟩ => Or.inl (insModule_deposit_share_mint hLo hHi hK h))
      (fun ⟨hLo, hHi, hK, h⟩ => Or.inr (insModule_withdraw_share_burn hLo hHi hK h)),
   fun _ h => commitTx_readOnly_eq c metas signers sPost h,
   fun k old hOld hFrame => commitTx_acct_unchanged_of_mem_agree c metas signers ix progId sPost k old hb hOld hFrame⟩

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
    (mint * (cash + fronted) * (10_000 - cap)) / (10_000 * total) ≤ redemptionOf mint finalTotal finalCash := by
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
    (if total = 0 then cash + fronted + amount else total + insDepositMintNat total (cash + fronted) amount)
    at hPostTotal
  rw [ite_eq_right (Nat.ne_of_gt hTotal), hPrice] at hPostTotal
  change (s'.readU64 (m + MktOff.insurance)).toNat = cash + amount at hPostCash
  change (s'.readU64 (m + MktOff.insFronted)).toNat = fronted at hPostFronted
  rw [hPostCash, hPostFronted, hPostTotal] at hTail
  have hTrace := (InsPoolTrace.single (.deposit cash fronted total amount false hNav)).trans
    (combinedInsTrace_refines_insPoolTrace hTail (fun hr => by cases hr))
  obtain ⟨b, hb, _, hCap, _⟩ := insModule_deposit_fresh_receipt_requires_signer ⟨by omega, hStackHi⟩ hK hRun
  cases hp.unique hb
  obtain ⟨hFinal, _, hPay, _⟩ :=
    insModule_late_depositor_unconditional_cash_floor (amount := amount) hBps hCap hTotal hNav hTrace
  exact ⟨hMint, hFinal, hPay⟩

/-! ### Directed rounding and solvency -/

theorem compiled_floor_rounding {a b d q : UInt64} {s s' : SvmState}
    (hStack : 8 ≤ s.stackSp.toNat) (h : Math.mulDiv64 a b d s = .ok q s') :
    q.toNat * d.toNat ≤ a.toNat * b.toNat ∧ a.toNat * b.toNat < (q.toNat + 1) * d.toNat ∧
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
    a.toNat * b.toNat ≤ q.toNat * d.toNat ∧ q.toNat * d.toNat < a.toNat * b.toNat + d.toNat ∧
    (a.toNat * b.toNat % d.toNat ≠ 0 → a.toNat * b.toNat < q.toNat * d.toNat) := by
  obtain ⟨hd, hq, _, _⟩ := Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ hStack h
  rw [hq]
  have ⟨hLower, hUpper⟩ := ceilMulDiv_exact_sandwich a.toNat b.toNat d.toNat hd
  exact ⟨hLower, hUpper, fun hRem => Nat.lt_of_le_of_ne hLower fun he => hRem (by rw [he, Nat.mul_mod_left])⟩

theorem compiled_margin_rounds_up {eff mark bps q : UInt64} {s s' : SvmState}
    (hStack : StackRoom s 16) (h : Core.Kernels.computeMarginReq eff mark bps s = .ok q s') :
    eff.toNat * mark.toNat * bps.toNat ≤ q.toNat * (POS_SCALE.toNat * BPS_DEN.toNat) := by
  rw [(Core.Kernels.Specs.computeMarginReq_spec hStack h).1]
  unfold Core.Kernels.Specs.marginReqNat
  split
  · rename_i hz
    simp [hz]
  · exact ceilMulDiv_chained_ge _ _ _ _ _ (by decide) (by decide)

theorem compiled_loss_rounding {a b d q : UInt64} {s s' : SvmState} (hd : 0 < d.toNat)
    (hStack : StackRoom s 8) (h : Core.Kernels.mulDiv64CeilSat a b d s = .ok q s') :
    q.toNat = min (2 ^ 64 - 1) (ceilMulDiv a.toNat b.toNat d.toNat) ∧
    (ceilMulDiv a.toNat b.toNat d.toNat ≤ 2 ^ 64 - 1 → a.toNat * b.toNat ≤ q.toNat * d.toNat) :=
  let hq := (Core.Kernels.Specs.mulDiv64CeilSat_spec hd hStack h).1
  ⟨hq, fun hFit => by
    simp only [ceilMulDiv, ceilDiv] at hFit
    rw [hq, Nat.min_eq_right hFit]
    exact ceilMulDiv_mul_ge _ _ _ hd⟩

theorem compiled_gain_rounding {a b d q : UInt64} {s s' : SvmState} (hd : 0 < d.toNat)
    (hStack : StackRoom s 8) (h : Core.Kernels.mulDiv64Sat a b d s = .ok q s') :
    q.toNat = min (2 ^ 64 - 1) (floorMulDiv a.toNat b.toNat d.toNat) ∧
    q.toNat * d.toNat ≤ a.toNat * b.toNat :=
  let hq := (Core.Kernels.Specs.mulDiv64Sat_spec hd hStack h).1
  ⟨hq, hq ▸ Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) (floorMulDiv_mul_le _ _ _ hd)⟩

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

theorem rounded_losses_cover_gains (winners losers : List Nat) (winRate lossRate scale : Nat)
    (hScale : 0 < scale) (hCover : winners.sum * winRate ≤ losers.sum * lossRate) :
    (winners.map (fun shares => mulDivNat shares winRate scale)).sum ≤
      (losers.map (fun shares => mulDivCeilNat shares lossRate scale)).sum :=
  Nat.le_of_mul_le_mul_right (Nat.le_trans (sum_mulDivNat_le winners winRate scale)
    (Nat.le_trans hCover (sum_le_mulDivCeilNat losers lossRate scale hScale))) hScale

theorem rounded_oracle_payments_zero_sum (scale oiWin oiLose rawWin rawLose delta : Nat)
    (hScale : 0 < scale) (hOi : oiWin ≤ oiLose) (hLose : 0 < rawLose) :
    let winRate := payStepWinDelta scale ADL_ONE.toNat oiWin rawWin delta
    let lossRate := payStepLoseDelta scale oiLose rawLose delta
    ∀ winners losers : List Nat, winners.sum ≤ rawWin → rawLose ≤ losers.sum →
      (winners.map (fun b => mulDivNat b winRate (POS_SCALE.toNat * scale))).sum ≤
      (losers.map (fun b => mulDivCeilNat b lossRate (POS_SCALE.toNat * scale))).sum :=
  (payStep_asymmetric_zero_sum scale ADL_ONE.toNat POS_SCALE.toNat oiWin oiLose rawWin rawLose
    delta hScale (by decide) (by decide) hOi hLose).2.2

theorem rounded_payouts_le_realized_pool (claims : List Nat) (realizedPool total : Nat)
    (ht : 0 < total) (hClaims : claims.sum ≤ total) :
    (claims.map (fun claim => mulDivNat claim realizedPool total)).sum ≤ realizedPool :=
  SharePool.redemptionOf_sum_le_nav claims total realizedPool ht hClaims

theorem rounded_transfer_preserves_vault_bound (C I R F B V debit credit : Nat)
    (hSolvent : C + I + R + F + B ≤ V) (hDebit : debit ≤ C) (hCredit : credit ≤ debit) :
    (C - debit) + I + (R + credit) + F + B ≤ V := by
  have := two_bucket_transfer C R debit hDebit
  omega

theorem compiled_loss_preserves_vault_bound {d m p lp : Ptr} {s s' : SvmState}
    {pnl loss : UInt64} {allowBankrupt : Bool} {ret : UInt64 × UInt64}
    (hFrame : Core.Kernels.Specs.Frame d m p lp)
    (hRun : Core.Kernels.settleFirewallLoss d m p lp pnl loss allowBankrupt s = .ok ret s')
    (hSolvent : Core.Kernels.Specs.bucketSum (Dex.read s d) ≤ (Dex.read s d).vaultBalance.toNat) :
    Core.Kernels.Specs.bucketSum (Dex.read s' d) ≤ (Dex.read s' d).vaultBalance.toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, ctx, _, _, _, hV, _, _, hBuckets, _⟩ :=
    Core.Kernels.Specs.settleFirewallLoss_spec hFrame pnl loss allowBankrupt s s' ret rfl rfl rfl rfl hRun
  rw [ctx.rd, hBuckets, hV]
  exact hSolvent

end Percolator.Verify.TypedModuleMathAndIns
