/- Insurance share pricing, Core market transitions and compiled handler contracts. -/
import Percolator.Verify.TypedInsuranceSpecs
import Percolator.Verify.TypedVaultSpecs
import Percolator.Verify.TypedSimpleSpecs

namespace Percolator.Verify.TypedModuleMathAndIns

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs
open InsuranceModule TypedInsuranceSpecs
open SharePool
open SharePoolMath (first_deposit_dead_shares_lock)

theorem first_ins_deposit_locks_donation (donation amount : Nat)
    (h : DEAD_INS_SHARES.toNat < amount) :
    let S := donation + amount
    let mint := insDepositMintNat 0 donation amount
    0 < mint ∧ DEAD_INS_SHARES.toNat ≤ S - mint ∧ redemptionOf mint S S = mint := by
  have lock := first_deposit_dead_shares_lock donation amount _ h
  change 0 < amount - DEAD_INS_SHARES.toNat ∧ _ ≤ donation + amount - (amount - DEAD_INS_SHARES.toNat) ∧ _
  exact ⟨Nat.sub_pos_of_lt h, by omega, lock.1⟩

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
  | @snoc pre post _ step ih =>
    rcases pre with ⟨I, F, S, res⟩
    rcases post with ⟨J, G, T, res'⟩
    obtain ⟨hS, hNav, hCash⟩ := ih
    dsimp only at hS hNav hCash ⊢
    cases step with
    | deposit _ _ _ amount _ hn =>
      have ⟨hN, hC⟩ := deposit_at_combined_nav_preserves_both I F S amount hn hS
      rw [Nat.add_right_comm I F amount] at hN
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
      rw [hEq] at hFloor ⊢
      refine ⟨hS, fun _ => hNav rfl, ?_⟩
      have hBase := Nat.mul_le_mul_right (10_000 - cap) (hNav rfl)
      exact Nat.le_trans (by simpa only [Nat.mul_right_comm _ _ (10_000 - cap)] using hBase)
        (Nat.mul_le_mul_right total hFloor)
    | repay _ _ _ rep _ hLe =>
      have hEq : I + rep + (F - rep) = I + F := by omega
      exact ⟨hS, fun hR => hEq ▸ hNav hR,
        cashStep hS hCash (Nat.mul_le_mul_right _ (Nat.le_add_right _ rep))⟩
    | resolveSweep => exact ⟨hS, fun hR => Bool.noConfusion hR, hCash⟩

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
  intro minted
  have rounded := (floorMulDiv_exact_sandwich amount total (cash + fronted) hNav).2
  change amount * total < (minted + 1) * (cash + fronted) at rounded
  have backed : ((cash + fronted) * (10_000 - cap)) * finalTotal ≤ finalCash * (10_000 * total) := by
    simpa only [Nat.mul_assoc] using hf
  refine ⟨hp, hn, ?_, rounded, ?_⟩
  · simpa [redemptionOf, Nat.mul_assoc] using
      nav_monotone_implies_redemption_monotone minted (Nat.mul_pos (by decide) hTotal) hp backed
  · have := Nat.mul_le_mul_right finalTotal (Nat.mul_le_mul_left (10_000 - cap) (Nat.le_of_lt rounded))
    have := Nat.mul_le_mul_left minted backed
    grind only

/-! ### Committed market transitions for vault operations and open-PnL resolution -/

section CoreMktInsLaw

open Percolator.Verify.TypedVaultSpecs Percolator.Core.VaultOps
open Percolator.Verify.TypedSimpleSpecs (handleResolveMarket_spec)
open Percolator.Core.SimpleOps (handleResolveMarket)

/-- Every account key present before and after a transition satisfies `MktInsStepLaw`. -/
def CoreMktInsStep (progId : Pubkey) (signers : List Pubkey) (c c' : Chain) : Prop :=
  ∀ k m1 m2, c.accts k = some m1 → c'.accts k = some m2 → MktInsStepLaw progId signers m1 m2

/-- The market a Core vault handler rewrote is live before and after, and moves by `P`. -/
def CoreMktTouched (progId : Pubkey) (c c' : Chain) (P : ChainAcct → ChainAcct → Prop) : Prop :=
  ∃ k m1 m2, c.accts k = some m1 ∧ c'.accts k = some m2 ∧ isLiveMktAcct progId m1 ∧
    isLiveMktAcct progId m2 ∧ P m1 m2

private theorem law_keep {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (hS : acctMktStatus m2 = acctMktStatus m1) (hF : acctMktInsFronted m2 = acctMktInsFronted m1)
    (hI : (acctMktInsurance m1).toNat ≤ (acctMktInsurance m2).toNat) : MktInsStepLaw pid sg m1 m2 := by
  intro _ _
  dsimp only
  rw [hS, hF]
  exact ⟨id, fun h1 h2 => h2.resolve_left (not_not_intro h1),
    Or.inr ⟨fun _ => ⟨Nat.add_le_add_right hI _, Or.inl ⟨hI, Nat.le_refl _⟩⟩, fun _ _ => hI⟩⟩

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
  have hLe' := UInt64.le_iff_toNat_le.mp hLe
  rw [← hRd] at hLe'
  refine ⟨congrArg Market.insurance hR, congrArg Market.insFronted hR, congrArg Market.status hR,
    UInt64.lt_iff_toNat_lt.mp hPos, ?_⟩
  rw [congrArg Market.buffer hR, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLe')]
  exact Nat.sub_add_cancel hLe'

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

/-- The initialization prefix, including the conditional rent top-up. -/
def initSystemCalls (pool payer mkt sysProg : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) (bump : UInt8) (delay rent balance : UInt64) (kind : UInt8) : SolanaM Unit := do
  if balance < rent then
    CPI.systemTransfer sysProg payer pool (rent - balance)
  systemAllocateInsPoolSigned sysProg pool InsPoolOff.size (AccountView.keyPtr mkt) (ix.ptr + 2) delay bump
    (poolTag kind)
  systemAssignInsPoolSigned sysProg pool progId (AccountView.keyPtr mkt) (ix.ptr + 2) delay bump
    (poolTag kind)

private theorem splitSystemCalls {rent : Prop} [Decidable rent] {pay alloc assign tail : SolanaM Unit}
    {s t : SvmState} (run : (if rent then pay >>= fun _ => alloc >>= fun _ => assign >>= fun _ => tail
      else alloc >>= fun _ => assign >>= fun _ => tail) s = .ok () t) :
    ∃ u, (do
      if rent then pay
      alloc
      assign) s = .ok () u ∧ tail u = .ok () t := by
  have grouped : ((do
      if rent then pay
      alloc
      assign) >>= fun _ => tail) s = .ok () t := by
    split at run <;> rename_i cost
    all_goals simpa only [cost, ↓reduceIte, pure_bind, bind_assoc] using run
  obtain ⟨⟨⟩, u, calls, next⟩ := (bind_ok_iff ..).mp grouped
  exact ⟨u, calls, next⟩

/-- Initialization binds the four authority keys and the pre-state market ID. -/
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
  svm_symexec hRun
  rw [hParse] at hparse
  cases hparse
  replace hRun := peel_optLoadU8 (peel_optLoad hRun)
  svm_symexec hRun
  obtain ⟨sm, hSys, h⟩ := splitSystemCalls hRun
  have keys := hSystem sm hSys
  simp only [bind_ok_iff] at h
  obtain ⟨⟨⟩, _, hz, ⟨⟩, _, w1, ⟨⟩, _, w2, ⟨⟩, _, w3, ⟨⟩, _, w4, ⟨⟩, _, w5, ⟨⟩, _, w6, ⟨⟩, filled, w7,
    ⟨⟩, _, hPerc, ⟨⟩, _, hDex, ⟨⟩, _, hMarket, ⟨⟩, sWritten, hMint, h⟩ := h
  simp only [storeU8_ok_iff, storeU32_ok_iff, storeU64_ok_iff] at w1 w2 w3 w4 w5 w6 w7
  have fillFrame : memEqOutside filled.mem sm.mem (inSpan pool.dataPtr InsPoolHeader.size) := by
    have zero := (InsPoolHeader.zeroInit _ hPool hz).2.1
    svm_frame_close
  simp only [InsPoolOff.magic, InsPoolOff.bump, InsPoolOff.poolKind, InsPoolOff.cooldownSlots,
    InsPoolOff.totalShares, InsPoolOff.withdrawDelaySlots, InsPoolOff.marketId] at w1 w2 w3 w4 w5 w6 w7
  have record : InsPoolHeader.read filled pool.dataPtr = { InsPoolHeader.zero with
      magic := MAGIC_INS_POOL, bump := s.readU8 (ix.ptr + 1)
      poolKind := if ix.len ≥ 27 then s.readU8 (ix.ptr + 26) else 0
      cooldownSlots := s.readU64 (ix.ptr + 2), totalShares := 0
      withdrawDelaySlots := if ix.len ≥ 26 then s.readU64 (ix.ptr + 18) else 0
      marketId := s.readU64 (mkt.dataPtr + MktOff.marketId) } := by svm_struct_update
  unfold log64 sysLog64 at h
  cases h
  have original (a) (ha : a ∈ [perc, dex, mkt, mint]) : readPubkey filled a.keyPtr = readPubkey s a.keyPtr :=
    (readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt (hKeys a ha).1.2) fillFrame
      (WireAuto.CpiBufAuto.Avoids.span (spansDisjoint_symm (hKeys a ha).2))).trans (keys a ha)
  have copy {u v off} {a : AccountView} (ha : a ∈ [perc, dex, mkt, mint])
      (run : pubkeyCopy (pool.dataPtr + off) a.keyPtr u = .ok () v) (fit : off.toNat + 32 ≤ InsPoolHeader.size.toNat)
      (keys : ∀ a ∈ [perc, dex, mkt, mint], readPubkey u a.keyPtr = readPubkey s a.keyPtr) :
      v = writePubkey u (pool.dataPtr + off) (readPubkey s a.keyPtr) ∧
        ∀ a ∈ [perc, dex, mkt, mint], readPubkey v a.keyPtr = readPubkey s a.keyPtr := by
    have bound := (hPool.field_noWrap fit).2.1
    refine ⟨(keys a ha) ▸ (pubkeyCopy_ok_iff _ _ _ _ (spansDisjoint_sub_left hPool fit (hKeys a ha).2)
      bound (Nat.le_of_lt (hKeys a ha).1.2)).mp run, fun k hk => ?_⟩
    exact (readPubkey_eq_of_structWrites_disj (hKeys k hk).1 hPool
      (by simpa only [List.mem_singleton, forall_eq, UInt64.reduceToNat] using fit) (spansDisjoint_symm (hKeys k hk).2)
      (StructMemWrites.pubkeyCopy bound run)).trans (keys k hk)
  obtain ⟨wp, kp⟩ := copy (by simp) hPerc (by decide) original
  obtain ⟨wd, kd⟩ := copy (by simp) hDex (by decide) kp
  obtain ⟨wm, km⟩ := copy (by simp) hMarket (by decide) kd
  obtain ⟨wq, _⟩ := copy (by simp) hMint (by decide) km
  change InsPoolHeader.read sWritten _ = _
  rw [(InsPoolHeader.read_after_set_quoteMint _ _ _ _ hPool ((storePubkeyAt_ok_iff ..).mpr wq)).1,
    (InsPoolHeader.read_after_set_market _ _ _ _ hPool ((storePubkeyAt_ok_iff ..).mpr wm)).1,
    (InsPoolHeader.read_after_set_dex _ _ _ _ hPool ((storePubkeyAt_ok_iff ..).mpr wd)).1,
    (InsPoolHeader.read_after_set_percProg _ _ _ _ hPool ((storePubkeyAt_ok_iff ..).mpr wp)).1]
  rw [record]

/-! ### Compiled deposits and withdrawals -/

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

/-- A successful deposit credits the same mint to the target receipt and to
    total shares. On the first deposit, total shares also include the locked
    shares and any pre-existing backing. -/
theorem insModule_deposit_share_mint {input : Ptr} {s s' : SvmState}
    (hStack : 672 < s.stackSp.toNat) (hStackHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (hRun : handleDeposit input s = .ok () s') :
    InsDepositSpec input s s' := by
  obtain ⟨a, parsed, facts⟩ := depositSpec_of_run hStack hStackHi hK hRun
  exact ⟨a, parsed, fun layout core => (facts layout core).1⟩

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
  change (s'.readU64 (p + InsPoolOff.totalShares)).toNat =
    (if total = 0 then cash + fronted + amount else total + insDepositMintNat total (cash + fronted) amount)
    at hPostTotal
  simp only [insDepositMintNat, Nat.ne_of_gt hTotal, ite_false] at hMint hPostTotal
  split at hMint
  · exact False.elim (Nat.not_lt_zero _ hMint)
  rename_i hNav
  simp only [hNav, ite_false] at hPostTotal
  rw [hPostCash, hPostFronted, hPostTotal] at hTail
  have hTail' := combinedInsTrace_refines_insPoolTrace hTail (fun hr => by cases hr)
  have hTrace := (InsPoolTrace.single (.deposit cash fronted total amount false (Nat.pos_of_ne_zero hNav))).trans hTail'
  have hs : StackRoom s 16 := ⟨by omega, hStackHi⟩
  obtain ⟨b, hb, _, hCap, _⟩ := insModule_deposit_fresh_receipt_requires_signer hs hK hRun
  cases hp.unique hb
  obtain ⟨hFinal, _, hPay, _⟩ :=
    insModule_late_depositor_unconditional_cash_floor (amount := amount) hBps hCap hTotal
      (Nat.pos_of_ne_zero hNav) hTrace
  exact ⟨hMint, hFinal, hPay⟩

end Percolator.Verify.TypedModuleMathAndIns
