import Percolator.Insurance.Abi.InsuranceCpi
import Percolator.Insurance.Proofs.DepositFrame
import Percolator.Insurance.Proofs.DepositWorks

/-!
# Percolator.Insurance.Proofs.DepositWitness

Op 1 `Deposit`: deposits of 5,000 units that work, and two that are refused (`DepositWorks`).
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.DepositWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Svm.WitnessKit
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Deposit
open DepositRun DepositStages DepositPayment DepositWorks CallForward
open Percolator.Insurance.Audit Percolator.Insurance.Abi

/-- A buffer pool without shares, whose market already holds 500 units, and a receipt that was never used. -/
def firstAccts : List ChainAcct :=
  [ ⟨insInstantPoolKey, insPid, insPoolRent, patchFieldList InsPoolOff.size.toNat
      [ (InsPoolOff.magic.toNat, u32ToLeBytes MAGIC_INS_POOL)
      , (InsPoolOff.poolKind.toNat, [1])
      , (InsPoolOff.percolatorProg.toNat, pubkeyToBytes insCoreProgKey)
      , (InsPoolOff.dex.toNat, pubkeyToBytes insDexKey)
      , (InsPoolOff.market.toNat, pubkeyToBytes insMktKey)
      , (InsPoolOff.quoteMint.toNat, pubkeyToBytes insMintKey)
      , (InsPoolOff.marketId.toNat, u64ToLeBytes insMktId) ], false⟩
  , ⟨insReceiptKey, insPid, 1_500_000, patchFieldList InsRecOff.size.toNat [], false⟩
  , mkSysAcct insOwnerKey 500_000
  , mkCpiDexAcct 0 10_000
  , ⟨insMktKey, insCoreProgKey, 2_000_000, patchFieldList MktOff.size.toNat
      [ (MktOff.magic.toNat, u32ToLeBytes MAGIC_MARKET)
      , (MktOff.dex.toNat, pubkeyToBytes insDexKey)
      , (MktOff.marketId.toNat, u64ToLeBytes insMktId)
      , (MktOff.buffer.toNat, u64ToLeBytes 500) ], false⟩
  , mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000
  , mkSplMintAcct insMintKey 6
  , mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000
  , mkSplProgAcct
  , mkCoreProgAcct ]

abbrev normal : Chain := cpiDepositZeroChain
abbrev fronted : Chain := cpiDepositFrontedChain
def first : Chain := mkInsChain 80 firstAccts

abbrev ix : ByteArray := depositIxMin 5000 1

abbrev paidFrom (payer : Pubkey) : List TxAccMeta :=
  depositMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey payer insMintKey insVaultKey
    splTokenProgId insCoreProgKey

theorem small_of {accts : List ChainAcct} {slot : UInt64} (h : ∀ a ∈ accts, a.data.size ≤ 10000) {k : Pubkey}
    {r : ChainAcct} (hAt : (mkInsChain slot accts).accts k = some r) : r.data.size ≤ 10000 := by
  simp only [mkInsChain, mkChain, Option.map_eq_some_iff] at hAt
  obtain ⟨⟨ek, ea⟩, hFind, rfl⟩ := hAt
  obtain ⟨orig, hOrig, hPair⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hFind)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
  exact h _ hOrig

theorem small {ch : Chain} (hCh : ch ∈ [normal, fronted, first]) {k : Pubkey} {r : ChainAcct}
    (h : ch.accts k = some r) : r.data.size ≤ 10000 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hCh
  rcases hCh with rfl | rfl | rfl
  all_goals
    refine small_of (fun a ha => ?_) h
    simp only [cpiLiquidityAccts, firstAccts, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct, mkSplTokAcct, mkSplMintAcct,
        mkSplProgAcct, mkCoreProgAcct, size_patchFieldList]
      decide

theorem bounds {ch : Chain} (hCh : ch ∈ [normal, fronted, first]) (payer : Pubkey) (sg : List Pubkey) :
    AgaveTxBounds ch (paidFrom payer) sg ix :=
  TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 10 ≤ _ by decide) (by decide) fun m _ => by
    unfold Chain.acctOrEmpty
    cases h : ch.accts m.key with
    | none => exact Nat.zero_le _
    | some r => exact Nat.le_trans (small hCh h) (by decide)

theorem names {ch : Chain} (hCh : ch ∈ [normal, fronted, first]) (sg : List Pubkey) :
    Named (bounds hCh insUserTokKey sg) insPid :=
  named_of_distinct (by decide) (by decide)

deriving instance DecidableEq for InsPoolView
deriving instance DecidableEq for DepositRead
deriving instance DecidableEq for DepositPlan
deriving instance DecidableEq for Except

/-- The deposit works if the checks pass, it has a price and the accounts carry the rights that Core is given. -/
theorem works {ch : Chain} (hCh : ch ∈ [normal, fronted, first]) {sg : List Pubkey} (seen : DepositRead)
    (plan : DepositPlan)
    (hChecks : (LeanSVM.Verify.VerifiedHandler.checkSpecs (l := 17) deposit.specs).eval (named (names hCh sg)) =
      .ok ())
    (hRead : depositRead.eval (named (names hCh sg)) = .ok seen)
    (hPrice : (depositPrice seen ch.slot).eval = .ok plan)
    (hCore : (named (names hCh sg)).key core = (DepositMeaning.poolOf (named (names hCh sg))).core)
    (hRights : ∀ e ∈ [(dex, true, false), (mkt, true, false), (owner, false, true), (src, true, false),
      (mint, false, false), (vault, true, false), (token, false, false)],
      ((named (names hCh sg)).acct e.1).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat ∧
        (e.2.1 = true → (named (names hCh sg)).writable e.1 = true ∧
          ((named (names hCh sg)).acct e.1).executable = false) ∧
        (e.2.2 = true → (named (names hCh sg)).key e.1 ∈ sg)) :
    insCpiOk ch insPid (paidFrom insUserTokKey) sg ix acceptAll = true := by
  obtain ⟨post, hOk⟩ := deposit_works (by decide) (by decide +kernel) (names hCh sg) (by decide)
    ((checkSpecs_eval_ok_iff (l := 17) deposit.specs _).mp hChecks) hRead hPrice hCore fun e he => by
      obtain ⟨size, write, sign⟩ := hRights e he
      exact ⟨(names hCh sg).full _, size, write, sign⟩
  exact congrArg HandlerContract.Contract.succeeded hOk

theorem normal_works : insCpiOk normal insPid (paidFrom insUserTokKey) [insOwnerKey] ix acceptAll = true :=
  works (.head _)
    { amount := 5000, minShares := 1, nav := 10_000, total := 2_000, shares := 1_000, oldMin := 1_000
      op := poolDepositOp 0, poolKey := insInstantPoolKey, ownerKey := insOwnerKey }
    { minted := 1_000, newTotal := 3_000, newShares := 2_000 } (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem first_works :
    insCpiOk first insPid (paidFrom insUserTokKey) [insOwnerKey, insReceiptKey] ix acceptAll = true :=
  works (.tail _ (.tail _ (.head _)))
    { amount := 5000, minShares := 1, nav := 500, total := 0, shares := 0, oldMin := 0
      op := poolDepositOp 1, poolKey := insInstantPoolKey, ownerKey := insOwnerKey }
    { minted := 4_000, newTotal := 5_500, newShares := 4_000 } (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem fronted_refused : insCpiOk fronted insPid (paidFrom insUserTokKey) [insOwnerKey] ix acceptAll = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hMs, _, _, _, _, _, _, hFront, _⟩ :=
    depositMintsProRata _ _ _ _ _ _ (bounds (.tail _ (.head _)) _ _) (by decide) (by decide +kernel) h
  simp only [paidFrom, depositMetas, List.cons.injEq] at hMs
  obtain ⟨rfl, _, _, _, rfl, _⟩ := hMs
  exact absurd (hFront (by decide +kernel)) (by decide +kernel)

theorem self_paid_refused : insCpiOk normal insPid (paidFrom insVaultKey) [insOwnerKey] ix acceptAll = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  obtain ⟨post, hRun⟩ := ok_run h
  obtain ⟨N, _⟩ := ran (bounds (.head _) insVaultKey [insOwnerKey]) (by decide) (by decide +kernel) hRun
  exact absurd N.distinct (by decide)

def attempt (ch : Chain) (hCh : ch ∈ [normal, fronted, first]) (payer : Pubkey) (sg : List Pubkey) :
    Percolator.Insurance.Audit.Deposit where
  c := ch
  pid := insPid
  sg := sg
  ix := ix
  cpi := acceptAll
  pool := ⟨insInstantPoolKey, true⟩
  receipt := ⟨insReceiptKey, true⟩
  owner := ⟨insOwnerKey, false⟩
  dex := ⟨insDexKey, true⟩
  mkt := ⟨insMktKey, true⟩
  src := ⟨payer, true⟩
  mint := ⟨insMintKey, false⟩
  vault := ⟨insVaultKey, true⟩
  token := ⟨splTokenProgId, false⟩
  core := ⟨insCoreProgKey, false⟩
  rest := []
  bounds := bounds hCh payer sg
  isDeposit := by decide +kernel

theorem ok_iff {ch : Chain} (hCh : ch ∈ [normal, fronted, first]) (payer : Pubkey) (sg : List Pubkey) :
    (attempt ch hCh payer sg).ok ↔ insCpiOk ch insPid (paidFrom payer) sg ix acceptAll = true := Iff.rfl

theorem depositWorks : Percolator.Insurance.Audit.Deposit.DepositWorks := by
  refine ⟨attempt normal (.head _) insUserTokKey [insOwnerKey],
    attempt fronted (.tail _ (.head _)) insUserTokKey [insOwnerKey],
    attempt normal (.head _) insVaultKey [insOwnerKey],
    attempt first (.tail _ (.tail _ (.head _))) insUserTokKey [insOwnerKey, insReceiptKey], ?_⟩
  refine ⟨(ok_iff ..).mpr normal_works, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    mt (ok_iff ..).mp (Bool.eq_false_iff.mp fronted_refused), ?_, ?_,
    mt (ok_iff ..).mp (Bool.eq_false_iff.mp self_paid_refused), (ok_iff ..).mpr first_works, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · simp only [attempt, Deposit.metas]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [attempt]
  · simp only [attempt, Deposit.metas, List.set]
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · change (InsReceiptView.readBytes (first.acctOrEmpty insReceiptKey).data).magic = 0
    decide +kernel
  · decide +kernel
  · decide +kernel

end Percolator.Insurance.Proofs.DepositWitness
