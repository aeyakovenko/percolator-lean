import Percolator.Incentives.Proofs.IncentivesPdaBind
import Percolator.Incentives.Abi.Incentives

/-!
# Percolator.Incentives.Proofs.IncentivesLiveCap

Live-chain universal `GlobalIssuanceCap` proof and concrete 2-target live-chain `*NV` witness
(`GlobalIssuanceCapNV`) with real SHA-256/Ed25519 off-curve PDAs.
-/
namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit
open Percolator Percolator.IncentivesModule
open Percolator.Incentives.Audit Percolator.Incentives.Abi
open Percolator.Verify.AbstractIncentivesSpecs

private theorem sum_map_eq_of_mem {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) : (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem globalIssuanceCap_proved : GlobalIssuanceCap := by
  intro c cfgKey epoch pools cfg hSum hResLe base bps hBps budget hPools
  have hBps10 : bps.toNat ≤ 10_000 := hBps
  have hBaseLe : base ≤ cfg.terminalEpochMint.toNat := Nat.min_le_left _ _
  have hBudLe : budget ≤ base := Kit.mul_bps_div_le hBps10
  have hRes10 : (pools.map fun tp => tgtBound (tgtOf c tp.1)).sum ≤ 10_000 := Nat.le_trans hSum hResLe
  let targets := pools.map fun tp => tgtOf c tp.1
  have hTgtSum : (targets.map tgtBound).sum ≤ 10_000 := by
    simpa only [targets, List.map_map, Function.comp_def] using hRes10
  have hEffLe : (targets.map fun t =>
      (effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch).toNat).sum ≤ 10_000 :=
    Nat.le_trans (incentives_effective_weights_le_reserve targets epoch) hTgtSum
  have hCapFormulaSum : (pools.map fun tp =>
      budget * (effValue (tgtOf c tp.1).activeWeight (tgtOf c tp.1).pendingWeight
        (tgtOf c tp.1).pendingActivateEpoch epoch).toNat / 10_000).sum ≤ budget := by
    have h1 := incentives_global_epoch_cap_conserved cfg.initEpochMint.toNat cfg.rampStep.toNat
      cfg.terminalEpochMint.toNat bps.toNat epoch.toNat
      (targets.map fun t => (effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch).toNat)
      hEffLe hBps10
    simpa [targets, List.map_map, Function.comp_def, targetEpochCapNat, effectiveEpochMintNat,
      baseEpochMintNat, incBaseMint, budget, base] using h1.1
  have hCapEq : (pools.map fun tp => (poolOf c tp.2).epochMintCap.toNat).sum =
      (pools.map fun tp =>
        budget * (effValue (tgtOf c tp.1).activeWeight (tgtOf c tp.1).pendingWeight
          (tgtOf c tp.1).pendingActivateEpoch epoch).toNat / 10_000).sum :=
    sum_map_eq_of_mem pools _ _ fun tp htp => (hPools tp htp).2.2.2.2.1
  have hCapSum : (pools.map fun tp => (poolOf c tp.2).epochMintCap.toNat).sum ≤ budget :=
    hCapEq ▸ hCapFormulaSum
  have hMintLeCap : (pools.map fun tp => (poolOf c tp.2).totalMinted.toNat).sum ≤
      (pools.map fun tp => (poolOf c tp.2).epochMintCap.toNat).sum :=
    Kit.sum_map_le pools fun tp htp => (hPools tp htp).2.2.2.2.2
  have hMintLeBud : (pools.map fun tp => (poolOf c tp.2).totalMinted.toNat).sum ≤ budget :=
    Nat.le_trans hMintLeCap hCapSum
  exact ⟨hCapSum, hBudLe, hBaseLe, hMintLeBud,
    Nat.le_trans hMintLeBud (Nat.le_trans hBudLe hBaseLe)⟩

/-! ### Live 2-Target Chain Fixture & Non-Vacuity Witness (`GlobalIssuanceCapNV`) -/

private abbrev incVaultKey2 : Pubkey := ⟨213, 0, 0, 0⟩
private abbrev incTargetKey2 : Pubkey :=
  ⟨18420549799958814560, 16766492792346136177, 13673944962465025418, 14223400284670368459⟩
private abbrev incPoolKey2 : Pubkey :=
  ⟨15763705388232922200, 7156108792711241273, 10661453875050057947, 11172038055016588947⟩

private def mkTarget2Acct (actW pendW pendEp : UInt64) : ChainAcct :=
  ⟨incTargetKey2, incPid, 1_000_000,
    patchFieldList IncentiveTarget.size.toNat
      [ (0, u32ToLeBytes INC_TARGET_MAGIC), (4, [0]),
        (8, pubkeyToBytes incCfgKey), (40, pubkeyToBytes incVaultKey2),
        (72, pubkeyToBytes incVaultProgKey), (104, u64ToLeBytes actW),
        (112, u64ToLeBytes pendW), (120, u64ToLeBytes pendEp) ],
    false⟩

private def mkPool2Acct (epoch cap totalScore totalMinted : UInt64) : ChainAcct :=
  ⟨incPoolKey2, incPid, 1_000_000,
    patchFieldList EpochPool.size.toNat
      [ (0, u32ToLeBytes INC_POOL_MAGIC), (8, pubkeyToBytes incCfgKey),
        (40, u64ToLeBytes epoch), (48, u64ToLeBytes cap),
        (56, u64ToLeBytes totalScore), (64, u64ToLeBytes totalMinted),
        (72, pubkeyToBytes incTargetKey2) ],
    false⟩

private def cfgLiveCap : ChainAcct :=
  mkCfgAcct 1_000 100 10_000 10 100 2 16 10_000 0 0 2 0 8_000

private def cLiveCap : Chain := WitnessAuto.mkChain 115
  [ cfgLiveCap,
    mkTargetAcct 5_000 0 0, mkPoolAcct 0 500 1_000 300,
    mkTarget2Acct 3_000 0 0, mkPool2Acct 0 300 1_000 250 ]

private def liveCapPools : List (Pubkey × Pubkey) :=
  [(incTargetKey, incPoolKey), (incTargetKey2, incPoolKey2)]

private theorem liveCap_pda_t1 :
    tryFindPda (u32ToLeBytes TAG_INC_TARGET ++ pubkeyToBytes incCfgKey ++ pubkeyToBytes incVaultKey)
      (pubkeyToBytes incPid) = some (pubkeyToBytes incTargetKey, 255) := by
  decide +kernel

private theorem liveCap_pda_p1 :
    tryFindPda (u32ToLeBytes TAG_INC_POOL ++ pubkeyToBytes incTargetKey ++ u64ToLeBytes 0)
      (pubkeyToBytes incPid) = some (pubkeyToBytes incPoolKey, 255) := by
  decide +kernel

private theorem liveCap_pda_t2 :
    tryFindPda (u32ToLeBytes TAG_INC_TARGET ++ pubkeyToBytes incCfgKey ++ pubkeyToBytes incVaultKey2)
      (pubkeyToBytes incPid) = some (pubkeyToBytes incTargetKey2, 254) := by
  decide +kernel

private theorem liveCap_pda_p2 :
    tryFindPda (u32ToLeBytes TAG_INC_POOL ++ pubkeyToBytes incTargetKey2 ++ u64ToLeBytes 0)
      (pubkeyToBytes incPid) = some (pubkeyToBytes incPoolKey2, 253) := by
  decide +kernel

theorem globalIssuanceCap_nv_proved : GlobalIssuanceCapNV := by
  refine ⟨cLiveCap, incPid, incCfgKey, 0, liveCapPools,
    by decide, by decide, by decide, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro tp htp
  simp only [liveCapPools, List.mem_cons, List.not_mem_nil, or_false] at htp
  rcases htp with rfl | rfl
  · have hTk : (tgtOf cLiveCap incTargetKey).targetKey = incVaultKey := by decide +kernel
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel,
      hTk ▸ isCanonicalIncPda_of_tryFind liveCap_pda_t1,
      isCanonicalIncPda_of_tryFind liveCap_pda_p1,
      by decide +kernel, by decide +kernel⟩
  · have hTk : (tgtOf cLiveCap incTargetKey2).targetKey = incVaultKey2 := by decide +kernel
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel,
      hTk ▸ isCanonicalIncPda_of_tryFind liveCap_pda_t2,
      isCanonicalIncPda_of_tryFind liveCap_pda_p2,
      by decide +kernel, by decide +kernel⟩

end Percolator.Incentives.Proofs
