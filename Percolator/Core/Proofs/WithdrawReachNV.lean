import Percolator.Core.Proofs.WithdrawReachNVStep1
import Percolator.Core.Proofs.WithdrawReachNVStep2
import Percolator.Core.Proofs.WithdrawReachNVStep3
import Percolator.Core.Proofs.WithdrawReachNVStep4
import Percolator.Core.Proofs.WithdrawReachNVStep5
import Percolator.Core.Proofs.WithdrawReachNVStep6
import Percolator.Core.Proofs.WithdrawReachNVStep7
import Percolator.Core.Proofs.WithdrawReachNVStep8

/-!
# Percolator.Core.Proofs.WithdrawReachNV

Non-vacuity for `WithdrawCollateralIMReachable` (#347): from genesis (`InitDex`) through
`CreateMarket`, two `InitPortfolio`, two `DepositCollateral` and an opening `Trade` to a portfolio
with one open leg, then `WithdrawCollateral`, all on the real `Percolator.Core.dispatch`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Percolator.Core.Proofs.WithdrawReachNV

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Proofs Percolator.Core.Abi

private abbrev Reach (c : Chain) : Prop :=
  CoreAuditReachable abiVaultPid abiDexKey abiVaultKey 255 (mk L0) c

private theorem reach_genesis : Reach (mk L1) := by
  have hFunds : ∀ a ∈ L0, a.lamports ≠ 0 ∧
      (a.owner = splTokenProgId → a.data.size = 165 → a.splIsNative ≠ 0 →
        a.splAmount < a.lamports) := by decide +kernel
  have hPre : ∀ a ∈ L0, a.key ≠ abiDexKey → a.owner = abiVaultPid →
      (Market.readBytes a.data).magic ≠ MAGIC_MARKET ∧
      (PortfolioHeader.readBytes a.data).magic ≠ MAGIC_PORTFOLIO := by decide +kernel
  have hMem : ∀ k a, (mk L0).accts k = some a → a ∈ L0 ∧ a.key = k := by
    intro k a h
    change L0.find? (fun a => a.key == k) = some a at h
    have hk := List.find?_some h
    exact ⟨List.mem_of_find?_eq_some h, beq_iff_eq.mp hk⟩
  have hE := stepOk_elim gen_eq
  have hStep : Reach (runCore (mk L0) abiVaultPid nvMs0 [abiWOwnerKey] nvIx0) := by
    refine .genesis (dex := ⟨abiDexKey, true⟩) (admin := ⟨abiWOwnerKey, true⟩)
      (mint := ⟨abiWMintKey, false⟩) (vault := ⟨abiVaultKey, true⟩)
      (tokProg := ⟨splTokenProgId, false⟩) (sysProg := ⟨systemProgId, false⟩) (rest := []) ?_ (by decide)
      ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩ (by decide) rfl hE.1 rfl rfl rfl
      (by decide) ?_ ?_ ?_
    · refine ⟨fun k a h => (hFunds a (hMem k a h).1).1, fun k a h => (hFunds a (hMem k a h).1).2⟩
    · intro k a hk _ _ h hOwn
      obtain ⟨hm, rfl⟩ := hMem k a h
      obtain ⟨h1, h2⟩ := hPre a hm hk hOwn
      exact ⟨fun c => absurd c.2 h1, fun c => absurd c.2 h2⟩
    · intro k hk hka hkv _
      cases hW : metaIsWritable nvMs0 k with
      | false => rfl
      | true =>
        simp [nvMs0, initDexMetas, metaIsWritable] at hW
        simp at hk hka hkv
        rcases hW with rfl | rfl | rfl <;> contradiction
    · refine .inr fun aA h => ?_
      rw [← hE.2] at h
      have hAdm : ((mk L1).accts abiWOwnerKey).map (·.owner) = some systemProgId := by
        decide +kernel
      change (mk L1).accts abiWOwnerKey = some aA at h
      rw [h] at hAdm
      have hOwn : aA.owner = systemProgId := Option.some.inj hAdm
      rw [hOwn]
      decide
  exact .idle hStep hE.2

private theorem reach_step {L L' : List ChainAcct} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hR : Reach (mk L)) (h : stepOk L L' ms sg ix = true)
    (hB : AgaveTxBounds (mk L) ms sg ix)
    (hHead : ∀ m, ms[0]? = some m → m.key = abiDexKey)
    (hSg : abiVaultKey ∉ sg)
    (h0 : byteArrayRead ix 0 ≠ IxOp.initDex) (h23 : byteArrayRead ix 0 ≠ IxOp.tradeWithMatcher) :
    Reach (mk L') := by
  have hStep : Reach (runCoreWithCpi (mk L) abiVaultPid ms sg ix defaultCpiHandler) :=
    .coreStep hR hB (defaultCpiHandler_satisfies_cpiPolicyAgave _)
      token2022CpiIsolated_default (by decide) hSg (abi_vaultPdaScoped hHead)
      (fun _ => ⟨fun e => absurd e h0, fun e => absurd e h23⟩)
  refine .idle hStep ?_
  rw [(stepOk_elim h).2]
  unfold runCoreWithCpi
  rw [executeChainTxnWithCpi_default]

private theorem head_dex {ms : List TxAccMeta} (h : (ms[0]?).map TxAccMeta.key = some abiDexKey) :
    ∀ m, ms[0]? = some m → m.key = abiDexKey := by
  intro m hm
  rw [hm] at h
  exact Option.some.inj h

private theorem reach_trade : Reach (mk L7) := by
  have next : ∀ {L L' : List ChainAcct} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray},
      Reach (mk L) → stepOk L L' ms sg ix = true →
      (ms.length ≤ 255 ∧
        (∀ m ∈ ms, ((mk L).acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64) ∧
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs (mk L) ms sg) + 8 + ix.size + 32 < 2 ^ 64) →
      (ms[0]?).map TxAccMeta.key = some abiDexKey → abiVaultKey ∉ sg →
      byteArrayRead ix 0 ≠ IxOp.initDex → byteArrayRead ix 0 ≠ IxOp.tradeWithMatcher →
      Reach (mk L') := fun hR h hB hH => reach_step hR h hB (head_dex hH)
  have r2 := next reach_genesis cm_eq (by decide +kernel) rfl (by decide) (by decide) (by decide)
  have r3 := next r2 p1_eq (by decide +kernel) rfl (by decide) (by decide) (by decide)
  have r4 := next r3 p2_eq (by decide +kernel) rfl (by decide) (by decide) (by decide)
  have r5 := next r4 d1_eq (by decide +kernel) rfl (by decide) (by decide) (by decide +kernel)
  have r6 := next r5 d2_eq (by decide +kernel) rfl (by decide) (by decide) (by decide +kernel)
  exact next r6 tr_eq (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel)

end Percolator.Core.Proofs.WithdrawReachNV

namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Abi WithdrawReachNV

theorem withdrawCollateralIMReachableNV_proved : WithdrawCollateralIMReachableNV := by
  have hE := stepOk_elim wd_eq
  refine ⟨abiVaultPid, abiDexKey, abiVaultKey, 255, mk L0, mk L7, abiWPflKey, abiWOwnerKey,
    abiWDestKey, abiWMintKey, abiWMktKey, 40_000, a20, a25, reach_trade,
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩,
    by decide, by decide +kernel, by decide, rfl, by decide +kernel, by decide +kernel, hE.1, ?_,
    by decide +kernel⟩
  change (runCore (mk L7) abiVaultPid _ _ _).accts abiWPflKey = some a25
  exact (congrFun hE.2 abiWPflKey).symm.trans rfl

end Percolator.Core.Proofs
