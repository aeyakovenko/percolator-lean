import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Audit.WithdrawCollateral

/-! Old sentence of the flat withdrawal (`PromiseCoreFlatWithdrawFwd.op7_flat_withdraw_exists`), restated over the new
call, from the new promises alone. The old DEX totals are no longer kept.

Old theorems of PromiseCoreFlatWithdrawFwd. A name without a file is in this one, `X.y` is in `X.lean`.
- op7_flat_withdraw_exists: op7_flat_withdraw
- op7_flat_withdraw_witness: Witnesses.withdraw
- freshLoop_idle: helper: used only by fwd_freshLoop, withdraw_runs
- fwd_freshLoop: gone: internal, approved; only the svm_fwd tactic uses it (for withdraw_runs); it is about a loop of the old handler
- cpi_at: helper: used only by withdraw_runs
- withdraw_runs: helper: used only by op7_flat_withdraw_exists
- wReady: helper: used only by op7_flat_withdraw_witness, compiled_6prog_refinement_witness
-/
set_option autoImplicit false

namespace OldFromNewWithdraw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Payment
open Percolator.Core.Audit.Withdraw Percolator.Core.Impl Percolator.Core.Impl.Withdraw

theorem op7_flat_withdraw (works : Works) (pays : YourFreeMoneyPays) (arrive : TokensArrive)
    (nothing : NothingElseChanges) (d : Call)
    -- the call: the seven accounts, the signer, the data
    (distinct : ((d.metas.take Withdraw.count).map (·.key)).Nodup) (len : 9 ≤ d.ix.size)
    (writable : d.pfl.writable ∧ d.dest.writable ∧ d.vault.writable) (signed : d.owner.signed)
    (vault : d.vault.key = d.dex.before.vaultPda) (mint : d.mint.key = d.dex.before.quoteMint)
    (token : d.token.key = splTokenProgId)
    -- old `FlatReady`
    (dex : IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker)
    (pfl : IsRecord d.pfl.old d.pid Rec.Portfolio.accountSize Rec.Portfolio.marker)
    (link : d.pfl.before.dex = d.dex.key ∧ d.pfl.before.owner = d.owner.key)
    (pos : 0 < d.amount) (funded : d.amount ≤ d.pfl.before.capital)
    (lamports : d.dest.old.lamports ≠ 0 ∧ d.vault.old.lamports ≠ 0)
    (noWrap : d.stays < 2 ^ 64) (margin : d.pfl.before.totalIm.toNat ≤ d.stays)
    (idle : ∀ j < 8, (positionIn d.pfl.old.data j).active = 0)
    (spl : SplTransferFacts d.vault.old d.mint.old d.dest.old d.mint.key d.vault.key d.amount d.dex.before.decimals)
    (offCurve : ConcreteIsOffCurvePda d.vault.key)
    (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT d.dex.key d.dex.before.vaultBump) (pubkeyToBytes d.pid)
      = pubkeyToBytes d.vault.key) :
    d.ok ∧ d.pfl.after = { d.pfl.before with capital := d.pfl.before.capital - d.amount } ∧
      tokens d.after d.dest.key = tokens d.c d.dest.key + d.amount.toNat ∧
      tokens d.after d.vault.key + d.amount.toNat = tokens d.c d.vault.key ∧
      ∀ k, k ∉ [d.pfl.key, d.dest.key, d.vault.key] → d.after.acctOrEmpty k = d.c.acctOrEmpty k := by
  have flat : Positions.positions d.c d.pfl.key = [] := by
    unfold Positions.positions
    rw [List.filter_eq_nil_iff]
    intro l hl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    have := idle j (List.mem_range.mp hj)
    simpa [ChainAcct] using (show (positionIn (d.c.acctOrEmpty d.pfl.key).data j).active = 0 from this)
  have open_ : d.positions = [] := by
    unfold Call.positions
    rw [flat]; rfl
  have basic : d.Basic := ⟨distinct, len, writable.1, writable.2.1, writable.2.2, dex, pfl, link.1, link.2, signed,
    vault, mint, token, lamports.1, lamports.2, pos, funded, noWrap⟩
  have allowed : d.Allowed := by
    refine ⟨basic, margin, ?_, ?_, ?_⟩
    · intro l hl; rw [flat] at hl; exact absurd hl List.not_mem_nil
    · intro l hl; rw [flat] at hl; exact absurd hl List.not_mem_nil
    · intro l hl; rw [open_] at hl; exact absurd hl List.not_mem_nil
  have ok : d.ok := works d allowed ⟨spl, offCurve, pda⟩
  have moved := arrive d ok ⟨lamports.2, lamports.1, fun native => absurd spl.srcNative native⟩
  have srcOwner : (d.after.acctOrEmpty d.vault.key).owner = splTokenProgId :=
    moved.sourceBytes.1.trans moved.source.1
  have dstOwner : (d.after.acctOrEmpty d.dest.key).owner = splTokenProgId :=
    moved.destinationBytes.1.trans moved.destination.1
  refine ⟨ok, (pays d ok).1, ?_, ?_, fun k out => d.after_of_onlyChanges ok (nothing d ok).1 out⟩
  · unfold tokens
    simp only [dstOwner, moved.destination.1, true_or, ite_true]
    exact moved.arrived
  · unfold tokens
    simp only [srcOwner, moved.source.1, true_or, ite_true]
    exact moved.left

end OldFromNewWithdraw

#print axioms OldFromNewWithdraw.op7_flat_withdraw
