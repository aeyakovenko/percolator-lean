import LeanSVM.Verify.PromiseHistory

/-! # Other programs cannot make a vault unusable

A token account that owns itself, with no allowance and no close authority, at an address that no outsider can sign
for, keeps all of that under every step of another program, and its tokens do not fall. This is the other programs' half
of `Headline.VaultUsable` and of "the vault covers the records" over a history. The vault is not a wrapped SOL account
(`plain`): for one, the token balance can fall. MISSING: its lamports, and that it stays no wrapped SOL account
(lean-svm says both from 46de285 on), and each of Core's own calls. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.VaultStays
open LeanSVM LeanSVM.Verify

theorem other_step_keeps_vault {dep : Deployment} {c c' : Chain} {p v : Pubkey} {a : ChainAcct}
    (step : EntryStep dep c (.other p) c') (get : c.accts v = some a) (token : a.isInitSplTokenV1)
    (own : a.splOwner = v) (_plain : a.splIsNative = 0)
    (noAllowance : a.splDelegateOpt = 0) (noClose : a.splCloseAuthOpt = 0)
    (cannot : ExternalCannotSign dep.isOffCurve dep.isProgPda dep.userSigns v) :
    ∃ a', c'.accts v = some a' ∧ a'.isInitSplTokenV1 ∧ a'.splMint = a.splMint ∧ a'.splOwner = v ∧
      a'.splDelegateOpt = 0 ∧ a'.splCloseAuthOpt = 0 ∧ a.splAmount.toNat ≤ a'.splAmount.toNat := by
  cases step with
  | other notOurs rules _ =>
    obtain ⟨-, -, tokens, -⟩ := agaveExternalIxStep_to_agaveExternalEffects (progId := dep.progId) notOurs rules
    obtain ⟨a', after, init, mint, owner, allowance, -, close, -, amount⟩ :=
      tokens v a get token (own ▸ cannot) (.inl noAllowance) (.inl noClose)
    exact ⟨a', after, init, mint, owner.trans own, allowance.trans noAllowance, close.trans noClose, amount⟩

end Percolator.Core.Proofs.VaultStays
