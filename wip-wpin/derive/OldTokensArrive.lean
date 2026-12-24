import Percolator.Core.Proofs.PayIn
import Percolator.Core.Proofs.PotPayout
import Percolator.Core.Proofs.TradeWithMatcherPromises

/-! `TokensArrive` of PayIn and PotPayout and `WhatItDoes` of TradeOp23, with their old texts, each only from the
sentences that stay on its page. -/
set_option autoImplicit false

namespace Percolator.Core.Derive.OldTokensArrive
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

section
open Percolator.Core.Audit.PayIn
def PayInTokensArrive : Prop := ∀ (kind : Goal) (d : Call kind), d.ok →
  Audit.IsTokenAccount d.c d.dex.before.quoteMint d.source.key ∧ Audit.IsTokenAccount d.c d.dex.before.quoteMint d.vault.key ∧
  (d.source.old.splOwner = d.payer.key ∨ (d.source.old.splDelegateOpt = 1 ∧ d.source.old.splDelegateKey = d.payer.key ∧
    d.amount.toNat ≤ d.source.old.splAllowance.toNat)) ∧
  Transferred d.c d.committed d.dex.before.quoteMint d.source.key d.vault.key d.payer.key d.amount

theorem payIn (new : PayIn.TokensArrive) : PayInTokensArrive := fun kind d ok =>
  have moved := new kind d ok
  ⟨moved.source, moved.destination, moved.allowed, moved⟩
end

section
open Percolator.Core.Audit.PotPayout
def PotPayoutTokensArrive : Prop := ∀ (pot : Pot) (d : Call pot), d.ok →
  Audit.IsTokenAccount d.c d.dex.before.quoteMint d.vault.key ∧ Audit.IsTokenAccount d.c d.dex.before.quoteMint d.dest.key ∧
  Transferred d.c d.committed d.dex.before.quoteMint d.vault.key d.dest.key d.vault.key d.amount

theorem potPayout (new : PotPayout.TokensArrive) : PotPayoutTokensArrive := fun pot d ok =>
  have moved := new pot d ok
  ⟨moved.source, moved.destination, moved⟩
end

section
open Percolator.Core.Audit.TradeText Percolator.Core.Audit.TradeOp23
def MakerWasUpToDate (d : Deal) : Prop := Fresh d.before d.b []
def OldWhatItDoes : Prop := ∀ t : Call, t.Happened →
  Sentences t.deal [t.ctx.key] ∧ Asked t.deal (asked t.orders) ∧ Signed t.deal (.ours t.metas t.sg t.ix t.calls) ∧
  MakerWasUpToDate t.deal

theorem whatItDoes (onlyIf : TradeOp23.OnlyIf) (new : TradeOp23.WhatItDoes) : OldWhatItDoes := fun t happened =>
  have did := new t happened
  ⟨did.1, did.2.1, did.2.2, (onlyIf t happened).2.2.2.2.1⟩
end

end Percolator.Core.Derive.OldTokensArrive

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Derive.OldTokensArrive."
