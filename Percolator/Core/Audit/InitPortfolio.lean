import Percolator.Core.Audit.Withdraw

/-!
# Core Op 5 `InitPortfolio`

A trader makes an empty portfolio in a dex. Accounts: dex, portfolio (writable), owner (signs). Data: `[5]`.
The portfolio account must exist already: owned by this program, with the size of a portfolio, and unused.
-/
namespace Percolator.Core.Audit.InitPortfolio
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core

/-- One attempted InitPortfolio: any chain, program id, signers and data. Accounts may repeat. -/
structure Call where
  (c : Chain) (pid : Pubkey) (sg : List Pubkey) (ix : ByteArray) (dex pfl owner : TxAccMeta) (rest : List TxAccMeta)
  fits : AgaveTxBounds c (dex :: pfl :: owner :: rest) sg ix
  isInit : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.initPortfolio

namespace Call
variable (d : Call)
def metas : List TxAccMeta := d.dex :: d.pfl :: d.owner :: d.rest
def ok : Prop := coreOk d.c d.pid d.metas d.sg d.ix = true
def after : Chain := runCore d.c d.pid d.metas d.sg d.ix
/-- The portfolio account holds lamports. -/
def funded : Prop := (d.c.acctOrEmpty d.pfl.key).lamports ≠ 0
end Call

/-- 1. A portfolio in use is never overwritten: the account was unused before. -/
def NeverOverwrites : Prop := ∀ d : Call, d.ok → (portfolioRec d.c d.pfl.key).magic = 0

/-- 2. The result is an empty portfolio of this dex and this owner, and nothing else: no money, no margin, no matcher
    that may trade for you, no position. Every byte is zero except the magic (0 to 3), the dex and the owner (24 to
    87). -/
def ExactlyAnEmptyPortfolio : Prop := ∀ d : Call, d.ok →
  IsPortfolio d.after d.pid d.dex.key d.pfl.key ∧
  portfolioRec d.after d.pfl.key = { PortfolioHeader.readBytes ByteArray.empty with
    magic := MAGIC_PORTFOLIO, dex := d.dex.key, owner := d.owner.key } ∧
  ∀ b, (4 ≤ b ∧ b < 24) ∨ 88 ≤ b → byteArrayRead (d.after.acctOrEmpty d.pfl.key).data b = 0

/-- 3. The owner signed. Nobody can make a portfolio in your name. -/
def OwnerSigned : Prop := ∀ d : Call, d.ok → d.owner.key ∈ d.sg

/-- 4. The dex is a real dex of this program. -/
def GenuineDex : Prop := ∀ d : Call, d.ok → IsDex d.c d.pid d.dex.key

/-- 5. No other account changes, except that an account without lamports may be removed. The SOL in the portfolio
    account stays where it is. -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok →
  (∀ k, k ≠ d.pfl.key → d.after.accts k = d.c.accts k ∨
    (d.after.accts k = none ∧ (d.c.acctOrEmpty k).lamports = 0)) ∧
  (d.after.acctOrEmpty d.pfl.key).lamports = (d.c.acctOrEmpty d.pfl.key).lamports

/-- 6. A refused call changes nothing. -/
def RefusalChangesNothing : Prop := ∀ d : Call, ¬ d.ok → d.after.accts = d.c.accts

/-- 7. It always works: with a dex of this program, an unused writable account of the right size, both with lamports,
    and an owner who signs and is neither of the other two accounts. Nobody else has to agree. -/
def InitWorks : Prop := ∀ d : Call,
  IsDex d.c d.pid d.dex.key → (d.c.acctOrEmpty d.dex.key).lamports ≠ 0 → d.funded →
  (d.c.acctOrEmpty d.pfl.key).owner = d.pid → (d.c.acctOrEmpty d.pfl.key).data.size = PflOff.size.toNat →
  (portfolioRec d.c d.pfl.key).magic = 0 → metaIsWritable d.metas d.pfl.key = true →
  d.owner.key ∈ d.sg → d.owner.key ≠ d.dex.key → d.owner.key ≠ d.pfl.key → d.ok

end Percolator.Core.Audit.InitPortfolio

namespace Percolator.Core.Audit

/-- All seven sentences. -/
def InitPortfolioPromises : Prop :=
  InitPortfolio.NeverOverwrites ∧ InitPortfolio.ExactlyAnEmptyPortfolio ∧ InitPortfolio.OwnerSigned ∧
  InitPortfolio.GenuineDex ∧ InitPortfolio.NothingElseChanges ∧ InitPortfolio.RefusalChangesNothing ∧
  InitPortfolio.InitWorks

/-- One call that succeeds, and the same call without the owner's signature, which is refused. -/
def InitPortfolioPromisesNV : Prop := ∃ signed unsigned : InitPortfolio.Call,
  signed.funded ∧ signed.sg = [signed.owner.key] ∧ signed.ok ∧
  unsigned.c = signed.c ∧ unsigned.pid = signed.pid ∧ unsigned.metas = signed.metas ∧ unsigned.ix = signed.ix ∧
  unsigned.sg = [] ∧ ¬ unsigned.ok

end Percolator.Core.Audit
