import Percolator.Insurance.Audit.InsuranceCancel
import Percolator.Insurance.Audit.InsuranceClose
import Percolator.Insurance.Audit.InsuranceDeposit
import Percolator.Insurance.Audit.InsuranceEarning
import Percolator.Insurance.Audit.InsuranceForfeit
import Percolator.Insurance.Audit.InsuranceInitPool
import Percolator.Insurance.Audit.InsuranceWithdraw

/-
The old statements of the Insurance audit pages (`Audit/Insurance.lean`, `Audit/InsuranceCpi.lean`, `CrossAudit.lean`),
from the new promises. `DeriveWithdraw.*` is w272's (w272-pool-scratch 219b9719, `wip-w272/derive/`);
`DeriveInitPool.*`, `DeriveRealWithdraw.*` and `DeriveExitTrace.*` are in `wip-w185/`.

OwnerOnlyReceiptFrame: weaker: only for the seven listed opcodes; see deposit_receipts, withdraw_receipts and the rest
ShareLedgerGenesis: weaker: the step of each operation (receipt and pool totals), no statement over a list of receipts
DispatchRejectsUnknownOpcode: open
InsOwnedTypedGenesis: frame: an invariant the old promises took as a premise; no new page takes it
RealCoreInsOwnedTypedPreserved: frame: as InsOwnedTypedGenesis
RealCoreNoForgePid: frame: a premise about Core; the new pages hold for any Core under the Solana rules
RealCoreSatisfiesWithdrawContract: Percolator.Core.Audit.PotPayout.runs, DeriveRealWithdraw.settles
RealCoreWithdrawLive: weaker: DeriveRealWithdraw.settles, for a payout above 0 only
RealCoreDelayedExitLive: weaker: request_then_withdraw and settles, for a payout above 0 only
RealCoreExitPromises: weaker: as RealCoreWithdrawLive and the frame lines
WithdrawCashOnlyAndBounds: weaker: DeriveWithdraw.cash_only_and_bounds; 9 bytes of data and payout 0 are refused now
WithdrawRejectsInvalidCall: DeriveWithdraw.rejects_invalid_call
InsurancePromises: DeriveInitPool.created, CloseReceipt.Promises

The market-and-insurance laws of Core (`PromiseCoreMktInsLaw`). `OldFromNewHistories.*` is w143's (w143-derive
35c2ee96, `wip-w143/derive/Histories.lean`).

core_op_mktInsStepLaw: weaker: OldFromNewHistories.insurance_law and resolved_stays, for keyed markets only
core_dispatch_mktInsStepLaw: weaker: as core_op_mktInsStepLaw
core_op_mktBufStepLaw: weaker: resolved_stays; per call Headline.BufferPaysOnlyPriceRisk; nothing on bad debt paid
core_dispatch_mktBufStepLaw: weaker: as core_op_mktBufStepLaw
CompiledInsStep.combined: open
core_buf_trace_preserves: open
ins_lp_share_conservation_unconditional_core: open
buf_lp_share_conservation_noBadDebt_core: open
-/
set_option autoImplicit false

namespace Percolator.Insurance.Derive.Audit
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec
open Percolator.Insurance.Audit

/-- The account at `k` has the owner and the data that it had. -/
def Same {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (k : Pubkey) : Prop :=
  (d.committed.acctOrEmpty k).owner = (d.c.acctOrEmpty k).owner ∧
  (d.committed.acctOrEmpty k).data = (d.c.acctOrEmpty k).data

theorem same_of_eq {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (k : Pubkey)
    (equal : d.committed.acctOrEmpty k = d.c.acctOrEmpty k) : Same d k := by
  unfold Same
  rw [equal]
  exact ⟨rfl, rfl⟩

theorem same_of_lamports {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (k : Pubkey)
    (equal : d.committed.acctOrEmpty k = { d.c.acctOrEmpty k with
      lamports := (d.committed.acctOrEmpty k).lamports }) : Same d k :=
  ⟨(congrArg ChainAcct.owner equal :), (congrArg ChainAcct.data equal :)⟩

/-- A receipt is not a pool: the sizes differ. -/
theorem not_pool {a : ChainAcct} {pid : Pubkey} (holds : HoldsReceipt a pid)
    (pool : IsRecord a pid Pool.size Pool.marker) : False := by
  have sizes : Receipt.size.toNat ≠ Pool.size.toNat := by decide
  exact sizes (holds.2.1.symm.trans pool.2.2.1)

theorem cancel_receipts (new : Cancel.Promises) (d : Cancel) (ok : d.ok) (k : Pubkey)
    (_ : HoldsReceipt (d.c.acctOrEmpty k) d.pid) :
    (k ≠ d.receipt.key → Same d k) ∧ (k = d.receipt.key → d.owner.key ∈ d.sg ∧
      (Receipt.readBytes (d.c.acctOrEmpty k).data).owner = d.owner.key) := by
  obtain ⟨_, _, _, _, owns, signed, _⟩ := (new.1.2 d).1 ok
  refine ⟨fun other => same_of_eq d k ((new.2.2.1 d ok).1 k fun listed => other (List.mem_singleton.mp listed)),
    fun is => ⟨signed, ?_⟩⟩
  rw [is]
  exact owns

theorem request_receipts (new : Request.Promises) (d : Request) (ok : d.ok) (k : Pubkey)
    (_ : HoldsReceipt (d.c.acctOrEmpty k) d.pid) :
    (k ≠ d.receipt.key → Same d k) ∧ (k = d.receipt.key → d.owner.key ∈ d.sg ∧
      (Receipt.readBytes (d.c.acctOrEmpty k).data).owner = d.owner.key) := by
  obtain ⟨⟨_, _, _, signed, _, _, _, owns, _⟩, _⟩ := (new.1.2 d).1 ok
  refine ⟨fun other => same_of_eq d k ((new.2.2.1 d ok).1 k fun listed => other (List.mem_singleton.mp listed)),
    fun is => ⟨signed, ?_⟩⟩
  rw [is]
  exact owns

theorem forfeit_receipts (new : Forfeit.Promises) (d : Forfeit) (ok : d.ok) (k : Pubkey)
    (holds : HoldsReceipt (d.c.acctOrEmpty k) d.pid) :
    (k ≠ d.receipt.key → Same d k) ∧ (k = d.receipt.key → d.owner.key ∈ d.sg ∧
      (Receipt.readBytes (d.c.acctOrEmpty k).data).owner = d.owner.key) := by
  obtain ⟨⟨_, _, signed, _, _, _, _, owns, pool, _⟩, _⟩ := (new.1.2 d).1 ok
  refine ⟨fun other => same_of_eq d k ((new.2.2.2.1 d ok).1 k fun listed => ?_), fun is => ⟨signed, ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact not_pool holds pool
    · exact other rfl
  · rw [is]
    exact owns

/-- The owner of the receipt account can be the account that gets the lamports: it signs, and its data stays. -/
theorem close_receipts (new : CloseReceipt.Promises) (d : CloseReceipt) (ok : d.ok) (k : Pubkey)
    (_ : HoldsReceipt (d.c.acctOrEmpty k) d.pid) :
    (k ≠ d.receipt.key → Same d k) ∧ (k = d.receipt.key → d.owner.key ∈ d.sg ∧
      (Receipt.readBytes (d.c.acctOrEmpty k).data).owner = d.owner.key) := by
  obtain ⟨_, _, _, _, _, owns, signed, _⟩ := (new.1.2 d).1 ok
  obtain ⟨_, paid, only, _⟩ := new.2.1 d ok
  refine ⟨fun other => ?_, fun is => ⟨signed, ?_⟩⟩
  · by_cases payee : k = d.owner.key
    · rw [payee]
      exact ⟨(congrArg ChainAcct.owner paid :), (congrArg ChainAcct.data paid :)⟩
    · refine same_of_eq d k (only k fun listed => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      exact listed.elim other payee
  · rw [is]
    exact owns

theorem withdraw_receipts (new : Withdraw.Promises) {kind : PoolKind} (d : Withdraw kind) (ok : d.ok) (k : Pubkey)
    (holds : HoldsReceipt (d.c.acctOrEmpty k) d.pid) :
    (k ≠ d.receipt.key → Same d k) ∧ (k = d.receipt.key → d.owner.key ∈ d.sg ∧
      (Receipt.readBytes (d.c.acctOrEmpty k).data).owner = d.owner.key) := by
  obtain ⟨only, _, _, _, _, _, nothing, _⟩ := new
  obtain ⟨⟨_, _, _, signed, _, _, owns, pool, _⟩, _⟩ := (only.2 d).1 ok
  refine ⟨fun other => ?_, fun is => ⟨signed, ?_⟩⟩
  · have apart : k ≠ d.pool.key := fun is => by
      have here : HoldsReceipt d.pool.old d.pid := by
        change HoldsReceipt (d.c.acctOrEmpty d.pool.key) d.pid
        rw [← is]
        exact holds
      exact not_pool here pool
    exact same_of_lamports d k ((nothing d ok).2 k apart other holds.1).1
  · rw [is]
    exact owns

/-- A receipt that signs a first deposit holds no receipt yet. -/
theorem deposit_receipts (new : Deposit.Promises) (d : Deposit) (ok : d.ok) (k : Pubkey)
    (holds : HoldsReceipt (d.c.acctOrEmpty k) d.pid) :
    (k ≠ d.receipt.key → Same d k) ∧ (k = d.receipt.key → d.owner.key ∈ d.sg ∧
      (Receipt.readBytes (d.c.acctOrEmpty k).data).owner = d.owner.key) := by
  obtain ⟨only, _, _, _, _, nothing, _⟩ := new
  obtain ⟨⟨_, _, _, signed, _, use, pool, _⟩, _⟩ := (only.2 d).1 ok
  refine ⟨fun other => ?_, fun is => ⟨signed, ?_⟩⟩
  · have apart : k ≠ d.pool.key := fun is => by
      have here : HoldsReceipt d.pool.old d.pid := by
        change HoldsReceipt (d.c.acctOrEmpty d.pool.key) d.pid
        rw [← is]
        exact holds
      exact not_pool here pool.1
    exact same_of_lamports d k (nothing d k ok apart other holds.1).1
  · have mark : byteArrayReadU32 d.receipt.old.data 0 = Receipt.marker := by
      change byteArrayReadU32 (d.c.acctOrEmpty d.receipt.key).data 0 = _
      rw [← is]
      exact holds.2.2
    rcases use with first | used
    · exact absurd (first.1.symm.trans mark) (by decide)
    · rw [is]
      exact used.2.2

/-- `InitPool` touches no receipt. -/
theorem init_receipts (new : InitPoolCall.Promises) {kind : PoolKind} (d : InitPoolCall kind) (ok : d.ok) (k : Pubkey)
    (holds : HoldsReceipt (d.c.acctOrEmpty k) d.pid) : Same d k := by
  obtain ⟨only, ⟨fresh, _⟩, paid⟩ := (new.2.2.1 kind d ok)
  by_cases payer : k = d.payer.key
  · rw [payer]
    exact ⟨(congrArg ChainAcct.owner paid.2 :), (congrArg ChainAcct.data paid.2 :)⟩
  · refine same_of_eq d k (only k fun listed => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with is | is
    · exact payer is
    · have empty : (d.c.acctOrEmpty k).data.size = 0 := is ▸ fresh.2
      exact absurd (holds.2.1.symm.trans empty) (by decide)

/-! ### The share totals

The pool's total moves at least as much as the receipt that the call names. With the statements above (no other receipt
changes) the sum of the receipts of a pool stays at most its total. -/

theorem deposit_totals (new : Deposit.Promises) (d : Deposit) (ok : d.ok) :
    d.pool.before.totalShares.toNat + d.receipt.after.shares.toNat ≤
      d.pool.after.totalShares.toNat + d.receipt.before.shares.toNat := by
  obtain ⟨_, _, pool, receipt, _⟩ := new
  have grown := (pool d ok).2.1
  have more := (receipt d ok).2.1
  have covers : d.total + d.minted ≤ d.newTotal := by
    unfold Deposit.newTotal Deposit.minted
    split
    · omega
    · exact Nat.le_refl _
  change d.total + d.receipt.after.shares.toNat ≤ _
  omega

theorem withdraw_totals (new : Withdraw.Promises) {kind : PoolKind} (d : Withdraw kind) (ok : d.ok) :
    d.pool.before.totalShares.toNat + d.receipt.after.shares.toNat =
      d.pool.after.totalShares.toNat + d.receipt.before.shares.toNat := by
  obtain ⟨_, _, _, pool, receipt, _⟩ := new
  have fewer : d.pool.after.totalShares.toNat + d.shares = d.pool.before.totalShares.toNat := (pool d ok).2.1
  have less := (receipt d ok).1
  omega

theorem forfeit_totals (new : Forfeit.Promises) (d : Forfeit) (ok : d.ok) :
    d.pool.before.totalShares.toNat + d.receipt.after.shares.toNat =
      d.pool.after.totalShares.toNat + d.receipt.before.shares.toNat := by
  have none : d.receipt.after.shares = 0 := congrArg (fun x => x.shares) (new.2.1 d ok)
  have fewer := (new.2.2.1 d ok).2
  rw [none]
  change _ + 0 = _
  omega

/-- `Cancel` and `Request` change no shares and no pool. `CloseReceipt` closes only a receipt without shares. -/
theorem others_totals (cancels : Cancel.Promises) (requests : Request.Promises) (closes : CloseReceipt.Promises) :
    (∀ d : Cancel, d.ok → d.receipt.after.shares = d.receipt.before.shares ∧ d.OnlyChanges [d.receipt.key]) ∧
    (∀ d : Request, d.ok → d.receipt.after.shares = d.receipt.before.shares ∧ d.OnlyChanges [d.receipt.key]) ∧
    ∀ d : CloseReceipt, d.ok → d.receipt.before.shares = 0 :=
  ⟨fun d ok => ⟨congrArg (fun x => x.shares) (cancels.2.1 d ok), (cancels.2.2.1 d ok).1⟩,
    fun d ok => ⟨congrArg (fun x => x.shares) (requests.2.1 d ok).1, (requests.2.2.1 d ok).1⟩,
    fun d ok => ((closes.1.2 d).1 ok).2.2.2.2.2.2.2.1⟩

end Percolator.Insurance.Derive.Audit

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Derive.Audit."
