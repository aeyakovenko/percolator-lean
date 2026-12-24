import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.TransactionStepFacts
import Percolator.Insurance.Proofs.CancelPromises
import Percolator.Insurance.Proofs.ClosePromises
import Percolator.Insurance.Proofs.DepositExamples
import Percolator.Insurance.Proofs.ExitExamples
import Percolator.Insurance.Proofs.InitPoolPromises
import Percolator.Insurance.Proofs.WithdrawRealCore
import Percolator.Insurance.Proofs.Program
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

OwnerOnlyReceiptFrame: any_instruction, receipt_over_history (one fact is from InitPool's proof, not from its page)
ShareLedgerGenesis: weaker: the step of each operation (receipt and pool totals), no statement over a list of receipts
DispatchRejectsUnknownOpcode: Percolator.Insurance.Audit.Program.OnlyListed
InsOwnedTypedGenesis: frame: an invariant the old promises took as a premise; no new page takes it
RealCoreInsOwnedTypedPreserved: frame: as InsOwnedTypedGenesis
RealCoreNoForgePid: frame: a premise about Core; the new pages hold for any Core under the Solana rules
RealCoreSatisfiesWithdrawContract: Percolator.Core.Audit.PotPayout.runs, DeriveRealWithdraw.settles
RealCoreWithdrawLive: weaker: payouts above 0 only, decision 5: DeriveRealWithdraw.settles
RealCoreDelayedExitLive: weaker: payouts above 0 only, decision 5: request_then_withdraw, then settles
RealCoreExitPromises: weaker: payouts above 0 only, decision 5, as RealCoreWithdrawLive
WithdrawCashOnlyAndBounds: weaker: payouts above 0 only, decision 5: DeriveWithdraw.cash_only_and_bounds; 9 bytes are refused
WithdrawRejectsInvalidCall: DeriveWithdraw.rejects_invalid_call
InsurancePromises: DeriveInitPool.created, CloseReceipt.Promises

The market-and-insurance laws of Core (`PromiseCoreMktInsLaw`). `OldFromNewHistories.*` is w143's (w143-derive
35c2ee96, `wip-w143/derive/Histories.lean`).

core_op_mktInsStepLaw: weaker: OldFromNewHistories.insurance_law and resolved_stays, stated for markets with an insurance key
core_dispatch_mktInsStepLaw: weaker: as core_op_mktInsStepLaw
  A market without an insurance key can hold insurance (it need not stay 0). `Headline.InsuranceFallsOnlyByItsKey` says
  that there lying and lent insurance do not fall until the market is resolved, `LendsOnlyUpToTheLimit` bounds the
  lending, and `ResolveCall.Effect` with `settled` says that what is left goes to the rewards. All three are proved.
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

/-- The account at `k` has the owner and the data that it had, and no fewer lamports. -/
def Kept {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (k : Pubkey) : Prop :=
  (d.committed.acctOrEmpty k).owner = (d.c.acctOrEmpty k).owner ∧
  (d.committed.acctOrEmpty k).data = (d.c.acctOrEmpty k).data ∧
  (d.c.acctOrEmpty k).lamports.toNat ≤ (d.committed.acctOrEmpty k).lamports.toNat

theorem kept_of_eq {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (k : Pubkey)
    (equal : d.committed.acctOrEmpty k = d.c.acctOrEmpty k) : Kept d k := by
  unfold Kept
  rw [equal]
  exact ⟨rfl, rfl, Nat.le_refl _⟩

theorem kept_of_lamports {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (k : Pubkey)
    (equal : d.committed.acctOrEmpty k = { d.c.acctOrEmpty k with
      lamports := (d.committed.acctOrEmpty k).lamports })
    (more : (d.c.acctOrEmpty k).lamports ≤ (d.committed.acctOrEmpty k).lamports) : Kept d k :=
  ⟨(congrArg ChainAcct.owner equal :), (congrArg ChainAcct.data equal :), UInt64.le_iff_toNat_le.mp more⟩

/-- A receipt is not a pool: the sizes differ. -/
theorem not_pool {a : ChainAcct} {pid : Pubkey} (holds : HoldsReceipt a pid)
    (pool : IsRecord a pid Pool.size Pool.marker) : False := by
  have sizes : Receipt.size.toNat ≠ Pool.size.toNat := by decide
  exact sizes (holds.2.1.symm.trans pool.2.2.1)

theorem cancel_receipts (new : Cancel.Promises) (d : Cancel) (ok : d.ok) (k : Pubkey)
    (_ : HoldsReceipt (d.c.acctOrEmpty k) d.pid) :
    (k ≠ d.receipt.key → Kept d k) ∧ (k = d.receipt.key → d.owner.key ∈ d.sg ∧
      (Receipt.readBytes (d.c.acctOrEmpty k).data).owner = d.owner.key) := by
  obtain ⟨_, _, _, _, owns, signed, _⟩ := (new.1.2 d).1 ok
  refine ⟨fun other => kept_of_eq d k ((new.2.2.1 d ok).1 k fun listed => other (List.mem_singleton.mp listed)),
    fun is => ⟨signed, ?_⟩⟩
  rw [is]
  exact owns

theorem request_receipts (new : Request.Promises) (d : Request) (ok : d.ok) (k : Pubkey)
    (_ : HoldsReceipt (d.c.acctOrEmpty k) d.pid) :
    (k ≠ d.receipt.key → Kept d k) ∧ (k = d.receipt.key → d.owner.key ∈ d.sg ∧
      (Receipt.readBytes (d.c.acctOrEmpty k).data).owner = d.owner.key) := by
  obtain ⟨⟨_, _, _, signed, _, _, _, owns, _⟩, _⟩ := (new.1.2 d).1 ok
  refine ⟨fun other => kept_of_eq d k ((new.2.2.1 d ok).1 k fun listed => other (List.mem_singleton.mp listed)),
    fun is => ⟨signed, ?_⟩⟩
  rw [is]
  exact owns

theorem forfeit_receipts (new : Forfeit.Promises) (d : Forfeit) (ok : d.ok) (k : Pubkey)
    (holds : HoldsReceipt (d.c.acctOrEmpty k) d.pid) :
    (k ≠ d.receipt.key → Kept d k) ∧ (k = d.receipt.key → d.owner.key ∈ d.sg ∧
      (Receipt.readBytes (d.c.acctOrEmpty k).data).owner = d.owner.key) := by
  obtain ⟨⟨_, _, signed, _, _, _, _, owns, pool, _⟩, _⟩ := (new.1.2 d).1 ok
  refine ⟨fun other => kept_of_eq d k ((new.2.2.2.1 d ok).1 k fun listed => ?_), fun is => ⟨signed, ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact not_pool holds pool
    · exact other rfl
  · rw [is]
    exact owns

/-- The owner of the receipt account can be the account that gets the lamports: it signs, and its data stays. -/
theorem close_receipts (new : CloseReceipt.Promises) (d : CloseReceipt) (ok : d.ok) (k : Pubkey)
    (_ : HoldsReceipt (d.c.acctOrEmpty k) d.pid) :
    (k ≠ d.receipt.key → Kept d k) ∧ (k = d.receipt.key → d.owner.key ∈ d.sg ∧
      (Receipt.readBytes (d.c.acctOrEmpty k).data).owner = d.owner.key) := by
  obtain ⟨_, _, _, _, _, owns, signed, _, fits⟩ := (new.1.2 d).1 ok
  obtain ⟨_, paid, only, _⟩ := new.2.1 d ok
  refine ⟨fun other => ?_, fun is => ⟨signed, ?_⟩⟩
  · by_cases payee : k = d.owner.key
    · rw [payee]
      refine ⟨(congrArg ChainAcct.owner paid :), (congrArg ChainAcct.data paid :), ?_⟩
      have now : (d.committed.acctOrEmpty d.owner.key).lamports =
          d.owner.old.lamports + d.receipt.old.lamports := (congrArg ChainAcct.lamports paid :)
      change d.owner.old.lamports.toNat ≤ _
      rw [now, UInt64.toNat_add, Nat.mod_eq_of_lt fits]
      exact Nat.le_add_right _ _
    · refine kept_of_eq d k (only k fun listed => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      exact listed.elim other payee
  · rw [is]
    exact owns

theorem withdraw_receipts (new : Withdraw.Promises) {kind : PoolKind} (d : Withdraw kind) (ok : d.ok) (k : Pubkey)
    (holds : HoldsReceipt (d.c.acctOrEmpty k) d.pid) :
    (k ≠ d.receipt.key → Kept d k) ∧ (k = d.receipt.key → d.owner.key ∈ d.sg ∧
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
    have kept := (nothing d ok).2 k apart other holds.1
    exact kept_of_lamports d k kept.1 kept.2
  · rw [is]
    exact owns

/-- A receipt that signs a first deposit holds no receipt yet. -/
theorem deposit_receipts (new : Deposit.Promises) (d : Deposit) (ok : d.ok) (k : Pubkey)
    (holds : HoldsReceipt (d.c.acctOrEmpty k) d.pid) :
    (k ≠ d.receipt.key → Kept d k) ∧ (k = d.receipt.key → d.owner.key ∈ d.sg ∧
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
    have kept := nothing d k ok apart other holds.1
    exact kept_of_lamports d k kept.1 kept.2
  · have mark : byteArrayReadU32 d.receipt.old.data 0 = Receipt.marker := by
      change byteArrayReadU32 (d.c.acctOrEmpty d.receipt.key).data 0 = _
      rw [← is]
      exact holds.2.2
    rcases use with first | used
    · exact absurd (first.1.symm.trans mark) (by decide)
    · rw [is]
      exact used.2.2

/-- `InitPool` touches no receipt. That it takes nothing from a payer with data is not on its page without the
`OnChain` condition, so that one fact is taken from the proof. -/
theorem init_receipts (new : InitPoolCall.Promises) {kind : PoolKind} (d : InitPoolCall kind) (ok : d.ok) (k : Pubkey)
    (holds : HoldsReceipt (d.c.acctOrEmpty k) d.pid) : Kept d k := by
  obtain ⟨only, ⟨fresh, _⟩, paid⟩ := (new.2.2.1 kind d ok)
  have data : Receipt.size.toNat ≠ 0 := by decide
  by_cases payer : k = d.payer.key
  · have none : missing d.c.rent d.pool Pool.size = 0 := by
      refine Nat.eq_zero_of_not_pos fun need => ?_
      have created := (Percolator.Insurance.Proofs.InitPoolPromises.success d ok).2.created
      have less : (d.c.acctOrEmpty (d.key InitPool.pool)).lamports.toNat <
          rentExemptMinBalance d.c.rent Pool.size.toNat := Nat.lt_of_sub_pos need
      have empty : (d.c.acctOrEmpty d.payer.key).data.size = 0 := created.payerEmpty less
      rw [← payer] at empty
      exact data (holds.2.1.symm.trans empty)
    have total := paid.1
    rw [none] at total
    rw [payer]
    exact ⟨(congrArg ChainAcct.owner paid.2 :), (congrArg ChainAcct.data paid.2 :), Nat.le_of_eq total.symm⟩
  · refine kept_of_eq d k (only k fun listed => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with is | is
    · exact payer is
    · have empty : (d.c.acctOrEmpty k).data.size = 0 := is ▸ fresh.2
      exact data (holds.2.1.symm.trans empty)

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

/-! ### Every instruction, and every history -/

/-- The promises of all the operations. -/
structure All : Prop where
  cancel : Cancel.Promises
  request : Request.Promises
  forfeit : Forfeit.Promises
  close : CloseReceipt.Promises
  withdraw : Withdraw.Promises
  deposit : Deposit.Promises
  init : InitPoolCall.Promises
  listed : Percolator.Insurance.Audit.Program.OnlyListed

theorem all_hold : All :=
  ⟨Percolator.Insurance.Proofs.CancelPromises.cancel_promises, Percolator.Insurance.Proofs.ExitExamples.request_promises,
    Percolator.Insurance.Proofs.ExitExamples.forfeit_promises, Percolator.Insurance.Proofs.ClosePromises.close_promises,
    Percolator.Insurance.Proofs.WithdrawRealCore.promises, Percolator.Insurance.Proofs.DepositExamples.deposit_promises,
    Percolator.Insurance.Proofs.InitPoolPromises.promises, Percolator.Insurance.Proofs.Program.onlyListed⟩

/-- A receipt whose owner did not sign is kept, by every instruction of the program that succeeds. -/
theorem any_instruction (new : All) {op : UInt8} (d : Attempt InsuranceModule.dispatch op 0) (ok : d.ok) (k : Pubkey)
    (holds : HoldsReceipt (d.c.acctOrEmpty k) d.pid)
    (unsigned : (Receipt.readBytes (d.c.acctOrEmpty k).data).owner ∉ d.sg) : Kept d k := by
  have listed : op ∈ Percolator.Insurance.Audit.Program.opcodes := by
    obtain ⟨post, run⟩ := ok
    have ran : Ran InsuranceModule.dispatch d.c d.metas d.sg d.ix d.pid (commitIx d.c d.metas d.sg post) :=
      ⟨d.start, post, rfl, rfl, rfl, run, rfl⟩
    exact d.opcode.2 ▸ (new.listed _ _ _ _ _ _ d.fits ran).2
  have decided : ∀ (receipt owner : Pubkey), ((k ≠ receipt → Kept d k) ∧ (k = receipt → owner ∈ d.sg ∧
      (Receipt.readBytes (d.c.acctOrEmpty k).data).owner = owner)) → Kept d k := by
    intro receipt owner both
    refine both.1 fun is => ?_
    obtain ⟨signed, owns⟩ := both.2 is
    exact unsigned (owns ▸ signed)
  simp only [Percolator.Insurance.Audit.Program.opcodes, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have count : d.metas.length = 7 := new.init.1.1 .insurance d ok
    exact init_receipts new.init (kind := .insurance) { d with enough := Nat.le_of_eq count.symm } ok k holds
  · have count : d.metas.length = 10 := new.deposit.1.1 d ok
    exact decided _ _ (deposit_receipts new.deposit { d with enough := Nat.le_of_eq count.symm } ok k holds)
  · have count : d.metas.length = 10 := new.withdraw.1.1 .insurance d ok
    exact decided _ _ (withdraw_receipts new.withdraw (kind := .insurance)
      { d with enough := Nat.le_of_eq count.symm } ok k holds)
  · have count : d.metas.length = 2 := new.close.1.1 d ok
    exact decided _ _ (close_receipts new.close { d with enough := Nat.le_of_eq count.symm } ok k holds)
  · have count : d.metas.length = 4 := new.request.1.1 d ok
    exact decided _ _ (request_receipts new.request { d with enough := Nat.le_of_eq count.symm } ok k holds)
  · have count : d.metas.length = 2 := new.cancel.1.1 d ok
    exact decided _ _ (cancel_receipts new.cancel { d with enough := Nat.le_of_eq count.symm } ok k holds)
  · have count : d.metas.length = 4 := new.forfeit.1.1 d ok
    exact decided _ _ (forfeit_receipts new.forfeit { d with enough := Nat.le_of_eq count.symm } ok k holds)
  · have count : d.metas.length = 7 := new.init.1.1 .buffer d ok
    exact init_receipts new.init (kind := .buffer) { d with enough := Nat.le_of_eq count.symm } ok k holds
  · have count : d.metas.length = 10 := new.withdraw.1.1 .buffer d ok
    exact decided _ _ (withdraw_receipts new.withdraw (kind := .buffer)
      { d with enough := Nat.le_of_eq count.symm } ok k holds)

/-- Over every history of the program and of everybody else: a receipt whose owner signs no instruction of this
program in it keeps its data, stays this program's and loses no lamports. -/
theorem receipt_over_history (new : All) {dep : Deployment} (is : dep.entrypoint = InsuranceModule.dispatch)
    {c c' : Chain} {es : List TxEntry} (path : HistoryPath (EntryStep dep) c es c') (k : Pubkey)
    (holds : HoldsReceipt (c.acctOrEmpty k) dep.progId) (there : (c.acctOrEmpty k).lamports ≠ 0)
    (unsigned : ∀ ms sg ix calls, TxEntry.ours ms sg ix calls ∈ es →
      (Receipt.readBytes (c.acctOrEmpty k).data).owner ∉ sg) :
    (c'.acctOrEmpty k).owner = dep.progId ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧
      (c.acctOrEmpty k).lamports.toNat ≤ (c'.acctOrEmpty k).lamports.toNat := by
  induction path with
  | nil => exact ⟨holds.1, rfl, Nat.le_refl _⟩
  | @entry c mid _ e es step rest ih =>
    have now : (mid.acctOrEmpty k).owner = dep.progId ∧ (mid.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧
        (c.acctOrEmpty k).lamports.toNat ≤ (mid.acctOrEmpty k).lamports.toNat := by
      cases step with
      | @ours ms sg ix calls cpi linked returns post policy signed bounds unlinked run recorded =>
        have ran := (EntryStep.ran (EntryStep.ours policy signed bounds unlinked run recorded)).2
        rw [is] at run ran
        have long := (new.listed _ _ _ _ _ _ bounds ran).1
        let d : Attempt InsuranceModule.dispatch (byteArrayRead ix 0) 0 :=
          { c := c, pid := dep.progId, sg := sg, ix := ix, metas := ms, cpi := cpi, linked := linked,
            returns := returns, enough := Nat.zero_le _, fits := bounds, opcode := ⟨long, rfl⟩, policy := policy,
            unlinked := unlinked }
        have ok : d.ok := ⟨post, run⟩
        have after : d.committed = commitIx c ms sg post := by
          unfold Attempt.committed
          rw [show InsuranceModule.dispatch ACC_MEM_LO d.start = .ok () post from run]
        have kept := any_instruction new d ok k holds (unsigned ms sg ix calls (List.mem_cons_self ..))
        unfold Kept at kept
        rw [after] at kept
        exact ⟨kept.1.trans holds.1, kept.2.1, kept.2.2⟩
      | @other _ p notOurs rules same =>
        have found : ∃ a, c.accts k = some a := by
          cases get : c.accts k with
          | none => exact absurd (by unfold Chain.acctOrEmpty; rw [get]) there
          | some a => exact ⟨a, rfl⟩
        obtain ⟨a, get⟩ := found
        have here : c.acctOrEmpty k = a := by
          unfold Chain.acctOrEmpty
          rw [get]
        have ours : a.owner ≠ p := by
          rw [← here, holds.1]
          exact fun h => notOurs h.symm
        obtain ⟨lamports, more, next⟩ := rules.ownerRule k a get ours
        have there_ : mid.acctOrEmpty k = { a with lamports := lamports } := by
          unfold Chain.acctOrEmpty
          rw [next]
        rw [there_, here]
        exact ⟨here ▸ holds.1, rfl, more⟩
    have alive : (mid.acctOrEmpty k).lamports ≠ 0 := by
      intro none
      have least := now.2.2
      rw [none] at least
      exact there (UInt64.toNat_inj.mp (Nat.le_zero.mp least))
    have later := ih ⟨now.1, now.2.1 ▸ holds.2.1, now.2.1 ▸ holds.2.2⟩ alive fun ms sg ix calls member =>
      now.2.1 ▸ unsigned ms sg ix calls (List.mem_cons_of_mem _ member)
    exact ⟨later.1, later.2.1.trans now.2.1, Nat.le_trans now.2.2 later.2.2⟩
  | @reap c _ es rest ih =>
    have same : (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k := by
      cases get : c.accts k with
      | none => exact absurd (by unfold Chain.acctOrEmpty; rw [get]) there
      | some a =>
        have funded : a.lamports ≠ 0 := by
          have here : c.acctOrEmpty k = a := by
            unfold Chain.acctOrEmpty
            rw [get]
          exact here ▸ there
        have kept : (a.lamports == 0) = false := beq_false_of_ne funded
        unfold Chain.acctOrEmpty reapZeroLamportAccounts
        simp only [get, kept, Bool.false_eq_true, ↓reduceIte]
    rw [same] at ih
    exact ih holds there unsigned
  | @time c mid _ es slot accts rest ih =>
    have same : mid.acctOrEmpty k = c.acctOrEmpty k := by
      unfold Chain.acctOrEmpty
      rw [accts]
    rw [same] at ih
    exact ih holds there unsigned

end Percolator.Insurance.Derive.Audit

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Derive.Audit."
