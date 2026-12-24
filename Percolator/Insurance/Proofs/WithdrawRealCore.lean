import Percolator.Core.Proofs.RealCall
import Percolator.Insurance.Proofs.WithdrawAfterRequest
import Percolator.Insurance.Proofs.WithdrawArrives
import Percolator.Insurance.Proofs.WithdrawExamples
import Percolator.Insurance.Proofs.WithdrawOrForfeit

/-!
# Percolator.Insurance.Proofs.WithdrawRealCore

Op 2 and Op 8 `Withdraw`: for each kind of pool a withdrawal that works with the real Core. That Core accepts the
payment is Core's own promise (`PotPayout.works`), used on the chain that the pool made: the shares are given up, and
the pool signs.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.WithdrawRealCore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec Percolator.Insurance.Audit
open Percolator.Insurance.Abi Percolator.Core.Abi
open Percolator.Core.Audit.PotPayout (Pot Call exampleDex)
open Percolator.Core.Proofs (RealCall)
open WithdrawExamples WithdrawArrives
open Percolator.Insurance.Proofs.DepositPromises (withWords)

/-- The chain when Core is asked: 400 shares fewer in the pool. (The receipt is not shown to Core.) -/
def asked (kind : PoolKind) : Chain :=
  mkInsChain 200 [poolAccount kind false 1_600, exampleDex, marketAccount (address kind false).1 0, openDestAcct,
    abiMintAcct, openVaultAcct]

def callAccounts (kind : PoolKind) : List (Pubkey × Bool × Bool) :=
  [(abiDexKey, false, false), (abiWMktKey, true, false), ((address kind false).1, false, true),
   (abiWDestKey, true, false), (abiWMintKey, false, false), (abiVaultKey, true, false), (splTokenProgId, false, false)]

/-- 400 of 2,000 shares are worth 2,000 of the 10,000. -/
def callData (kind : PoolKind) : List UInt8 := (potOf kind).op :: u64ToLeBytes 2_000

/-! ### The payment, run by Core -/

def coreCall (kind : PoolKind) : Call (potOf kind) where
  c := asked kind
  pid := abiVaultPid
  sg := [(address kind false).1]
  ix := ⟨(callData kind).toArray⟩
  metas := metasOf (callAccounts kind)
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 7
  fits := by
    cases kind
    all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  opcode := by
    cases kind
    all_goals decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem coreAllowed (kind : PoolKind) : (coreCall kind).Allowed := by
  cases kind
  all_goals
    unfold Call.Allowed Attempt.Distinct IsRecord
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    all_goals
      first
        | decide +kernel
        | exact List.mem_singleton_self _
        | (change metaIsWritable _ _ = true
           decide +kernel)

theorem coreReady (kind : PoolKind) : (coreCall kind).TokensReady := by
  cases kind
  all_goals
    refine ⟨?_, show ed25519IsOffCurve abiVaultKey = true by decide +kernel, by decide +kernel⟩
    constructor
    all_goals decide +kernel

theorem coreOk (kind : PoolKind) : (coreCall kind).ok := by
  refine Percolator.Core.Audit.PotPayout.works _ _ (coreAllowed kind) (coreReady kind) ?_
  cases kind
  all_goals exact ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

/-- The payment is one successful instruction of Core. -/
theorem coreRan (kind : PoolKind) : CalleeRan abiVaultPid Percolator.Core.program (callData kind) (callAccounts kind)
    (asked kind) (coreCall kind).committed := by
  obtain ⟨post, ran⟩ := coreOk kind
  have committed : (coreCall kind).committed =
      commitIx (asked kind) (metasOf (callAccounts kind)) [(address kind false).1] post := by
    unfold Attempt.committed
    rw [ran]
    rfl
  have entry : Percolator.Core.program ACC_MEM_LO (coreCall kind).start = .ok () post :=
    (Percolator.Core.routes (listed (potOf kind)) _ _ _ _ _ (coreCall kind).start (coreCall kind).fits rfl
      (coreCall kind).opcode.1 (coreCall kind).opcode.2).trans ran
  refine ⟨defaultCpiHandler, [], fun _ _ => none, [(address kind false).1], (coreCall kind).ix, post,
    defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked_nil, rfl, fun k => ?_, (coreCall kind).fits, entry,
    committed⟩
  constructor
  · intro member
    rw [List.mem_singleton.mp member]
    exact ⟨false, by simp [callAccounts]⟩
  · rintro ⟨w, member⟩
    simp only [callAccounts, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, Bool.true_eq_false,
      and_false, false_or, and_true] at member
    exact List.mem_singleton.mpr member.1

/-- Core leaves the owner, the lamports and the size of every account as they are. -/
theorem coreKept (kind : PoolKind) : ∀ a ∈ callAccounts kind,
    ((coreCall kind).committed.acctOrEmpty a.1).owner = ((asked kind).acctOrEmpty a.1).owner ∧
    ((coreCall kind).committed.acctOrEmpty a.1).lamports = ((asked kind).acctOrEmpty a.1).lamports ∧
    ((coreCall kind).committed.acctOrEmpty a.1).data.size = ((asked kind).acctOrEmpty a.1).data.size := by
  have others := (Percolator.Core.Audit.PotPayout.nothingElseChanges _ _ (coreOk kind)).1
  obtain ⟨paid, _, _, only, size, _⟩ := corePays (potOf kind) (coreRan kind)
  have plain (k : Pubkey) (at_ : k = abiVaultKey ∨ k = abiWDestKey) :
      ((asked kind).acctOrEmpty k).splIsNative = 0 := by
    rcases at_ with rfl | rfl
    all_goals
      cases kind
      all_goals decide +kernel
  intro a member
  by_cases here : a.1 ∈ [abiWMktKey, abiWDestKey, abiVaultKey]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at here
    rcases here with is | is | is
    · rw [is]
      exact ⟨congrArg (·.owner) only, congrArg (·.lamports) only, size⟩
    · rw [is]
      have bytes := paid.destinationBytes
      exact ⟨bytes.1, bytes.2.2.1 (plain _ (.inr rfl)), bytes.2.1⟩
    · rw [is]
      have bytes := paid.sourceBytes
      exact ⟨bytes.1, bytes.2.2.1 (plain _ (.inl rfl)), bytes.2.1⟩
  · have same : (coreCall kind).committed.acctOrEmpty a.1 = (asked kind).acctOrEmpty a.1 := others a.1 here
    rw [same]
    exact ⟨rfl, rfl, rfl⟩

def payment (kind : PoolKind) : RealCall where
  program := abiVaultPid
  entry := Percolator.Core.program
  data := callData kind
  accounts := callAccounts kind
  start := asked kind
  left := (coreCall kind).committed
  ran := coreRan kind
  kept := coreKept kind
  small := by
    cases kind
    all_goals decide +kernel

/-! ### The withdrawal -/

/-- The first example of `WithdrawExamples`, with the real Core. -/
noncomputable def attempt (kind : PoolKind) : Audit.Withdraw kind :=
  { WithdrawExamples.attempt kind false false with
    cpi := (payment kind).cpi
    linked := [pubkeyToBytes abiVaultPid]
    policy := by
      refine (payment kind).policy (show abiVaultPid ≠ _ by decide) (show abiVaultPid ≠ _ by decide) ?_
      cases kind
      all_goals
        change ∀ a ∈ callAccounts _, a.2.1 = true → ((asked _).acctOrEmpty a.1).owner ≠ insPid
        decide +kernel
    unlinked := by
      unfold PinnedUnlinked
      decide +kernel }

/-- Who may withdraw, and how much, does not depend on the called programs. -/
theorem same_rules {kind : PoolKind} (d : Audit.Withdraw kind) (cpi : VerifyCpiHandler) (linked : List (List UInt8))
    (policy : CpiPolicyNested d.pid cpi) (unlinked : PinnedUnlinked linked) :
    let e : Audit.Withdraw kind := { d with cpi, linked, policy, unlinked }
    (d.Allowed → e.Allowed) ∧ d.payout = e.payout := by
  obtain ⟨c, pid, sg, ix, metas, _, _, _, _, _, _, _, _⟩ := d
  exact ⟨id, rfl⟩

theorem eq_of_same {a b : ChainAcct} (same : SameAcct a b) : a = b := by
  cases a
  cases b
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same
  rfl

/-- What the withdrawal wrote, on any chain. -/
theorem after_writes {kind : PoolKind} (d : Audit.Withdraw kind) {c₁ : Chain}
    (wrote : Wrote d.c c₁ d.pid (WithdrawPromises.written d)) :
    (d.pool.old.lamports ≠ 0 → c₁.acctOrEmpty d.pool.key = withWords d.pool.old
      (Pool.set [.totalShares (d.pool.before.totalShares - byteArrayReadU64 d.ix 1)]).words) ∧
    ∀ k, k ≠ d.pool.key → k ≠ d.receipt.key → c₁.acctOrEmpty k = d.c.acctOrEmpty k := by
  refine ⟨fun live => ?_, fun k pool receipt => wrote.others k ?_⟩
  · change (d.c.acctOrEmpty d.pool.key).lamports ≠ 0 at live
    change _ = withWords (d.c.acctOrEmpty d.pool.key) _
    cases get : d.c.accts d.pool.key with
    | none => exact absurd (by rw [Chain.acctOrEmpty, get]) live
    | some a =>
      have found : c₁.accts d.pool.key = _ := wrote.written _ (List.mem_ofFn.mpr ⟨0, rfl⟩) a get
      unfold Chain.acctOrEmpty
      rw [found, get]
      exact congrArg (fun data => { a with data }) (DslLifecycle.contract_words_apply_data ..)
  · change k ∉ [d.pool.key, d.receipt.key]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨pool, receipt⟩

theorem fewer (kind : PoolKind) : withWords (poolAccount kind false 2_000) (Pool.set [.totalShares 1_600]).words =
    poolAccount kind false 1_600 := by
  refine eq_of_same ?_
  cases kind
  all_goals decide +kernel

theorem pool_before (kind : PoolKind) :
    (mkInsChain 200 (accounts kind false 0)).acctOrEmpty (address kind false).1 = poolAccount kind false 2_000 := by
  refine eq_of_same ?_
  cases kind
  all_goals decide +kernel

theorem pool_asked (kind : PoolKind) :
    (asked kind).acctOrEmpty (address kind false).1 = poolAccount kind false 1_600 := by
  refine eq_of_same ?_
  cases kind
  all_goals decide +kernel

theorem rest_same (kind : PoolKind) : ∀ k ∈ [abiDexKey, abiWMktKey, abiWDestKey, abiWMintKey, abiVaultKey,
    splTokenProgId], (k ≠ (address kind false).1 ∧ k ≠ insReceiptKey) ∧
      SameAcct ((mkInsChain 200 (accounts kind false 0)).acctOrEmpty k) ((asked kind).acctOrEmpty k) := by
  cases kind
  all_goals decide +kernel

/-- Core is shown the accounts as the withdrawal left them. -/
theorem shown (kind : PoolKind) {c₀ c₁ : Chain} (start : c₀ = mkInsChain 200 (accounts kind false 0))
    (pool : c₁.acctOrEmpty (address kind false).1 =
      withWords (c₀.acctOrEmpty (address kind false).1) (Pool.set [.totalShares 1_600]).words)
    (others : ∀ k, k ≠ (address kind false).1 → k ≠ insReceiptKey → c₁.acctOrEmpty k = c₀.acctOrEmpty k) :
    ∀ a ∈ callAccounts kind, c₁.acctOrEmpty a.1 = (asked kind).acctOrEmpty a.1 := by
  have other (k : Pubkey) (member : k ∈ [abiDexKey, abiWMktKey, abiWDestKey, abiWMintKey, abiVaultKey,
      splTokenProgId]) : c₁.acctOrEmpty k = (asked kind).acctOrEmpty k := by
    obtain ⟨⟨notPool, notReceipt⟩, same⟩ := rest_same kind k member
    rw [others k notPool notReceipt, start]
    exact eq_of_same same
  have pool' : c₁.acctOrEmpty (address kind false).1 = (asked kind).acctOrEmpty (address kind false).1 := by
    rw [pool, start, pool_before, fewer, pool_asked]
  intro a member
  unfold callAccounts at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact other _ (by simp only [List.mem_cons, true_or])
  · exact other _ (by simp only [List.mem_cons, true_or, or_true])
  · exact pool'
  all_goals exact other _ (by simp only [List.mem_cons, true_or, or_true])

theorem works (kind : PoolKind) : (attempt kind).ok := by
  have rules := same_rules (WithdrawExamples.attempt kind false false) (payment kind).cpi [pubkeyToBytes abiVaultPid]
    (attempt kind).policy (attempt kind).unlinked
  have payout : (WithdrawExamples.attempt kind false false).payout = 2_000 := by
    cases kind
    all_goals decide +kernel
  have request : (attempt kind).request = callData kind := by
    unfold Audit.Withdraw.request
    rw [show (attempt kind).payout = 2_000 from rules.2.symm.trans payout]
    cases kind
    all_goals rfl
  refine WithdrawPromises.works_when (attempt kind) (rules.1 ?_) (accepts kind false false).1 fun c₁ wrote => ?_
  · exact ⟨formed .., lives .., (due ..).1, (due ..).2⟩
  · rw [request]
    obtain ⟨pool, others⟩ := after_writes (attempt kind) wrote
    have left : (attempt kind).pool.before.totalShares - byteArrayReadU64 (attempt kind).ix 1 = 1_600 := by
      change (Pool.readBytes ((mkInsChain 200 (accounts kind false 0)).acctOrEmpty
        (address kind false).1).data).totalShares - byteArrayReadU64 (packet kind) 1 = 1_600
      cases kind
      all_goals decide +kernel
    rw [left] at pool
    exact (payment kind).accepts (shown kind rfl (pool (formed kind false false).2.2.2.2.2.2.2.1.1) others)

/-- For both kinds. -/
theorem real : ∀ kind, ∃ d : Audit.Withdraw kind, d.ok ∧ d.CoreIsDeployed :=
  fun kind => ⟨attempt kind, works kind, (payment kind).deployed⟩

theorem promises : Withdraw.Promises :=
  ⟨WithdrawPromises.onlyAndAlways, WithdrawPromises.pays, WithdrawPromises.poolHasFewer,
    WithdrawPromises.receiptHasFewer, WithdrawPromises.othersDoNotLose, WithdrawPromises.nothingElse,
    WithdrawOrForfeit.nobody_is_stuck, payoutArrives, WithdrawAfterRequest.leadsOut, stand_in.1,
    stand_in.2, WithdrawAfterRequest.example_, real⟩

end Percolator.Insurance.Proofs.WithdrawRealCore

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.WithdrawRealCore."
