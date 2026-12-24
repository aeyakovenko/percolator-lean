import Percolator.Core.Proofs.PotPayoutRuns
import Percolator.Insurance.Proofs.WithdrawPromises
import Percolator.Insurance.Proofs.WithdrawArrives
import LeanSVM.Verify.CalleeAnswers
import LeanSVM.Verify.CalleeDeployed
import Percolator.Core.Proofs.RealCall
import Percolator.Insurance.Proofs.WithdrawRealCore

/-!
# Percolator.Insurance.Proofs.WithdrawRealPays

`Withdraw`, when Core is the real one: if Core would pay, and a call that would succeed does succeed
(`AnswersIfRuns`), the withdrawal succeeds. So nothing is assumed about what Core answers, only about Solana.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.WithdrawRealPays

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec Percolator.Insurance.Audit
open Percolator.Core.Audit.PotPayout (Call)
open Percolator.Insurance.Abi Percolator.Core.Abi
open WithdrawArrives (potOf)

variable {kind : PoolKind} (d : Audit.Withdraw kind)

/-- Core would pay, if it were asked now: its own rules for this payment hold, on the chain as it is. -/
def CoreWouldPay : Prop :=
  (∀ a ∈ [d.mkt.old, d.dest.old, d.vault.old], a.executable = false) ∧ d.pid ≠ splTokenProgId ∧
  ∃ core : Call (potOf kind), core.c = d.c ∧ core.pid = d.core.key ∧ core.metas = metasOf d.asked ∧
    core.ix.data.toList = d.request ∧ core.sg = [d.pool.key] ∧ core.Allowed ∧ core.TokensReady ∧
    LocalTxSetup core.c core.metas core.sg core.ix core.pid

/-- A call of Core that would succeed does succeed, when the pool and the receipt have their new data. -/
def CoreAnswers : Prop :=
  ∀ c₁ : Chain, (∀ k, k ≠ d.pool.key → k ≠ d.receipt.key → c₁.acctOrEmpty k = d.c.acctOrEmpty k) →
    (∀ k, c₁.acctOrEmpty k = { d.c.acctOrEmpty k with data := (c₁.acctOrEmpty k).data } ∧
      (c₁.acctOrEmpty k).data.size = (d.c.acctOrEmpty k).data.size) →
    AnswersIfRuns d.cpi d.pid d.core.key Percolator.Core.program d.request d.asked c₁

/-- Core would still pay when the pool and the receipt have other data of the same length. -/
theorem still (formed : d.WellFormed) (would : CoreWouldPay d) {c₁ : Chain}
    (others : ∀ k, k ≠ d.pool.key → k ≠ d.receipt.key → c₁.acctOrEmpty k = d.c.acctOrEmpty k)
    (same : ∀ k, (c₁.acctOrEmpty k).data.size = (d.c.acctOrEmpty k).data.size) :
    ∃ core₁ : Call (potOf kind), core₁.c = c₁ ∧ core₁.pid = d.core.key ∧ core₁.metas = metasOf d.asked ∧
      core₁.ix.data.toList = d.request ∧ core₁.sg = [d.pool.key] ∧ core₁.Allowed ∧ core₁.TokensReady ∧
      LocalTxSetup core₁.c core₁.metas core₁.sg core₁.ix core₁.pid := by
  obtain ⟨-, -, core, onChain, isCore, listed, data, signed, allowed, ready, setup⟩ := would
  obtain ⟨count, _, distinct, _, _, _, _, _, _, _, _, _, apart, _⟩ := formed
  have different (i j : Fin 10) (ne : i ≠ j) : d.key i ≠ d.key j := d.apart_of_distinct count distinct ne
  have setup₁ : LocalTxSetup c₁ core.metas core.sg core.ix core.pid :=
    ⟨fun m hm => by
      rw [same m.key, ← onChain]
      exact setup.sizes m hm, setup.count, setup.packet, setup.keys⟩
  have seven : core.metas.length = 7 := by
    rw [listed]
    rfl
  have kept (i : Nat) (small : i < 7) (notPool : i ≠ 2) :
      c₁.acctOrEmpty (core.metas[i]'(seven ▸ small)).key =
        core.c.acctOrEmpty (core.metas[i]'(seven ▸ small)).key := by
    rw [onChain, List.getElem_of_eq listed]
    have pool (j : Fin 10) (ne : j ≠ 0 ∧ j ≠ 1) : d.key j ≠ d.pool.key ∧ d.key j ≠ d.receipt.key :=
      ⟨different _ _ ne.1, different _ _ ne.2⟩
    match i, small, notPool with
    | 0, _, _ => exact others _ (pool 3 (by decide)).1 (pool 3 (by decide)).2
    | 1, _, _ => exact others _ (pool 4 (by decide)).1 (pool 4 (by decide)).2
    | 3, _, _ => exact others _ (pool 5 (by decide)).1 (pool 5 (by decide)).2
    | 4, _, _ => exact others _ (pool 6 (by decide)).1 (pool 6 (by decide)).2
    | 5, _, _ => exact others _ (pool 7 (by decide)).1 (pool 7 (by decide)).2
    | 6, _, _ => exact others _ (pool 8 (by decide)).1 (pool 8 (by decide)).2
  let core₁ : Call (potOf kind) :=
    { core with
      c := c₁
      fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes setup₁.count setup₁.packet setup₁.sizes }
  have dexOld : core₁.dex.old = core.dex.old := kept 0 (by decide) (by decide)
  have mktOld : core₁.mkt.old = core.mkt.old := kept 1 (by decide) (by decide)
  have destOld : core₁.dest.old = core.dest.old := kept 3 (by decide) (by decide)
  have mintOld : core₁.mint.old = core.mint.old := kept 4 (by decide) (by decide)
  have vaultOld : core₁.vault.old = core.vault.old := kept 5 (by decide) (by decide)
  have dexRead : core₁.dex.before = core.dex.before := by
    change core.dex.read core₁.dex.old.data = core.dex.read core.dex.old.data
    rw [dexOld]
  have mktRead : core₁.mkt.before = core.mkt.before := by
    change core.mkt.read core₁.mkt.old.data = core.mkt.read core.mkt.old.data
    rw [mktOld]
  have allowed₁ : core₁.Allowed := by
    unfold Percolator.Core.Audit.PotPayout.Call.Allowed at allowed ⊢
    rw [dexOld, mktOld, destOld, vaultOld, dexRead, mktRead]
    exact allowed
  have ready₁ : core₁.TokensReady := by
    unfold Percolator.Core.Audit.PotPayout.Call.TokensReady at ready ⊢
    rw [dexRead, mintOld, destOld, vaultOld]
    exact ready
  exact ⟨core₁, rfl, isCore, listed, data, signed, allowed₁, ready₁, setup₁⟩

theorem coreAccepts (formed : d.WellFormed) (would : CoreWouldPay d) (answers : CoreAnswers d) : d.CoreAccepts := by
  refine ⟨would.1, fun c₁ others same => ?_⟩
  have apart : d.core.key ≠ d.pid := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, apart, _⟩ := formed
    exact apart
  obtain ⟨core, onChain, isCore, listed, data, signed, allowed, ready, setup⟩ :=
    still d formed would others fun k => (same k).2
  have run := Percolator.Core.Audit.PotPayout.runs core allowed ready setup (caller := d.pid)
    (by exact would.2.1) (accounts := d.asked) listed (fun key => by
      rw [signed]
      simp [Audit.Withdraw.asked])
  rw [isCore, data, onChain] at run
  exact answers c₁ others same apart run

/-! ### The assumptions can all hold

A `cpi` that runs the real Core on whatever data the pool has when Core is asked, so that every premise of
`succeeds` holds together with `CoreIsDeployed`. -/

section Witness
variable (formed : d.WellFormed) (would : CoreWouldPay d)

/-- The chain as it is, with other data in the pool. -/
def chainAt (b : ByteArray) : Chain :=
  { d.c with
    accts := fun k => if k = d.pool.key then some { d.c.acctOrEmpty d.pool.key with data := b } else d.c.accts k
    keysConsistent := fun k a found => by
      split at found
      · next is =>
        cases found
        exact (HandlerCpiWriteback.acctOrEmpty_key d.c d.pool.key).trans is.symm
      · exact d.c.keysConsistent k a found }

theorem chainAt_other (b : ByteArray) {k : Pubkey} (ne : k ≠ d.pool.key) :
    (chainAt d b).acctOrEmpty k = d.c.acctOrEmpty k := by
  simp only [Chain.acctOrEmpty, chainAt, ite_eq_right ne]

theorem chainAt_pool (b : ByteArray) :
    (chainAt d b).acctOrEmpty d.pool.key = { d.c.acctOrEmpty d.pool.key with data := b } := by
  simp only [Chain.acctOrEmpty, chainAt, ite_true]

/-- The data that the pool can have when Core is asked. -/
abbrev PoolData : Type := { b : ByteArray // b.size = (d.c.acctOrEmpty d.pool.key).data.size }

theorem chainAt_same (b : PoolData d) (k : Pubkey) :
    ((chainAt d b.val).acctOrEmpty k).data.size = (d.c.acctOrEmpty k).data.size := by
  by_cases is : k = d.pool.key
  · rw [is, chainAt_pool]
    exact b.property
  · rw [chainAt_other d _ is]

/-- What one successful instruction of Core leaves, on `chainAt`. -/
theorem instruction (formed : d.WellFormed) (b : PoolData d)
    (natives : ∀ k ∈ [d.vault.key, d.dest.key], (d.c.acctOrEmpty k).splIsNative = 0) (k : Call (potOf kind))
    (onChain : k.c = chainAt d b.val) (isCore : k.pid = d.core.key) (isAsked : k.metas = metasOf d.asked)
    (data : k.ix.data.toList = d.request) (signed : k.sg = [d.pool.key]) (allowed : k.Allowed)
    (ready : k.TokensReady) (setup : LocalTxSetup k.c k.metas k.sg k.ix k.pid) :
    CalleeRan d.core.key Percolator.Core.program d.request d.asked (chainAt d b.val) k.committed ∧
    (∀ a ∈ d.asked, (k.committed.acctOrEmpty a.1).owner = ((chainAt d b.val).acctOrEmpty a.1).owner ∧
      (k.committed.acctOrEmpty a.1).lamports = ((chainAt d b.val).acctOrEmpty a.1).lamports ∧
      (k.committed.acctOrEmpty a.1).data.size = ((chainAt d b.val).acctOrEmpty a.1).data.size) ∧
    ∀ a ∈ d.asked, ((chainAt d b.val).acctOrEmpty a.1).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
  have ok : k.ok := Percolator.Core.Audit.PotPayout.works _ _ allowed ready setup
  have ran : CalleeRan d.core.key Percolator.Core.program d.request d.asked (chainAt d b.val) k.committed := by
    obtain ⟨post, run⟩ := ok
    have committed : k.committed = commitIx k.c k.metas k.sg post := by
      unfold Attempt.committed
      rw [run]
    have entry : Percolator.Core.program ACC_MEM_LO k.start = .ok () post :=
      (Percolator.Core.routes (WithdrawArrives.listed (potOf kind)) _ _ _ _ _ k.start k.fits rfl k.opcode.1
        k.opcode.2).trans run
    rw [committed, onChain, isAsked]
    refine ⟨k.cpi, k.linked, k.returns, k.sg, k.ix, post, isCore ▸ k.policy, k.unlinked, data, fun key => ?_, ?_,
      ?_, ?_⟩
    · rw [signed]
      simp [Audit.Withdraw.asked]
    · rw [← onChain, ← isAsked]
      exact k.fits
    · rw [← onChain, ← isAsked, ← isCore]
      exact entry
    · rfl
  have only := (Percolator.Core.Audit.PotPayout.nothingElseChanges _ _ ok).1
  unfold Attempt.OnlyChanges at only
  have seven : k.metas.length = 7 := by
    rw [isAsked]
    rfl
  have mktKey : k.mkt.key = d.mkt.key := by
    change (k.metas[1]'(by omega)).key = _
    rw [List.getElem_of_eq isAsked]
    rfl
  have destKey : k.dest.key = d.dest.key := by
    change (k.metas[3]'(by omega)).key = _
    rw [List.getElem_of_eq isAsked]
    rfl
  have vaultKey : k.vault.key = d.vault.key := by
    change (k.metas[5]'(by omega)).key = _
    rw [List.getElem_of_eq isAsked]
    rfl
  rw [mktKey, destKey, vaultKey, onChain] at only
  have paid := WithdrawArrives.corePays (potOf kind) (core := d.core.key) (dex := d.dex.key) (market := d.mkt.key)
    (pool := d.pool.key) (dest := d.dest.key) (mint := d.mint.key) (vault := d.vault.key) (token := d.token.key)
    (amount := UInt64.ofNat d.payout) (c := chainAt d b.val) (c' := k.committed) (by
      have code : d.request = (potOf kind).op :: u64ToLeBytes (UInt64.ofNat d.payout) := by
        cases kind
        all_goals rfl
      rw [← code]
      exact ran)
  have different (i j : Fin 10) (ne : i ≠ j) : d.key i ≠ d.key j :=
    d.apart_of_distinct formed.1 formed.2.2.1 ne
  have plain (key : Pubkey) (member : key ∈ [d.vault.key, d.dest.key]) :
      ((chainAt d b.val).acctOrEmpty key).splIsNative = 0 := by
    have notPool : key ≠ d.pool.key := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact different 7 0 (by decide)
      · exact different 5 0 (by decide)
    rw [chainAt_other d _ notPool]
    exact natives key member
  refine ⟨ran, fun a _ => ?_, fun a member => ?_⟩
  · obtain ⟨moved, _, _, market, size, _⟩ := paid
    by_cases here : a.1 ∈ [d.mkt.key, d.dest.key, d.vault.key]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at here
      rcases here with is | is | is
      · rw [is]
        exact ⟨congrArg (·.owner) market, congrArg (·.lamports) market, size⟩
      · rw [is]
        have bytes := moved.destinationBytes
        exact ⟨bytes.1, bytes.2.2.1 (plain _ (by simp)), bytes.2.1⟩
      · rw [is]
        have bytes := moved.sourceBytes
        exact ⟨bytes.1, bytes.2.2.1 (plain _ (by simp)), bytes.2.1⟩
    · rw [only a.1 here]
      exact ⟨rfl, rfl, rfl⟩
  · rw [← onChain]
    have listedKey : (⟨a.1, a.2.1⟩ : TxAccMeta) ∈ k.metas := by
      rw [isAsked]
      exact List.mem_map.mpr ⟨a, member, rfl⟩
    exact setup.sizes _ listedKey

/-- The payment as one instruction of Core, run on `chainAt`. -/
noncomputable def paymentAt (natives : ∀ k ∈ [d.vault.key, d.dest.key], (d.c.acctOrEmpty k).splIsNative = 0)
    (b : PoolData d) : Core.Proofs.RealCall :=
  have found := still d formed would (fun _ ne _ => chainAt_other d b.val ne) (chainAt_same d b)
  have spec := Classical.choose_spec found
  have facts := instruction d formed b natives (Classical.choose found) spec.1 spec.2.1 spec.2.2.1 spec.2.2.2.1
    spec.2.2.2.2.1 spec.2.2.2.2.2.1 spec.2.2.2.2.2.2.1 spec.2.2.2.2.2.2.2
  { program := d.core.key
    entry := Percolator.Core.program
    data := d.request
    accounts := d.asked
    start := chainAt d b.val
    left := (Classical.choose found).committed
    ran := facts.1
    kept := facts.2.1
    small := facts.2.2 }

open Classical in
/-- Answers a call of Core that shows the accounts as they are, with any data in the pool. -/
noncomputable def answering (natives : ∀ k ∈ [d.vault.key, d.dest.key], (d.c.acctOrEmpty k).splIsNative = 0) :
    VerifyCpiHandler := fun mem inv =>
  if memReadPubkey mem inv.progKeyPtr = d.core.key then
    if h : ∃ b : PoolData d, Presents mem inv d.core.key d.request d.asked (chainAt d b.val) then
      (0, (paymentAt d formed would natives h.choose).written mem inv)
    else (1, mem)
  else defaultCpiHandler mem inv

include formed would in
/-- The premises about the called programs hold together: Core deployed, the Solana rules, and Core's answer. -/
theorem premises_together (natives : ∀ k ∈ [d.vault.key, d.dest.key], (d.c.acctOrEmpty k).splIsNative = 0)
    (notToken : d.core.key ≠ splTokenProgId) (notSystem : d.core.key ≠ systemProgId)
    (ownerless : ∀ k ∈ [d.mkt.key, d.dest.key, d.vault.key], (d.c.acctOrEmpty k).owner ≠ d.pid) :
    CpiPolicyNested d.pid (answering d formed would natives) ∧
      Deployed d.core.key Percolator.Core.program (answering d formed would natives) [pubkeyToBytes d.core.key] ∧
      ∀ c₁ : Chain, (∀ k, k ≠ d.pool.key → k ≠ d.receipt.key → c₁.acctOrEmpty k = d.c.acctOrEmpty k) →
        (∀ k, c₁.acctOrEmpty k = { d.c.acctOrEmpty k with data := (c₁.acctOrEmpty k).data } ∧
          (c₁.acctOrEmpty k).data.size = (d.c.acctOrEmpty k).data.size) →
        Accepts (answering d formed would natives) d.core.key d.request d.asked c₁ := by
  classical
  let r := paymentAt d formed would natives
  have different (i j : Fin 10) (ne : i ≠ j) : d.key i ≠ d.key j :=
    d.apart_of_distinct formed.1 formed.2.2.1 ne
  let cpi : VerifyCpiHandler := answering d formed would natives
  have some_ (mem inv) : ∃ b, cpi mem inv = (r b).cpi mem inv := by
    by_cases core : memReadPubkey mem inv.progKeyPtr = d.core.key
    · by_cases h : ∃ b : PoolData d, Presents mem inv d.core.key d.request d.asked (chainAt d b.val)
      · refine ⟨h.choose, ?_⟩
        change _ = if memReadPubkey mem inv.progKeyPtr = d.core.key then
          (if Presents mem inv d.core.key d.request d.asked (chainAt d h.choose.val)
            then (0, (r h.choose).written mem inv) else (1, mem)) else defaultCpiHandler mem inv
        simp only [cpi, answering, ite_eq_left core, dite_eq_left h, ite_eq_left h.choose_spec]
        rfl
      · refine ⟨⟨_, rfl⟩, ?_⟩
        change _ = if memReadPubkey mem inv.progKeyPtr = d.core.key then
          (if Presents mem inv d.core.key d.request d.asked (chainAt d (d.c.acctOrEmpty d.pool.key).data)
            then (0, (r ⟨_, rfl⟩).written mem inv) else (1, mem)) else defaultCpiHandler mem inv
        have not_ : ¬ Presents mem inv d.core.key d.request d.asked
            (chainAt d (d.c.acctOrEmpty d.pool.key).data) := fun p => h ⟨⟨_, rfl⟩, p⟩
        simp only [cpi, answering, ite_eq_left core, dite_eq_right h, ite_eq_right not_]
    · refine ⟨⟨_, rfl⟩, ?_⟩
      change _ = if memReadPubkey mem inv.progKeyPtr = d.core.key then _ else defaultCpiHandler mem inv
      simp only [cpi, answering, ite_eq_right core]
  have writable (b : PoolData d) : ∀ a ∈ d.asked, a.2.1 = true →
      ((chainAt d b.val).acctOrEmpty a.1).owner ≠ d.pid := by
    intro a member writes
    have listed : a.1 ∈ [d.mkt.key, d.dest.key, d.vault.key] := by
      simp only [Audit.Withdraw.asked, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp at writes ⊢
    have notPool : a.1 ≠ d.pool.key := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with is | is | is
      · rw [is]
        exact different 4 0 (by decide)
      · rw [is]
        exact different 5 0 (by decide)
      · rw [is]
        exact different 7 0 (by decide)
    rw [chainAt_other d _ notPool]
    exact ownerless _ listed
  have policy (b : PoolData d) : CpiPolicyNested d.pid (r b).cpi :=
    (r b).policy notToken notSystem (writable b)
  change CpiPolicyNested d.pid cpi ∧ Deployed _ _ cpi _ ∧ ∀ c₁ : Chain, _
  refine ⟨⟨fun mem inv known => ?_, fun mem mem' inv other self run => ?_⟩,
    ⟨List.mem_singleton.mpr rfl, fun mem inv mem' data accounts c₁ shown run => ?_⟩, fun c₁ others same => ?_⟩
  · obtain ⟨b, is⟩ := some_ mem inv
    rw [is]
    exact (policy b).1 mem inv known
  · obtain ⟨b, is⟩ := some_ mem inv
    rw [is] at run
    exact (policy b).2 mem mem' inv other self run
  · obtain ⟨b, is⟩ := some_ mem inv
    rw [is] at run
    exact (r b).deployed.2 mem inv mem' data accounts c₁ shown run
  · intro mem inv shown
    let b : PoolData d := ⟨(c₁.acctOrEmpty d.pool.key).data, (same d.pool.key).2⟩
    have held : ∀ a ∈ d.asked, c₁.acctOrEmpty a.1 = (chainAt d b.val).acctOrEmpty a.1 := by
      intro a member
      by_cases is : a.1 = d.pool.key
      · rw [is, chainAt_pool]
        exact (same d.pool.key).1
      · have notReceipt : a.1 ≠ d.receipt.key := by
          simp only [Audit.Withdraw.asked, List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact different 3 1 (by decide)
          · exact different 4 1 (by decide)
          · exact different 0 1 (by decide)
          · exact different 5 1 (by decide)
          · exact different 6 1 (by decide)
          · exact different 7 1 (by decide)
          · exact different 8 1 (by decide)
        rw [chainAt_other d _ is]
        exact others _ is notReceipt
    have here : ∃ b : PoolData d, Presents mem inv d.core.key d.request d.asked (chainAt d b.val) :=
      ⟨b, { shown with
        infos := shown.infos.trans (List.map_congr_left fun a member =>
          congrArg CpiAccountSnapshot.of (held a member))
        executable := fun i a info declared found plain =>
          shown.executable i a info declared found ((held a (List.mem_of_getElem? declared)).symm ▸ plain) }⟩
    have core : memReadPubkey mem inv.progKeyPtr = d.core.key :=
      pubkeyToBytes_injective ((memReadBytes_32_eq_pubkeyToBytes_mem _ _).symm.trans shown.program)
    obtain ⟨written, answered, limits⟩ := (r here.choose).accepts (fun _ _ => rfl) mem inv here.choose_spec
    refine ⟨written, ?_, limits⟩
    obtain ⟨b', is⟩ := some_ mem inv
    change cpi mem inv = _
    have : cpi mem inv = (r here.choose).cpi mem inv := by
      change _ = if memReadPubkey mem inv.progKeyPtr = d.core.key then
        (if Presents mem inv d.core.key d.request d.asked (chainAt d here.choose.val)
          then (0, (r here.choose).written mem inv) else (1, mem)) else defaultCpiHandler mem inv
      simp only [cpi, answering, ite_eq_left core, dite_eq_left here, ite_eq_left here.choose_spec]
      rfl
    exact this.trans answered

end Witness

/-- With the real Core: whoever may withdraw succeeds, if Core would pay. -/
theorem succeeds (may : d.Allowed) (would : CoreWouldPay d) (answers : CoreAnswers d) : d.ok :=
  WithdrawPromises.works_if d may (coreAccepts d may.1 would answers)

/-! ### An example with every premise -/

/-- Core's call for the example of `WithdrawRealCore`, on the chain before the withdrawal. -/
def now (kind : PoolKind) : Call (potOf kind) :=
  { WithdrawRealCore.coreCall kind with
    c := (WithdrawExamples.attempt kind false false).c
    fits := by
      cases kind
      all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ }

theorem wouldPay (kind : PoolKind) : CoreWouldPay (WithdrawExamples.attempt kind false false) := by
  have data : (WithdrawRealCore.coreCall kind).ix.data.toList =
      (WithdrawExamples.attempt kind false false).request := by
    cases kind
    all_goals decide +kernel
  have allowed : (now kind).Allowed := by
    cases kind
    all_goals
      unfold Percolator.Core.Audit.PotPayout.Call.Allowed Attempt.Distinct IsRecord
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_⟩
      all_goals
        first
          | decide +kernel
          | exact List.mem_singleton_self _
          | (change metaIsWritable _ _ = true
             decide +kernel)
  have ready : (now kind).TokensReady := by
    cases kind
    all_goals
      refine ⟨?_, show ed25519IsOffCurve abiVaultKey = true by decide +kernel, by decide +kernel⟩
      constructor
      all_goals decide +kernel
  have setup : LocalTxSetup (now kind).c (now kind).metas (now kind).sg (now kind).ix (now kind).pid := by
    cases kind
    all_goals exact ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  refine ⟨?_, ?_, now kind, rfl, ?_, ?_, data, ?_, allowed, ready, setup⟩
  all_goals
    cases kind
    all_goals decide +kernel

/-- What the premises say does not depend on the called programs. -/
theorem same_premises (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (policy : CpiPolicyNested d.pid cpi)
    (unlinked : PinnedUnlinked linked) :
    let e : Audit.Withdraw kind := { d with cpi, linked, policy, unlinked }
    (CoreWouldPay d → CoreWouldPay e) ∧ e.core.key = d.core.key ∧ e.request = d.request ∧ e.asked = d.asked ∧
      e.c = d.c ∧ e.pid = d.pid ∧ e.pool.key = d.pool.key ∧ e.receipt.key = d.receipt.key := by
  intro e
  have request : e.request = d.request := by
    have payout : e.payout = d.payout := (WithdrawRealCore.same_rules d cpi linked policy unlinked).2.symm
    unfold Audit.Withdraw.request
    rw [payout]
    cases kind
    all_goals rfl
  refine ⟨fun would => ?_, rfl, request, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨plain, other, core, onChain, isCore, listed, data, signed, allowed, ready, setup⟩ := would
  exact ⟨plain, other, core, onChain, isCore, listed, data.trans request.symm, signed, allowed, ready, setup⟩

/-- `succeeds` is not empty: a withdrawal of each kind with every premise, Core deployed among them. -/
theorem example_ (kind : PoolKind) : ∃ d : Audit.Withdraw kind,
    d.Allowed ∧ CoreWouldPay d ∧ CoreAnswers d ∧ d.CoreIsDeployed ∧ d.ok := by
  have would := wouldPay kind
  have formed : (WithdrawExamples.attempt kind false false).WellFormed := WithdrawExamples.formed ..
  have may : (WithdrawExamples.attempt kind false false).Allowed :=
    ⟨formed, WithdrawExamples.lives .., (WithdrawExamples.due ..).1, (WithdrawExamples.due ..).2⟩
  have natives : ∀ k ∈ [(WithdrawExamples.attempt kind false false).vault.key,
      (WithdrawExamples.attempt kind false false).dest.key],
      ((WithdrawExamples.attempt kind false false).c.acctOrEmpty k).splIsNative = 0 := by
    cases kind
    all_goals decide +kernel
  have notToken : (WithdrawExamples.attempt kind false false).core.key ≠ splTokenProgId := by
    cases kind
    all_goals decide +kernel
  have notSystem : (WithdrawExamples.attempt kind false false).core.key ≠ systemProgId := by
    cases kind
    all_goals decide +kernel
  have ownerless : ∀ k ∈ [(WithdrawExamples.attempt kind false false).mkt.key,
      (WithdrawExamples.attempt kind false false).dest.key, (WithdrawExamples.attempt kind false false).vault.key],
      ((WithdrawExamples.attempt kind false false).c.acctOrEmpty k).owner ≠
        (WithdrawExamples.attempt kind false false).pid := by
    cases kind
    all_goals decide +kernel
  obtain ⟨policy, deployed, accepts⟩ :=
    premises_together _ formed would natives notToken notSystem ownerless
  let d : Audit.Withdraw kind :=
    { WithdrawExamples.attempt kind false false with
      cpi := answering _ formed would natives
      linked := [pubkeyToBytes (WithdrawExamples.attempt kind false false).core.key]
      policy := policy
      unlinked := by
        cases kind
        all_goals
          unfold PinnedUnlinked
          decide +kernel }
  have same := same_premises (WithdrawExamples.attempt kind false false) d.cpi d.linked policy d.unlinked
  have would' : CoreWouldPay d := same.1 would
  have may' : d.Allowed := (WithdrawRealCore.same_rules _ d.cpi d.linked policy d.unlinked).1 may
  have answers : CoreAnswers d := by
    obtain ⟨_, core, request, asked, chain, pid, pool, receipt⟩ := same
    intro c₁ others held _ _
    change Accepts d.cpi d.core.key d.request d.asked c₁
    rw [core, request, asked]
    rw [chain] at held
    exact accepts c₁ (fun k a b => (others k (pool ▸ a) (receipt ▸ b)).trans (by rw [chain]))
      (fun k => chain ▸ held k)
  exact ⟨d, may', would', answers, deployed, succeeds d may' would' answers⟩

end Percolator.Insurance.Proofs.WithdrawRealPays

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.WithdrawRealPays."
