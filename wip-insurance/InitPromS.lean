import WdExamplesS
set_option autoImplicit false
namespace Percolator.Insurance.Proofs.InitPromises
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec Percolator.Insurance.Audit
open Percolator.Core.Rec (Market)
open WithdrawConditions (sat_foreign)

theorem row (kind : PoolKind) : (kind.initOp, CheckedDispatch.exactly InsuranceModule.InitPool.count
    (Handler.createEntry (newPool kind) (initPool kind) PErr.aliasedAccounts) Err.invalidArgument) ∈ rows := by
  cases kind
  · exact .head _
  · exact .tail _ (.head _)

theorem safe (kind : PoolKind) (now : UInt64) : (initPool kind now).toUpdateN.Safe :=
  (initPool kind now).safe (tSpecs := nofun) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun _ _ _ _ _ _ _ _ _ i => i.elim0)

theorem bounded (kind : PoolKind) (now : UInt64) : (initPool kind now).toUpdateN.Bounded := by
  refine (initPool kind now).bounded (fun p hp => ?_) (fun x long sat _ => ?_)
  · simp only [initPool, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, show 0 + 4 ≤ Market.size.toNat by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ Dex.size.toNat by decide⟩
  · have mktSize := UInt64.le_iff_toNat_le.mp ((sat _ (.tail _ (.tail _ (.head _)))).minSize (by decide))
    have dexSize := UInt64.le_iff_toNat_le.mp ((sat _ (.tail _ (.tail _ (.tail _ (.head _))))).minSize (by decide))
    change 17 ≤ x.ix.size at long
    cases kind
    all_goals
      simp only [initPool]
      repeat' first
        | exact trivial
        | apply And.intro
        | intro _ _
      all_goals first
        | exact Nat.le_trans (by decide) mktSize
        | exact Nat.le_trans (by decide) dexSize
        | exact Nat.le_trans (show _ ≤ 17 by decide) long

theorem seeds_eq {kind : PoolKind} (d : Audit.InitPool kind) :
    (newPool kind).address.flatBytes d.inputs = d.seeds := by
  unfold Audit.InitPool.seeds poolSeeds
  rw [List.append_assoc, List.append_assoc]
  rfl

theorem specs_iff {kind : PoolKind} (d : Audit.InitPool kind) :
    (∀ p ∈ (initPool kind d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      d.pool.writable ∧ (d.payer.writable ∧ d.payer.signed) ∧
      IsRecordOf d.core.key d.mkt.old Market.size Market.marker ∧
      IsRecordOf d.core.key d.dex.old Dex.size MAGIC_DEX := by
  simp only [initPool, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  rw [d.sat_plain _ _ rfl rfl rfl rfl rfl, d.sat_plain _ _ rfl rfl rfl rfl rfl,
    sat_foreign d _ _ _ _ _ _ (by decide), sat_foreign d _ _ _ _ _ _ (by decide)]
  simp only [true_implies, Bool.false_eq_true, false_implies, and_true, true_and]
  exact Iff.rfl

/-- What the handler hands to the new pool. -/
def view {kind : PoolKind} (d : Audit.InitPool kind) : InitView :=
  ⟨d.cooldown, d.delay, d.mkt.before.marketId, d.core.key, d.dex.key, d.mkt.key, d.mint.key⟩

theorem reads_iff {kind : PoolKind} (d : Audit.InitPool kind) (v : InitView) :
    (initPool kind d.c.slot).read.eval d.inputs = .ok v ↔ d.mkt.before.dex = d.dex.key ∧ d.authority = d.pool.key ∧
      d.dexBefore.quoteMint = d.mint.key ∧ TokenProgramAllowed d.mint.old.owner ∧ d.cooldown ≤ MAX_COOLDOWN_SLOTS ∧ d.delay ≤ MAX_WITHDRAW_DELAY_SLOTS ∧
      view d = v := by
  cases kind
  all_goals
    simp only [initPool]
    query_ok [Market.q.dex, Market.eval_q.marketId, DslPubkeyQuery.readKey, Query.arg, keyEqConst]
    exact Iff.rfl

/-- The pool that the handler writes. -/
def written {kind : PoolKind} (d : Audit.InitPool kind) (bump : UInt8) : Pool :=
  { bump, poolKind := kind.byte, reserved := 0, cooldownSlots := d.cooldown, totalShares := 0,
    percolatorProg := d.core.key, dex := d.dex.key, market := d.mkt.key, quoteMint := d.mint.key,
    withdrawDelaySlots := d.delay, marketId := d.mkt.before.marketId }

theorem both {kind : PoolKind} (d : Audit.InitPool kind) (ok : d.ok) : d.Allowed ∧
    (New d.c.rent d.pid Pool.size d.pool ∧ ∃ bump, CanonicalBump d.seeds d.pid d.pool.key bump ∧
      d.pool.after = written d bump ∧ byteArrayReadU32 d.pool.new.data 0 = Pool.marker) ∧
    Paid d.payer (missing d.c.rent d.pool Pool.size) ∧ d.OnlyChanges [d.pool.key, d.payer.key] := by
  obtain ⟨met, made⟩ := d.met_create (initPool kind) table (row kind) (safe kind _) (bounded kind _)
    (fun i => i.elim0) ok
  obtain ⟨count, distinct, sat, v, new, read, computed⟩ := met
  have it := made v new read computed
  obtain ⟨poolW, ⟨payerW, payerS⟩, mktRec, dexRec⟩ := (specs_iff d).mp sat
  obtain ⟨dex, authority, mint, classic, cool, wait, rfl⟩ := (reads_iff d v).mp read
  have address := d.address_bump (newPool kind).owned it.address
  rw [seeds_eq] at address
  obtain ⟨fresh, paid, _, bytes⟩ := d.created ok it.created id Pool.readBytes
  have room : Pool.size.toNat ≤ (DslCreateRecord.zeroData Pool.size).size := by
    rw [DslCreateRecord.zeroData, ByteArray.size, Array.size_replicate]
    exact Nat.le_refl _
  have long : 17 ≤ d.ix.size := sorry
  refine ⟨⟨count, long, distinct, cool, wait, ⟨_, address⟩, fresh.1, poolW, authority, mktRec, dex, dexRec, mint,
    classic, payerS, payerW, it.system⟩, ⟨fresh, _, address, ?_, ?_⟩, paid, ?_⟩
  · exact (congrArg Pool.readBytes bytes).trans (Pool.readBytes_init _ _ room)
  · exact (congrArg (byteArrayReadU32 · 0) bytes).trans (Pool.init_marker _ _ room)
  · refine d.onlyChanges it.wrote (fun p member => (List.not_mem_nil member).elim) (fun k member => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    exact member.symm

theorem works_if {kind : PoolKind} (d : Audit.InitPool kind) (may : d.Allowed)
    (pays : CanPay d.payer (missing d.c.rent d.pool Pool.size)) (rent : UsualRent d.c.rent)
    (plain : d.pool.old.executable = false) (plainPayer : d.payer.old.executable = false) : d.ok := by
  obtain ⟨count, long, distinct, cool, wait, address, unused, poolW, authority, mktRec, dex, dexRec, mint,
    classic, payerS, payerW, system⟩ := may
  have inside : (newPool kind).address.bounded d.inputs := by
    have len : (UInt64.ofNat d.ix.size).toNat = d.ix.size := by
      have small := d.fits.2.2
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    simp only [newPool, PdaCheck.bounded, PdaSeeds.fits, PdaSeedItem.fits, Query.Key.fits, true_and]
    change UInt64.toNat 1 + 8 ≤ (UInt64.ofNat d.ix.size).toNat ∧ UInt64.toNat 9 + 8 ≤ (UInt64.ofNat d.ix.size).toNat
    rw [len]
    exact ⟨Nat.le_trans (by decide) long, long⟩
  refine d.meets_create (initPool kind) (create := newPool kind) table (row kind) (safe kind _) (bounded kind _)
    (fun p member => (List.not_mem_nil member).elim) long
    ⟨count, distinct, (specs_iff d).mpr ⟨poolW, ⟨payerW, payerS⟩, mktRec, dexRec⟩, view d, (),
      (reads_iff d _).mpr ⟨dex, authority, mint, classic, cool, wait, rfl⟩, rfl⟩
    (d.can_create (by rw [seeds_eq]; exact address) inside system ?_ unused poolW pays plain plainPayer rent)
    (fun i => i.elim0)
  exact d.apart_of_distinct count distinct (show InsuranceModule.InitPool.payer ≠ InsuranceModule.InitPool.pool by decide)

theorem onlyAndAlways : InitPool.OnlyAndAlwaysIfAllowed :=
  ⟨fun kind => Attempt.exactlyOf (inner := Handler.createEntry (newPool kind) (initPool kind) PErr.aliasedAccounts)
    (tooMany := Err.invalidArgument) fun d ok => d.row table (row kind) ok (by cases kind <;> decide),
    fun d => ⟨fun ok => (both d ok).1, works_if d⟩⟩

theorem writesThePool : InitPool.WritesThePool := fun d ok => (both d ok).2.1

theorem payerPays : InitPool.PayerPays := fun d ok => (both d ok).2.2

/-! ### Examples -/

open Percolator.Insurance.Abi LeanSVM.Svm.WitnessKit PoolExamples LeanSVM.Verify.CallRecordTest

def example_accounts (kind : PoolKind) (sent : UInt64) : List ChainAcct :=
  [mkSysAcct (address kind true).1 sent, mkSysAcct insPayerKey 5_000_000, marketAccount (address kind true).1 0,
   mkInsDexAcct, mkMintAcct, mkCoreProgAcct, mkSysProgAcct]

def example_metas (kind : PoolKind) : List TxAccMeta :=
  [⟨(address kind true).1, true⟩, ⟨insPayerKey, true⟩, ⟨insMktKey, false⟩, ⟨insDexKey, false⟩, ⟨insMintKey, false⟩,
   ⟨insCoreProgKey, false⟩, ⟨systemProgId, false⟩]

def example_packet (kind : PoolKind) : ByteArray :=
  ⟨(kind.initOp :: (u64ToLeBytes cooldown ++ u64ToLeBytes (delay true))).toArray⟩

theorem example_small (kind : PoolKind) (sent : Bool) : ∀ m ∈ example_metas kind,
    ((mkInsChain 20 (example_accounts kind (if sent then 1_000 else 0))).acctOrEmpty m.key).data.size ≤ 10_000 := by
  cases kind
  all_goals
    cases sent
    all_goals decide +kernel

def attempt (kind : PoolKind) (sent : Bool) : Audit.InitPool kind where
  c := mkInsChain 20 (example_accounts kind (if sent then 1_000 else 0))
  pid := insPid
  sg := [insPayerKey]
  ix := example_packet kind
  metas := example_metas kind
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 7
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 7 ≤ _ by decide) (by cases kind <;> decide) fun m member =>
    Nat.le_trans (example_small kind sent m member) (by decide)
  opcode := by cases kind <;> decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested insPid
  unlinked := unlinked_nil

theorem works_example (kind : PoolKind) (sent : Bool) : (attempt kind sent).ok := by
  have seeds : (attempt kind sent).seeds = poolSeeds kind insMktKey cooldown (delay true) := by
    cases kind
    all_goals
      cases sent
      all_goals decide +kernel
  have at_ : AtCanonical (attempt kind sent).seeds insPid (address kind true).1 := ⟨_, seeds ▸ canonical kind true⟩
  refine works_if _ ?_ ?_ ?_ ?_ ?_
  · revert at_
    unfold Audit.InitPool.Allowed Attempt.Distinct IsRecordOf Unused
    cases kind
    all_goals
      cases sent
      all_goals
        intro at_
        exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, at_, by decide +kernel,
          rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          .head _, rfl, rfl⟩
  · unfold CanPay Unused
    cases kind
    all_goals
      cases sent
      all_goals exact ⟨.head _, rfl, fun _ => by decide +kernel⟩
  · unfold UsualRent
    cases kind
    all_goals
      cases sent
      all_goals decide +kernel
  · cases kind
    all_goals
      cases sent
      all_goals decide +kernel
  · cases kind
    all_goals
      cases sent
      all_goals decide +kernel

theorem init_works : InitPool.Works := fun kind =>
  ⟨⟨_, works_example kind false⟩, _, works_example kind true, by
    cases kind
    all_goals decide +kernel⟩

end Percolator.Insurance.Proofs.InitPromises
