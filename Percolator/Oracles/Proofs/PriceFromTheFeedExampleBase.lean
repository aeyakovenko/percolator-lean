import Percolator.Oracles.Proofs.PriceFromTheFeed
import Percolator.Oracles.Proofs.AdapterCrankReal
import Percolator.Core.Proofs.StoryBegin
import Percolator.Core.Proofs.StoryPath

/-!
# The example of issue #447: what both programs start from

Core makes a DEX (InitDex) and a market whose price key is the address that the adapter signs with (CreateMarket). Then
the adapter's account and a feed are added. Here are also the steps that other programs make, seen from either side.
Nothing of the adapter is run here.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.PriceFromTheFeed.Example

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslPdaExt
open Percolator Percolator.Oracle Percolator.OracleAdapter Percolator.Core
open Percolator.Core.Audit Percolator.Oracles.Audit Percolator.Oracles.Audit.AdapterHistory
open Percolator.Oracles.Audit.AdapterCrank (Crank)
open Percolator.Core.Audit.Cranks (Price)
open Percolator.Insurance.Audit.ShareValue (Step)
open Percolator.Core.Proofs.Story (World chain dex market mint payer vault nothingYet blank withDex keys)
open Percolator.Oracles.Proofs.AdapterRuns (pid adapter authority bump feed source)
open Percolator.Oracles.Proofs.AdapterCrankReal (update)

abbrev coreId : Pubkey := Percolator.Core.Proofs.Story.program

def ada : Deployment :=
  .anyone pid Percolator.Oracle.Adapter.dispatch ConcreteIsOffCurvePda fun k => k = authority

abbrev core : Deployment := Percolator.Core.Proofs.Story.dep

/-! ### Core: a DEX and a market -/

/-- A market with the terms of `Story.terms`, whose price key is `authority`. -/
def body : Percolator.Core.Proofs.Story.Body :=
  ⟨coreId, 10000000, Percolator.Core.Proofs.Story.words 440 ([
    (0, 1407374884900981581), (8, 1), (16, 10), (48, 13557861415675470086), (56, 3939858686899586268),
    (64, 4158163783651364889), (72, 14698329174620338418), (80, 27), (176, 28), (208, 6000), (216, 5000), (224, 50),
    (232, 10), (240, 800), (248, 1000000000000), (256, 1), (264, 100), (288, 1000), (296, 4611686018427387904),
    (304, 4611686018427387904), (312, 4611686018427387904)] ++ Percolator.Core.Proofs.Story.poolWords)⟩

def created : World :=
  { withDex with dex := Percolator.Core.Proofs.Story.dexOf Percolator.Core.Proofs.Story.vaultWords 2, market := body }

def createMetas : List TxAccMeta := [⟨dex, true⟩, ⟨market, true⟩, ⟨mint, false⟩, ⟨authority, false⟩]

def marketCall (t : Percolator.Core.Impl.CreateMarket.Terms) : Percolator.Core.Audit.CreateMarket.Call :=
  Percolator.Core.Proofs.Story.call withDex createMetas [market] (Percolator.Core.Proofs.CreateMarket.dataOf t)
    (Nat.le_refl 4) ⟨show 0 < 209 by decide, rfl⟩
    (Percolator.Core.Proofs.Story.setup Percolator.Core.Proofs.Story.small_withDex
      (show 4 ≤ MAX_TX_ACCOUNTS by decide) (show 209 ≤ _ by decide) (by decide +kernel))

open Percolator.Core.Proofs.Story in
theorem create_step_of (t : Percolator.Core.Impl.CreateMarket.Terms) (allowed : (marketCall t).Allowed)
    (dexRecord : (marketCall t).dex.after = { (marketCall t).dex.before with
      nextMarketId := (marketCall t).dex.before.nextMarketId + 1 } →
        (marketCall t).dex.after = Percolator.Rec.Dex.readBytes created.dex.data)
    (record : Percolator.Core.Impl.CreateMarket.marketOf (Percolator.Core.Proofs.CreateMarket.seen (marketCall t))
      withDex.slot = Percolator.Rec.Market.readBytes body.data) :
    Leads withDex createMetas [market] (Percolator.Core.Proofs.CreateMarket.dataOf t) created := by
  have ok : (marketCall t).ok := (Percolator.Core.Proofs.CreateMarket.works (marketCall t)).mpr allowed
  obtain ⟨only, -, dexData, dexAfter⟩ := Percolator.Core.Proofs.CreateMarket.nothingElseChanges (marketCall t) ok
  obtain ⟨marketData, isMarket, -⟩ := Percolator.Core.Proofs.CreateMarket.exactlyAsAsked (marketCall t) ok
  have wasDex : IsRecord (marketCall t).dex.old (marketCall t).pid Percolator.Rec.Dex.size Percolator.Rec.Dex.marker :=
    allowed.2.2.2.2.2.2.1
  have isDex :
      IsRecord (marketCall t).dex.new (marketCall t).pid Percolator.Rec.Dex.size Percolator.Rec.Dex.marker := by
    refine ⟨?_, ?_, dexData.2.2.trans wasDex.2.2.1, ?_⟩
    · rw [dexData.2.1]
      exact wasDex.1
    · rw [dexData.2.1]
      exact wasDex.2.1
    · rw [(Percolator.Core.Proofs.CreateMarket.effect (marketCall t) ok).2.2.2.2.1]
      exact Percolator.Rec.Dex.set_marker _ _ (Nat.le_of_eq wasDex.2.2.1.symm) wasDex.2.2.2
  refine leads [created.dex.at_ dex, body.at_ market] ok only rfl (by decide +kernel) (by decide +kernel)
    (by
      unfold created
      others) fun a member => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨by
      unfold created
      stands, data_now (o := withDex.dex) ok (holds dex_in) dexData.2.1 ⟨rfl, rfl, by decide⟩
      (dex_is isDex ⟨by decide +kernel, by decide +kernel⟩ (dexRecord dexAfter))⟩
  · exact ⟨by
      unfold created
      stands, data_now (o := withDex.market) ok (holds (mkt_in .one)) marketData.2.1 ⟨rfl, rfl, by decide⟩
      (market_is isMarket ⟨by decide +kernel, by decide +kernel⟩
        ((Percolator.Core.Proofs.CreateMarket.market_is (marketCall t) ok).trans record))⟩

open Percolator.Core.Proofs.Story in
theorem create_step : Leads withDex createMetas [market]
    (Percolator.Core.Proofs.CreateMarket.dataOf Percolator.Core.Proofs.Story.terms) created := by
  refine create_step_of _ ?_ (fun is => is.trans (by decide +kernel)) (by decide +kernel)
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decided

/-! ### Accounts of others come in -/

def put (c : Chain) (a : ChainAcct) : Chain :=
  { c with
    accts := fun k => if k = a.key then some a else c.accts k
    keysConsistent := fun k b is => by
      split at is
      · next same => exact (Option.some.inj is) ▸ same.symm
      · exact c.keysConsistent k b is }

theorem holds_put (c : Chain) (a : ChainAcct) (k : Pubkey) :
    (put c a).acctOrEmpty k = if k = a.key then a else c.acctOrEmpty k := by
  by_cases h : k = a.key
  all_goals simp [Chain.acctOrEmpty, put, h]

/-- A program `p` that is not ours brings a new account: its own, or one of zeros that it gives away. -/
theorem added {dep : Deployment} {c : Chain} {a : ChainAcct} {p : Pubkey} (new : c.accts a.key = none)
    (notOurs : p ≠ dep.progId) (notToken : p ≠ splTokenProgId)
    (fair : a.owner = p ∨ a.data.data.all (· = 0) = true) : EntryStep dep c (.other p) (put c a) := by
  refine .other notOurs ⟨Nat.le_refl _, fun k b was _ => ?_, fun target k b other before is owns i inside => ?_,
    fun no => absurd no notToken⟩ rfl
  · have : k ≠ a.key := fun same => by
      rw [same, new] at was
      cases was
    exact ⟨b.lamports, Nat.le_refl _, (show (if k = a.key then some a else c.accts k) = _ from
      (ite_eq_right this).trans was)⟩
  · change (if k = a.key then some a else c.accts k) = some b at is
    split at is
    · obtain rfl := Option.some.inj is
      rcases fair with own | zero
      · exact absurd (owns.symm.trans own) other
      · unfold byteArrayRead
        split
        all_goals first
          | rfl
          | exact of_decide_eq_true (Array.all_eq_true.mp zero i inside)
    · rcases before with none_ | ⟨x, some_, not_⟩
      · rw [none_] at is
        cases is
      · rw [some_] at is
        exact absurd owns (Option.some.inj is ▸ not_)

/-- An account that a successful call cannot write stays. Nothing has to be run to see this. -/
theorem untouched {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    (j : Pubkey) (no : ∀ m ∈ d.metas, m.isWritable = true → m.key ≠ j) : d.committed.accts j = d.c.accts j := by
  obtain ⟨post, run⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [run]
  rw [committed]
  rcases commitIx_accts_cases d.c d.metas d.sg post j with same | ⟨_, _, _, writable, _⟩
  · exact same
  · obtain ⟨m, member, both⟩ := List.any_eq_true.mp writable
    rw [Bool.and_eq_true] at both
    exact absurd (eq_of_beq both.1) (no m member both.2)

/-- An instruction of another program that writes one account of its own, as the other side sees it. -/
theorem others {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {dep : Deployment} (d : Attempt entry op n)
    (ok : d.ok) {k p : Pubkey} (only : ∀ m ∈ d.metas, m.isWritable = true → m.key = k)
    (before_ : (d.c.accts k).map (·.owner) = some p) (after_ : (d.committed.accts k).map (·.owner) = some p)
    (notOurs : p ≠ dep.progId) (notToken : p ≠ splTokenProgId) : EntryStep dep d.c (.other p) d.committed := by
  obtain ⟨a, was, owned⟩ := Option.map_eq_some_iff.mp before_
  obtain ⟨b, is, stays⟩ := Option.map_eq_some_iff.mp after_
  obtain ⟨post, run⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [run]
  have kept : ∀ j ≠ k, d.committed.accts j = d.c.accts j := fun j other =>
    untouched d ⟨post, run⟩ j fun m member writable same => other (same.symm.trans (only m member writable))
  have clock : d.committed = { d.c with accts := d.committed.accts, keysConsistent := d.committed.keysConsistent } := by
    rw [committed]
    rfl
  refine .other notOurs ⟨?_, fun j x there not_ => ?_, fun target j x other before now owns => ?_,
    fun no => absurd no notToken⟩ clock
  · rw [committed]
    exact Nat.le_refl _
  · have : j ≠ k := fun same => by
      rw [same, was] at there
      exact not_ (Option.some.inj there ▸ owned)
    exact ⟨x.lamports, Nat.le_refl _, (kept j this).trans there⟩
  · by_cases same : j = k
    · rw [same, is] at now
      exact absurd (owns.symm.trans (Option.some.inj now ▸ stays)) other
    · rw [kept j same] at now
      rcases before with none_ | ⟨y, some_, not_⟩
      · rw [none_] at now
        cases now
      · rw [some_] at now
        exact absurd owns (Option.some.inj now ▸ not_)

/-! ### The adapter: Init and Record -/

/-- The account that names Core, as Init takes it. -/
def coreProgram : ChainAcct := ⟨coreId, systemProgId, 1, ⟨⟨[]⟩⟩, true⟩

/-- A custom feed: 100, published in slot 1000. -/
def feedAccount : ChainAcct :=
  Percolator.Oracles.Proofs.AdapterRuns.feedAccount feed
    (Percolator.Oracles.Proofs.AdapterRuns.bytes 32 [(0, u32ToLeBytes MAGIC_FEED), (8, u64ToLeBytes 100_000_000),
      (24, u64ToLeBytes 1000)])

/-- An account of the adapter program that is all zeros. -/
def fresh : ChainAcct :=
  Percolator.Oracles.Proofs.AdapterRuns.adapterAccount Percolator.Oracles.Proofs.AdapterRuns.fresh

def beside : Chain := put (put (chain created) coreProgram) feedAccount
def given_ : Chain := put beside fresh

/-- A successful call that can write one account only leaves the chain with that account replaced. So a run has to be
computed for that account only, and what comes after it speaks of a chain that is written down. -/
theorem committed_put {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    (a : ChainAcct) (only : ∀ m ∈ d.metas, m.isWritable = true → m.key = a.key)
    (is : (d.committed.accts a.key).map (fun x => (x.key, x.owner, x.lamports, x.data.data, x.executable)) =
      some (a.key, a.owner, a.lamports, a.data.data, a.executable)) : d.committed = put d.c a := by
  have now : d.committed.accts a.key = some a := by
    obtain ⟨x, there, same⟩ := Option.map_eq_some_iff.mp is
    simp only [Prod.mk.injEq] at same
    obtain ⟨k, o, l, data, e⟩ := same
    rw [there]
    cases x
    cases a
    simp only at k o l data e
    have data := ByteArray.ext data
    subst k o l data e
    rfl
  have accts : d.committed.accts = (put d.c a).accts := by
    funext j
    by_cases same : j = a.key
    · rw [same, now]
      exact (ite_eq_left rfl).symm
    · rw [untouched d ok j fun m member writable is_ => same (is_.symm.trans (only m member writable))]
      exact (ite_eq_right same).symm
  obtain ⟨post, run⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [run]
  rw [committed] at accts ⊢
  unfold commitIx put at accts ⊢
  dsimp only at accts ⊢
  simp only [accts]

/-- One successful call of a program that makes no address sign as a step of its history. -/
theorem ours {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {offCurve : IsOffCurvePda}
    {isPda : Pubkey → Prop} (d : Attempt entry op n) (ok : d.ok) (signers : ∀ k ∈ d.sg, ¬ offCurve k) :
    EntryStep (.anyone d.pid entry offCurve isPda) d.c (.ours d.metas d.sg d.ix d.calls) d.committed := by
  obtain ⟨post, run⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [run]
  have calls : post.cpiCalls = d.calls := by
    unfold Attempt.calls
    rw [run]
  rw [committed]
  exact .ours (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy
    (fun k signs => .inl ⟨trivial, fun off => absurd off (signers k signs)⟩) d.fits d.unlinked run calls

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.PriceFromTheFeed.Example."

end Percolator.Oracles.Proofs.PriceFromTheFeed.Example
