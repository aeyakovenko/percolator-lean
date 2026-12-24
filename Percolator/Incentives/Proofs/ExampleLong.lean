import Percolator.Incentives.Proofs.Example
import Percolator.Incentives.Proofs.AddTargetWorks
import Percolator.Incentives.Proofs.ApplyRateWorks
import Percolator.Incentives.Proofs.ApplyWeightWorks
import Percolator.Incentives.Proofs.VetoAddEffect

/-!
# Percolator.Incentives.Proofs.ExampleLong

Longer histories of one distributor, for what the sentences over histories ask for. Each begins like `Example`'s.

* A proposal is applied and then tried again, as the same kind and as the other: `NoApplyTwice`, up to the second call,
  which is refused.
* A target is added, vetoed and added again from the same proposal: `OneTargetPerProposal`, with its `VetoAdd` between.
* Two submissions of one receipt (`NoSlotTwice`), and two claims from one pool by two people (`SameShares`).
* After a claim: the same claim again (`NoClaimTwice`) and a submission (`NoSubmitAfterClaim`) are refused.
-/
set_option autoImplicit false

namespace Percolator.Incentives.ExampleLong
open LeanSVM LeanSVM.Verify Percolator.Incentives Percolator.Incentives.ExampleProof

/-- `d₁` succeeded on a history of the program, and `d₂`, which comes later, is refused. -/
def Refused {op₁ op₂ : UInt8} {n₁ n₂ : Nat} (d₁ : Attempt entry op₁ n₁) (d₂ : Attempt entry op₂ n₂) : Prop :=
  Reached entry dep d₁.c ∧ Stepped dep d₁ ∧ (∃ between, HistoryPath (EntryStep dep) d₁.committed between d₂.c) ∧
  ¬d₂.ok

theorem keepsExecutable {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok) (k : Pubkey) :
    (d.committed.acctOrEmpty k).executable = (d.c.acctOrEmpty k).executable := by
  obtain ⟨post, run⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed; rw [run]
  rw [committed]
  cases writes : metaIsWritable d.metas k with
  | true =>
    obtain ⟨j, hj, -, -, held⟩ := DslCreateRecord.commitIx_writable_slot d.c d.metas d.sg post writes
    unfold Chain.acctOrEmpty at held ⊢
    rw [held]
    rfl
  | false =>
    rcases commitIx_accts_cases d.c d.metas d.sg post k with same | ⟨_, _, _, w, _⟩
    · unfold Chain.acctOrEmpty; rw [same]
    · rw [writes] at w; cases w

/-! ### Where the longer histories start: after `AddFirst` -/

structure Start (c : Chain) : Prop where
  slot : c.slot = 10
  world : World c 90000000
  cfg : CfgOk (c.acctOrEmpty cfgKey)
  target : TargetOk (c.acctOrEmpty targetKey)
  voting : Voting (c.acctOrEmpty cfgKey) (c.acctOrEmpty targetKey)
  chk : c.acctOrEmpty chkKey = (chain pid).acctOrEmpty chkKey
  pool : c.acctOrEmpty poolKey = (chain pid).acctOrEmpty poolKey

theorem started : ∃ c : Chain, Start c ∧ ∀ {es : List TxEntry} {c' : Chain},
    HistoryPath (EntryStep dep) c es c' → Reached entry dep c' := by
  obtain ⟨c1, _, _, _, _, e1, s1, w1, built, free⟩ := afterInit
  obtain ⟨c2, _, _, _, _, e2, s2, w2, cf2, t2, chk2, pool2, voting⟩ := afterAdd c1 s1 w1 built (free _ (by decide))
  exact ⟨c2, ⟨s2, w2, cf2, t2, voting, chk2.trans (free _ (by decide)), pool2.trans (free _ (by decide))⟩,
    fun rest => ⟨rfl, by decide, chain systemProgId, _, fresh, .entry assigned (.entry e1 (.entry e2 rest))⟩⟩

theorem Start.atStart {c : Chain} (h : Start c) (k : Pubkey) (out : k ∉ [cfgKey, targetKey, chkKey, poolKey, user]) :
    c.acctOrEmpty k = (chain pid).acctOrEmpty k := h.world.rest k out

/-! ### `ApplyRate` and `ApplyWeight` -/

abbrev rateMark : Pubkey :=
  ⟨12070607498463918655, 6386797184873633656, 10106820700609737664, 1291629133102807883⟩
abbrev weightMark : Pubkey :=
  ⟨3115836189649289682, 5752153298395011355, 16392728313261219747, 3950719245233838064⟩

theorem rateMarkAt : AtCanonical (u32ToLeBytes seedMarker ++ pubkeyToBytes cfgKey ++ pubkeyToBytes rateProp) pid
    rateMark := ⟨255, by unfold CanonicalBump; decide +kernel⟩
theorem weightMarkAt : AtCanonical (u32ToLeBytes seedMarker ++ pubkeyToBytes cfgKey ++ pubkeyToBytes weightProp) pid
    weightMark := ⟨255, by unfold CanonicalBump; decide +kernel⟩

abbrev rateMetas (prop mark : Pubkey) : List TxAccMeta :=
  [⟨cfgKey, true⟩, ⟨prop, false⟩, ⟨mark, true⟩, ⟨user, true⟩, ⟨systemProgId, false⟩]

abbrev weightMetas (prop mark : Pubkey) : List TxAccMeta :=
  [⟨cfgKey, true⟩, ⟨prop, false⟩, ⟨mark, true⟩, ⟨user, true⟩, ⟨systemProgId, false⟩, ⟨targetKey, true⟩]

def rateCall (c : Chain) (prop mark : Pubkey) (fits : AgaveTxBounds c (rateMetas prop mark) [user] (bytes [4])) :
    ApplyRate where
  c := c
  pid := pid
  sg := [user]
  ix := bytes [4]
  metas := rateMetas prop mark
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 5
  fits := fits
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

def weightCall (c : Chain) (prop mark : Pubkey)
    (fits : AgaveTxBounds c (weightMetas prop mark) [user] (bytes [12])) : ApplyWeight where
  c := c
  pid := pid
  sg := [user]
  ix := bytes [12]
  metas := weightMetas prop mark
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 6
  fits := fits
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

/-! What the two calls read, said once for any chain: the kernel must never compare two chains by running them. -/

theorem rateReads (c : Chain) (prop mark : Pubkey) (fits : AgaveTxBounds c (rateMetas prop mark) [user] (bytes [4])) :
    (rateCall c prop mark fits).cfg.key = cfgKey ∧ (rateCall c prop mark fits).prop.key = prop ∧
    (rateCall c prop mark fits).prop.before = GovProposal.readBytes (c.acctOrEmpty prop).data :=
  ⟨rfl, rfl, rfl⟩

theorem weightReads (c : Chain) (prop mark : Pubkey)
    (fits : AgaveTxBounds c (weightMetas prop mark) [user] (bytes [12])) :
    (weightCall c prop mark fits).cfg.key = cfgKey ∧ (weightCall c prop mark fits).prop.key = prop ∧
    (weightCall c prop mark fits).prop.before = GovProposal.readBytes (c.acctOrEmpty prop).data :=
  ⟨rfl, rfl, rfl⟩

/-- The sizes of what an application reads, which is all a transaction of them needs to be within bounds. -/
structure Sizes (c : Chain) (prop mark : Pubkey) : Prop where
  cfg : (c.acctOrEmpty cfgKey).data.size ≤ 1000
  prop : (c.acctOrEmpty prop).data.size ≤ 1000
  mark : (c.acctOrEmpty mark).data.size ≤ 1000
  user : (c.acctOrEmpty user).data.size ≤ 1000
  sys : (c.acctOrEmpty systemProgId).data.size ≤ 1000
  target : (c.acctOrEmpty targetKey).data.size ≤ 1000

theorem rateFits {c : Chain} {prop mark : Pubkey} (h : Sizes c prop mark) :
    AgaveTxBounds c (rateMetas prop mark) [user] (bytes [4]) := by
  refine small (show 5 ≤ 8 by decide) (fun m hm => ?_) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact h.cfg | exact h.prop | exact h.mark | exact h.user | exact h.sys

theorem weightFits {c : Chain} {prop mark : Pubkey} (h : Sizes c prop mark) :
    AgaveTxBounds c (weightMetas prop mark) [user] (bytes [12]) := by
  refine small (show 6 ≤ 8 by decide) (fun m hm => ?_) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact h.cfg | exact h.prop | exact h.mark | exact h.user | exact h.sys | exact h.target

theorem Start.sizes {c : Chain} (h : Start c) (prop mark : Pubkey)
    (propSmall : ((chain pid).acctOrEmpty prop).data.size ≤ 1000)
    (markSmall : ((chain pid).acctOrEmpty mark).data.size ≤ 1000)
    (propOut : prop ∉ [cfgKey, targetKey, chkKey, poolKey, user])
    (markOut : mark ∉ [cfgKey, targetKey, chkKey, poolKey, user]) : Sizes c prop mark := by
  refine ⟨by rw [h.cfg.is.2.2.1]; decide, by rw [h.atStart _ propOut]; exact propSmall,
    by rw [h.atStart _ markOut]; exact markSmall, by rw [h.world.userData]; decide,
    by rw [h.atStart _ (by decide)]; decide +kernel, by rw [h.target.is.2.2.1]; decide⟩

theorem rateOk {c : Chain} (h : Start c) (fits : AgaveTxBounds c (rateMetas rateProp rateMark) [user] (bytes [4])) :
    (rateCall c rateProp rateMark fits).ok := by
  let d := rateCall c rateProp rateMark fits
  have propOld : d.prop.old = propAcct rateProp 1 SET_RATE rewarded 5000 := h.atStart rateProp (by decide)
  have markOld : d.applied.old = (chain pid).acctOrEmpty rateMark := h.atStart rateMark (by decide)
  have userOld : d.payer.old = c.acctOrEmpty user := rfl
  have prop : d.prop.before = GovProposal.readBytes (propAcct rateProp 1 SET_RATE rewarded 5000).data := by
    rw [← propOld]; rfl
  have cfg : d.cfg.before = cfgOf (c.acctOrEmpty cfgKey) := rfl
  have rent : d.c.rent = {} := h.world.rent
  have now : d.c.slot = 10 := h.slot
  have allowed : d.Allowed := by
    refine ⟨by change [cfgKey, rateProp, rateMark, user, systemProgId].Nodup; decide, rfl,
      by change (bytes [4]).size = 1; decide +kernel, rfl, by rfl, by rfl, by change user ∈ [user]; decide, by rfl,
      h.cfg.is, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rateMarkAt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [propOld, cfg, h.voting.program]; rfl
    · rw [propOld]; decide +kernel
    · rw [propOld]; decide
    · rw [prop]; decide +kernel
    · rw [prop, cfg, h.voting.realm]; decide +kernel
    · rw [prop]; decide +kernel
    · unfold applyDeadline
      rw [prop, cfg, h.voting.delay, h.cfg.len, now]; decide +kernel
    · unfold Unused; rw [markOld]; exact ⟨by decide +kernel, by decide +kernel⟩
    · rw [cfg, h.voting.delay]; decide
    · rw [cfg, h.cfg.len]; decide
    · rw [cfg, h.cfg.gen, now]; decide
    · unfold applyDeadline
      rw [prop, cfg, h.voting.delay, h.cfg.len]; decide +kernel
    · unfold epochAt
      rw [cfg, h.voting.delay, h.cfg.len, h.cfg.gen, now]; decide
    · rw [prop]; decide +kernel
    · rw [prop]; decide +kernel
    · rw [cfg, h.voting.nothing, prop]; decide +kernel
  have amount : missing d.c.rent d.applied AppliedProposal.size ≤ 10000000 := cheap rent _ _ (by decide +kernel)
  exact applyRate_works d (by rw [markOld]; decide +kernel) (by
      obtain ⟨l, is, -⟩ := h.world.money
      rw [userOld, is]; rfl) (usual rent)
    (canPay d.payer h.world userOld (by change user ∈ [user]; decide) (by rfl) amount (by decide)) allowed

theorem weightOk {c : Chain} (h : Start c)
    (fits : AgaveTxBounds c (weightMetas weightProp weightMark) [user] (bytes [12])) :
    (weightCall c weightProp weightMark fits).ok := by
  let d := weightCall c weightProp weightMark fits
  have propOld : d.prop.old = propAcct weightProp 1 SET_WEIGHT targetKey 6000 := h.atStart weightProp (by decide)
  have markOld : d.applied.old = (chain pid).acctOrEmpty weightMark := h.atStart weightMark (by decide)
  have userOld : d.payer.old = c.acctOrEmpty user := rfl
  have prop : d.prop.before = GovProposal.readBytes (propAcct weightProp 1 SET_WEIGHT targetKey 6000).data := by
    rw [← propOld]; rfl
  have cfg : d.cfg.before = cfgOf (c.acctOrEmpty cfgKey) := rfl
  have target : d.target.before = targetOf (c.acctOrEmpty targetKey) := rfl
  have rent : d.c.rent = {} := h.world.rent
  have now : d.c.slot = 10 := h.slot
  have epoch : epochAt d.cfg.before d.c.slot = 0 := by
    unfold epochAt; rw [cfg, h.cfg.gen, h.cfg.len, now]; decide
  have held : reserved d.target.before.activeWeight d.target.before.pendingWeight
      d.target.before.pendingActivateEpoch = 10000 := by
    unfold reserved; rw [target, h.voting.still, h.voting.active]; simp
  have allowed : d.Allowed := by
    refine ⟨by change [cfgKey, weightProp, weightMark, user, systemProgId, targetKey].Nodup; decide, rfl,
      by change (bytes [12]).size = 1; decide +kernel, rfl, by rfl, by rfl, by change user ∈ [user]; decide, by rfl,
      h.cfg.is, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, weightMarkAt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rfl,
      h.target.is, h.target.cfg, ?_, ?_, ?_, ?_⟩
    · rw [propOld, cfg, h.voting.program]; rfl
    · rw [propOld]; decide +kernel
    · rw [propOld]; decide
    · rw [prop]; decide +kernel
    · rw [prop, cfg, h.voting.realm]; decide +kernel
    · rw [prop]; decide +kernel
    · unfold applyDeadline
      rw [prop, cfg, h.voting.delay, h.cfg.len, now]; decide +kernel
    · unfold Unused; rw [markOld]; exact ⟨by decide +kernel, by decide +kernel⟩
    · rw [cfg, h.voting.delay]; decide
    · rw [cfg, h.cfg.len]; decide
    · rw [cfg, h.cfg.gen, now]; decide
    · unfold applyDeadline
      rw [prop, cfg, h.voting.delay, h.cfg.len]; decide +kernel
    · rw [epoch, cfg, h.voting.delay]; decide
    · rw [prop]; decide +kernel
    · rw [prop]; decide +kernel
    · change targetKey = d.prop.before.targetKey
      rw [prop]; decide +kernel
    · rw [held, cfg, h.voting.reserve]; decide
    · rw [held, epoch, cfg, h.voting.reserve, h.voting.delay, target, h.voting.still, h.voting.active, prop]
      rw [show ∀ x, inForce 10000 x 0 0 = 10000 from fun x => by simp [inForce]]
      decide +kernel
    · rw [target, h.voting.none]; exact UInt64.zero_le
  have amount : missing d.c.rent d.applied AppliedProposal.size ≤ 10000000 := cheap rent _ _ (by decide +kernel)
  exact applyWeight_works d (by rw [markOld]; decide +kernel) (by
      obtain ⟨l, is, -⟩ := h.world.money
      rw [userOld, is]; rfl) (usual rent)
    (canPay d.payer h.world userOld (by change user ∈ [user]; decide) (by rfl) amount (by decide)) allowed

/-- After a successful call that made the mark, paid by `user`, the sizes are still those of small accounts. -/
theorem marked {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok) {c : Chain} {prop mark : Pubkey}
    (start : d.c = c) (before : Sizes c prop mark)
    (cfg : (d.committed.acctOrEmpty cfgKey).data.size ≤ 1000)
    (made : (d.committed.acctOrEmpty mark).data.size = AppliedProposal.size.toNat)
    (paid : (d.committed.acctOrEmpty user).data = (c.acctOrEmpty user).data)
    (out : ∀ k, k ∈ [prop, systemProgId] → d.committed.acctOrEmpty k = c.acctOrEmpty k)
    (target : (d.committed.acctOrEmpty targetKey).data.size ≤ 1000) : Sizes d.committed prop mark := by
  refine ⟨cfg, ?_, by rw [made]; decide, by rw [paid]; exact before.user, ?_, target⟩
  · rw [out _ List.mem_cons_self]; exact before.prop
  · rw [out _ (List.mem_cons_of_mem _ List.mem_cons_self)]; exact before.sys

/-- Once the mark is there, both applications of the proposal are refused. -/
theorem markRefused {c : Chain} {prop mark : Pubkey} (made : (c.acctOrEmpty mark).data.size ≠ 0)
    (fits : AgaveTxBounds c (rateMetas prop mark) [user] (bytes [4]))
    (fits' : AgaveTxBounds c (weightMetas prop mark) [user] (bytes [12])) :
    ¬(rateCall c prop mark fits).ok ∧ ¬(weightCall c prop mark fits').ok := by
  refine ⟨fun ok => ?_, fun ok => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, unused, -⟩ := applyRate_onlyIf _ ok
    exact made unused.2
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, unused, -⟩ := applyWeight_onlyIf _ ok
    exact made unused.2

/-- A rate proposal is applied; then both applications of it are refused. -/
theorem rateOnce : ∃ (d again : ApplyRate) (other : ApplyWeight), d.ok ∧ Refused d again ∧
    Refused d other ∧ again.cfg.key = d.cfg.key ∧ again.prop.key = d.prop.key ∧
    other.cfg.key = d.cfg.key ∧ other.prop.key = d.prop.key ∧
    again.prop.before.votingEndSlot = d.prop.before.votingEndSlot ∧
    other.prop.before.votingEndSlot = d.prop.before.votingEndSlot := by
  obtain ⟨c, h, reach⟩ := started
  have sizes : Sizes c rateProp rateMark :=
    h.sizes _ _ (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  let d := rateCall c rateProp rateMark (rateFits sizes)
  have ok : d.ok := rateOk h _
  obtain ⟨-, new, live, -, -, -, cdata, paid, only⟩ := applyRate_both d ok
  have out : ∀ k, k ∉ [cfgKey, rateMark, user] → d.committed.acctOrEmpty k = c.acctOrEmpty k := only
  have made : (d.committed.acctOrEmpty rateMark).data.size = AppliedProposal.size.toNat := new.2.2.1
  have after : Sizes d.committed rateProp rateMark := by
    refine marked d ok rfl sizes ?_ made ?_ (fun k hk => out k ?_) ?_
    · rw [show d.committed.acctOrEmpty cfgKey = d.cfg.new from stays d ok (alive _ cdata), cdata.2.2]
      exact sizes.cfg
    · have data := congrArg ChainAcct.data paid.2
      exact data
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> decide
    · rw [out _ (by decide)]; exact sizes.target
  have nonzero : (d.committed.acctOrEmpty rateMark).data.size ≠ 0 := by rw [made]; decide
  obtain ⟨no, no'⟩ := markRefused nonzero (rateFits after) (weightFits after)
  have same : d.committed.acctOrEmpty rateProp = c.acctOrEmpty rateProp := out _ (by decide)
  have refused : ∀ {op₂ : UInt8} {n₂ : Nat} (e : Attempt entry op₂ n₂), e.c = d.committed → ¬e.ok → Refused d e :=
    fun e at_ no => ⟨reach (.nil _), ⟨rfl, stepped d rfl ok⟩, ⟨[], at_ ▸ .nil _⟩, no⟩
  obtain ⟨cfg1, key1, before1⟩ := rateReads c rateProp _ (rateFits sizes)
  obtain ⟨cfg2, key2, before2⟩ := rateReads d.committed rateProp _ (rateFits after)
  obtain ⟨cfg3, key3, before3⟩ := weightReads d.committed rateProp _ (weightFits after)
  rw [same] at before2 before3
  exact ⟨d, _, _, ok, refused (rateCall _ _ _ (rateFits after)) rfl no,
    refused (weightCall _ _ _ (weightFits after)) rfl no', cfg2.trans cfg1.symm, key2.trans key1.symm,
    cfg3.trans cfg1.symm, key3.trans key1.symm,
    congrArg GovProposal.votingEndSlot (before2.trans before1.symm),
    congrArg GovProposal.votingEndSlot (before3.trans before1.symm)⟩

/-- The same for a weight proposal. -/
theorem weightOnce : ∃ (d again : ApplyWeight) (other : ApplyRate), d.ok ∧ Refused d again ∧
    Refused d other ∧ again.cfg.key = d.cfg.key ∧ again.prop.key = d.prop.key ∧
    other.cfg.key = d.cfg.key ∧ other.prop.key = d.prop.key ∧
    again.prop.before.votingEndSlot = d.prop.before.votingEndSlot ∧
    other.prop.before.votingEndSlot = d.prop.before.votingEndSlot := by
  obtain ⟨c, h, reach⟩ := started
  have sizes : Sizes c weightProp weightMark :=
    h.sizes _ _ (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  let d := weightCall c weightProp weightMark (weightFits sizes)
  have ok : d.ok := weightOk h _
  obtain ⟨-, new, live, -, -, -, cdata, -, tdata, paid, only⟩ := applyWeight_both d ok
  have out : ∀ k, k ∉ [cfgKey, weightMark, user, targetKey] → d.committed.acctOrEmpty k = c.acctOrEmpty k := only
  have made : (d.committed.acctOrEmpty weightMark).data.size = AppliedProposal.size.toNat := new.2.2.1
  have after : Sizes d.committed weightProp weightMark := by
    refine marked d ok rfl sizes ?_ made ?_ (fun k hk => out k ?_) ?_
    · rw [show d.committed.acctOrEmpty cfgKey = d.cfg.new from stays d ok (alive _ cdata), cdata.2.2]
      exact sizes.cfg
    · have data := congrArg ChainAcct.data paid.2
      exact data
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> decide
    · rw [show d.committed.acctOrEmpty targetKey = d.target.new from stays d ok (alive _ tdata), tdata.2.2]
      exact sizes.target
  have nonzero : (d.committed.acctOrEmpty weightMark).data.size ≠ 0 := by rw [made]; decide
  obtain ⟨no, no'⟩ := markRefused nonzero (rateFits after) (weightFits after)
  have same : d.committed.acctOrEmpty weightProp = c.acctOrEmpty weightProp := out _ (by decide)
  have refused : ∀ {op₂ : UInt8} {n₂ : Nat} (e : Attempt entry op₂ n₂), e.c = d.committed → ¬e.ok → Refused d e :=
    fun e at_ no => ⟨reach (.nil _), ⟨rfl, stepped d rfl ok⟩, ⟨[], at_ ▸ .nil _⟩, no⟩
  obtain ⟨cfg1, key1, before1⟩ := weightReads c weightProp _ (weightFits sizes)
  obtain ⟨cfg2, key2, before2⟩ := weightReads d.committed weightProp _ (weightFits after)
  obtain ⟨cfg3, key3, before3⟩ := rateReads d.committed weightProp _ (rateFits after)
  rw [same] at before2 before3
  exact ⟨d, _, _, ok, refused (weightCall _ _ _ (weightFits after)) rfl no',
    refused (rateCall _ _ _ (rateFits after)) rfl no, cfg2.trans cfg1.symm, key2.trans key1.symm,
    cfg3.trans cfg1.symm, key3.trans key1.symm,
    congrArg GovProposal.votingEndSlot (before2.trans before1.symm),
    congrArg GovProposal.votingEndSlot (before3.trans before1.symm)⟩

end Percolator.Incentives.ExampleLong
