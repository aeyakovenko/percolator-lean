import Percolator.Incentives.Proofs.Example
import Percolator.Incentives.Proofs.AddTargetWorks
import Percolator.Incentives.Proofs.ApplyRateWorks
import Percolator.Incentives.Proofs.ApplyWeightWorks
import Percolator.Incentives.Proofs.VetoAddEffect
import Percolator.Incentives.Audit.History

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

/-! ### `AddTarget`, `VetoAdd`, `AddTarget` -/

abbrev target2 : Pubkey :=
  ⟨2756503608983434951, 11641678011116467556, 13707314733519373650, 5173669519147801234⟩

theorem target2At : AtCanonical (u32ToLeBytes seedTarget ++ pubkeyToBytes cfgKey ++ pubkeyToBytes rewarded2) pid
    target2 := ⟨255, by unfold CanonicalBump; decide +kernel⟩

abbrev targetMetas : List TxAccMeta :=
  [⟨cfgKey, true⟩, ⟨addProp, false⟩, ⟨user, true⟩, ⟨systemProgId, false⟩, ⟨target2, true⟩, ⟨rewarded2, false⟩]

abbrev vetoMetas : List TxAccMeta := [⟨cfgKey, true⟩, ⟨vetoProp, false⟩, ⟨target2, true⟩, ⟨user, true⟩]

def targetCall (c : Chain) (fits : AgaveTxBounds c targetMetas [user] (bytes [9])) : AddTarget where
  c := c
  pid := pid
  sg := [user]
  ix := bytes [9]
  metas := targetMetas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 6
  fits := fits
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

def vetoCall (c : Chain) (fits : AgaveTxBounds c vetoMetas [] (bytes [11])) : VetoAdd where
  c := c
  pid := pid
  sg := []
  ix := bytes [11]
  metas := vetoMetas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 4
  fits := fits
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem targetReads (c : Chain) (fits : AgaveTxBounds c targetMetas [user] (bytes [9])) :
    (targetCall c fits).cfg.key = cfgKey ∧ (targetCall c fits).prop.key = addProp ∧
    (targetCall c fits).target.key = target2 ∧
    (targetCall c fits).prop.before = GovProposal.readBytes (c.acctOrEmpty addProp).data := ⟨rfl, rfl, rfl, rfl⟩

/-- What `AddTarget` of the second target asks of a chain: the config as after `AddFirst`, the proposal untouched, no
account at the target, and a user who can pay. -/
structure Addable (c : Chain) (money : UInt64) : Prop where
  slot : c.slot = 10
  rent : c.rent = {}
  cfg : IsRecord (c.acctOrEmpty cfgKey) pid IncentiveConfig.size CONFIG
  program : (cfgOf (c.acctOrEmpty cfgKey)).govProgram = gov
  realm : (cfgOf (c.acctOrEmpty cfgKey)).govRealm = gov
  delay : (cfgOf (c.acctOrEmpty cfgKey)).activationDelayEpochs = 1
  len : (cfgOf (c.acctOrEmpty cfgKey)).epochLenSlots = 100
  gen : (cfgOf (c.acctOrEmpty cfgKey)).genesisSlot = 10
  count : (cfgOf (c.acctOrEmpty cfgKey)).targetCount = 1
  max : (cfgOf (c.acctOrEmpty cfgKey)).maxTargets = 4
  reserve : (cfgOf (c.acctOrEmpty cfgKey)).weightReserve = 10000
  user : c.acctOrEmpty user = { userAcct with lamports := money }
  enough : 90000000 ≤ money.toNat
  free : (c.acctOrEmpty target2).owner = systemProgId ∧ (c.acctOrEmpty target2).data.size = 0 ∧
    (c.acctOrEmpty target2).lamports = 0 ∧ (c.acctOrEmpty target2).executable = false
  prop : c.acctOrEmpty addProp = propAcct addProp 1 ADD_TARGET rewarded2 0
  veto : c.acctOrEmpty vetoProp = propAcct vetoProp 2 ADD_TARGET rewarded2 0
  sys : c.acctOrEmpty systemProgId = (chain pid).acctOrEmpty systemProgId
  rewarded : c.acctOrEmpty rewarded2 = (chain pid).acctOrEmpty rewarded2

theorem Addable.fits {c : Chain} {money : UInt64} (h : Addable c money) :
    AgaveTxBounds c targetMetas [ExampleProof.user] (bytes [9]) := by
  refine small (show 6 ≤ 8 by decide) (fun m hm => ?_) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · change (c.acctOrEmpty cfgKey).data.size ≤ 1000
    rw [h.cfg.2.2.1]; decide
  · change (c.acctOrEmpty addProp).data.size ≤ 1000
    rw [h.prop]; decide +kernel
  · change (c.acctOrEmpty ExampleProof.user).data.size ≤ 1000
    rw [h.user]; exact Nat.zero_le _
  · change (c.acctOrEmpty systemProgId).data.size ≤ 1000
    rw [h.sys]; decide +kernel
  · change (c.acctOrEmpty target2).data.size ≤ 1000
    rw [h.free.2.1]; decide
  · change (c.acctOrEmpty rewarded2).data.size ≤ 1000
    rw [h.rewarded]; decide +kernel

theorem addOk {c : Chain} {money : UInt64} (h : Addable c money)
    (fits : AgaveTxBounds c targetMetas [user] (bytes [9])) : (targetCall c fits).ok := by
  let d := targetCall c fits
  have propOld : d.prop.old = propAcct addProp 1 ADD_TARGET rewarded2 0 := h.prop
  have prop : d.prop.before = GovProposal.readBytes (propAcct addProp 1 ADD_TARGET rewarded2 0).data := by
    rw [← propOld]; rfl
  have cfg : d.cfg.before = cfgOf (c.acctOrEmpty cfgKey) := rfl
  have userOld : d.payer.old = { userAcct with lamports := money } := h.user
  have now : d.c.slot = 10 := h.slot
  have allowed : d.Allowed := by
    refine ⟨by change [cfgKey, addProp, user, systemProgId, target2, rewarded2].Nodup; decide, rfl,
      by change (bytes [9]).size = 1; decide +kernel, rfl, by rfl, by change user ∈ [user]; decide, by rfl, by rfl,
      h.cfg, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, target2At, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [propOld, cfg, h.program]; rfl
    · rw [propOld]; decide +kernel
    · rw [propOld]; decide
    · rw [prop]; decide +kernel
    · rw [prop, cfg, h.realm]; decide +kernel
    · rw [prop]; decide +kernel
    · unfold applyDeadline
      rw [prop, cfg, h.delay, h.len, now]; decide +kernel
    · rw [prop]; decide +kernel
    · change rewarded2 = d.prop.before.targetKey
      rw [prop]; decide +kernel
    · exact ⟨h.free.1, h.free.2.1⟩
    · rw [prop]; decide +kernel
    · rw [prop]; decide +kernel
    · rw [cfg, h.count, h.max]; decide
    · rw [cfg, h.max]; decide
    · rw [cfg, h.reserve, prop]; decide +kernel
    · rw [cfg, h.delay]; decide
    · rw [cfg, h.len]; decide
    · rw [cfg, h.gen, now]; decide
    · unfold applyDeadline
      rw [prop, cfg, h.delay, h.len]; decide +kernel
    · unfold epochAt
      rw [cfg, h.delay, h.len, h.gen, now]; decide
  have amount : missing d.c.rent d.target IncentiveTarget.size ≤ 10000000 := cheap h.rent _ _ (by decide +kernel)
  have can : CanPay d.payer (missing d.c.rent d.target IncentiveTarget.size) := by
    refine ⟨by change user ∈ [user]; decide, by rfl, fun _ => ⟨?_, ?_⟩⟩
    · unfold Unused; rw [userOld]; exact ⟨rfl, rfl⟩
    · rw [userOld]
      exact Nat.le_trans amount (Nat.le_trans (by decide) h.enough)
  exact addTarget_works d h.free.2.2.2 (by rw [userOld]; rfl) (usual h.rent) can allowed

/-- A target is added, vetoed and added again from the same proposal. The veto is a second proposal of the realm with
the same number and rewarded account, which is all `VetoAdd` asks of it. -/
theorem targetTwice : ∃ (d₁ d₂ : AddTarget) (between : List TxEntry), Reached entry dep d₁.c ∧ Stepped dep d₁ ∧
    Stepped dep d₂ ∧ HistoryPath (EntryStep dep) d₁.committed between d₂.c ∧ d₁.cfg.key = d₂.cfg.key ∧
    d₁.prop.key = d₂.prop.key ∧ d₂.prop.before.targetKey = d₁.prop.before.targetKey ∧
    ∃ e ∈ between, VetoesTarget d₁.target.key e := by
  obtain ⟨c, h, reach⟩ := started
  obtain ⟨money, isUser, rich⟩ := h.world.money
  have first : Addable c money := by
    have at_ := h.atStart
    refine ⟨h.slot, h.world.rent, h.cfg.is, h.voting.program, h.voting.realm, h.voting.delay, h.cfg.len, h.cfg.gen,
      h.voting.count, h.voting.max, h.voting.reserve, isUser, rich, ?_, at_ addProp (by decide),
      at_ vetoProp (by decide), at_ systemProgId (by decide), at_ rewarded2 (by decide)⟩
    rw [at_ target2 (by decide)]
    decide +kernel
  let d := targetCall c first.fits
  have ok : d.ok := addOk first _
  obtain ⟨new, live, tag, tcfg, tkey, -, -, active, pending, from_, propId, payer, countUp, reserveUp, whole, cdata,
    paid, only⟩ := addTarget_effect d ok
  have out : ∀ k, k ∉ [cfgKey, user, target2] → d.committed.acctOrEmpty k = c.acctOrEmpty k := only
  have cfg1 : d.committed.acctOrEmpty cfgKey = d.cfg.new := stays d ok (alive _ cdata)
  have target1 : d.committed.acctOrEmpty target2 = d.target.new := stays d ok live
  have user1 : d.committed.acctOrEmpty user =
      { userAcct with lamports := (d.committed.acctOrEmpty user).lamports } := by
    refine paid.2.trans ?_
    rw [show d.payer.old = _ from isUser]
    rfl
  have sum : (d.committed.acctOrEmpty user).lamports.toNat + missing d.c.rent d.target IncentiveTarget.size =
      money.toNat := by
    refine paid.1.trans ?_
    rw [show d.payer.old = _ from isUser]
  have held : (d.committed.acctOrEmpty target2).lamports.toNat = missing d.c.rent d.target IncentiveTarget.size := by
    refine new.2.2.2.trans ?_
    rw [show d.target.old.lamports = 0 from first.free.2.2.1]
    exact Nat.zero_add _
  have size1 : d.target.new.data.size = IncentiveTarget.size.toNat := by
    rw [← target1]; exact new.2.2.1
  have owner1 : d.target.new.owner = pid := by rw [← target1]; exact new.2.1
  have cfgSame : cfgOf d.cfg.new = d.cfg.after := rfl
  have before : d.cfg.before = cfgOf (c.acctOrEmpty cfgKey) := rfl
  have reserve1 : d.cfg.after.weightReserve = 10000 := by
    apply UInt64.toNat.inj
    rw [reserveUp, before, h.voting.reserve]
    change _ + (GovProposal.readBytes (c.acctOrEmpty addProp).data).newValue.toNat = _
    rw [first.prop]; decide +kernel
  have count1 : d.cfg.after.targetCount = 2 := by
    apply UInt64.toNat.inj
    rw [countUp, before, h.voting.count]; decide
  have vfits : AgaveTxBounds d.committed vetoMetas [] (bytes [11]) := by
    refine small (show 4 ≤ 8 by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · change (d.committed.acctOrEmpty cfgKey).data.size ≤ 1000
      rw [cfg1, cdata.2.2, show d.cfg.old = c.acctOrEmpty cfgKey from rfl, h.cfg.is.2.2.1]; decide
    · change (d.committed.acctOrEmpty vetoProp).data.size ≤ 1000
      rw [out _ (by decide), first.veto]; decide +kernel
    · change (d.committed.acctOrEmpty target2).data.size ≤ 1000
      rw [show (d.committed.acctOrEmpty target2).data.size = _ from new.2.2.1]; decide
    · change (d.committed.acctOrEmpty user).data.size ≤ 1000
      rw [user1]; exact Nat.zero_le _
  let v := vetoCall d.committed vfits
  have vslot : v.c.slot = 10 := (clock d ok).1.trans h.slot
  have vcfg : v.cfg.before = d.cfg.after := by
    change cfgOf (d.committed.acctOrEmpty cfgKey) = _
    rw [cfg1]
    rfl
  have vtarget : v.target.before = d.target.after := by
    change targetOf (d.committed.acctOrEmpty target2) = _
    rw [target1]
    rfl
  have vprop : v.prop.old = propAcct vetoProp 2 ADD_TARGET rewarded2 0 :=
    (out vetoProp (by decide)).trans first.veto
  have vpropRead : v.prop.before = GovProposal.readBytes (propAcct vetoProp 2 ADD_TARGET rewarded2 0).data := by
    rw [← vprop]; rfl
  have pendingAt : d.target.after.pendingActivateEpoch.toNat = 1 := by
    rw [from_]
    unfold epochAt
    rw [before, h.cfg.gen, h.cfg.len, h.voting.delay, show d.c.slot = 10 from h.slot]
    decide
  have pendingIs : d.target.after.pendingActivateEpoch = 1 := UInt64.toNat.inj pendingAt
  have heldNone : reserved d.target.after.activeWeight d.target.after.pendingWeight
      d.target.after.pendingActivateEpoch = 0 := by
    have value : d.target.after.pendingWeight = 0 := by
      refine pending.trans ?_
      change (GovProposal.readBytes (c.acctOrEmpty addProp).data).newValue = 0
      rw [first.prop]; decide +kernel
    rw [active, value, pendingIs]; decide
  have vallowed : v.Allowed := by
    have cfgFields : d.cfg.after = { cfgOf (c.acctOrEmpty cfgKey) with
        targetCount := d.cfg.after.targetCount, weightReserve := d.cfg.after.weightReserve } := whole
    refine ⟨by change [cfgKey, vetoProp, target2, user].Nodup; decide, rfl,
      by change (bytes [11]).size = 1; decide +kernel, ⟨by rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨by rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, by rfl, ?_⟩
    · change IsRecord (d.committed.acctOrEmpty cfgKey) pid IncentiveConfig.size CONFIG
      rw [cfg1]
      exact ⟨alive _ cdata, (congrArg ChainAcct.owner cdata.2.1).trans h.cfg.is.2.1,
        cdata.2.2.trans h.cfg.is.2.2.1, addTarget_keeps d ok⟩
    · rw [vprop, vcfg, cfgFields]
      change gov = (cfgOf (c.acctOrEmpty cfgKey)).govProgram
      rw [h.voting.program]
    · rw [vprop]; decide +kernel
    · rw [vprop]; decide
    · rw [vpropRead]; decide +kernel
    · rw [vpropRead, vcfg, cfgFields]
      change _ = (cfgOf (c.acctOrEmpty cfgKey)).govRealm
      rw [h.voting.realm]; decide +kernel
    · rw [vpropRead]; decide +kernel
    · rw [vpropRead]; decide +kernel
    · rw [vcfg, cfgFields]
      change 0 < (cfgOf (c.acctOrEmpty cfgKey)).epochLenSlots.toNat
      rw [h.cfg.len]; decide
    · rw [vcfg, vslot, cfgFields]
      change (cfgOf (c.acctOrEmpty cfgKey)).genesisSlot.toNat ≤ _
      rw [h.cfg.gen]; decide
    · change IsRecord (d.committed.acctOrEmpty target2) pid IncentiveTarget.size TARGET
      rw [target1]
      exact ⟨live, owner1, size1, tag⟩
    · rw [vtarget]; exact tcfg
    · unfold epochAt
      rw [vtarget, vcfg, vslot, pendingAt, cfgFields]
      change (_ - (cfgOf (c.acctOrEmpty cfgKey)).genesisSlot.toNat) /
        (cfgOf (c.acctOrEmpty cfgKey)).epochLenSlots.toNat < 1
      rw [h.cfg.gen, h.cfg.len]; decide
    · rw [vtarget, vpropRead]
      refine propId.trans ?_
      change (GovProposal.readBytes (c.acctOrEmpty addProp).data).proposalId = _
      rw [first.prop]; decide +kernel
    · rw [vtarget, heldNone]; exact Nat.zero_le _
    · rw [vtarget, vpropRead]
      refine tkey.trans ?_
      change rewarded2 = _
      decide +kernel
    · rw [vtarget]; exact active
    · rw [vcfg, count1]; decide
    · rw [vtarget]
      exact payer.symm
    · have u : v.payer.old = d.committed.acctOrEmpty user := rfl
      have t : v.target.old = d.committed.acctOrEmpty target2 := rfl
      rw [u, t, held, sum]
      exact money.toNat_lt
  have vok : v.ok := vetoAdd_works v vallowed
  obtain ⟨closed, gets, payerSame, countDown, reserveDown, vwhole, vdata, vonly⟩ := vetoAdd_effect v vok
  have vout : ∀ k, k ∉ [cfgKey, target2, user] → v.committed.acctOrEmpty k = d.committed.acctOrEmpty k := vonly
  have cfg2 : v.committed.acctOrEmpty cfgKey = v.cfg.new := stays v vok (alive _ vdata)
  have back : v.payer.new.lamports = money := by
    apply UInt64.toNat.inj
    rw [gets, show v.payer.old = d.committed.acctOrEmpty user from rfl,
      show v.target.old = d.committed.acctOrEmpty target2 from rfl, held, sum]
  have userBack : v.committed.acctOrEmpty user = { userAcct with lamports := money } := by
    have new_ : v.payer.new = { userAcct with lamports := money } := by
      rw [payerSame, back, show v.payer.old = d.committed.acctOrEmpty user from rfl, user1]
    have alive_ : v.payer.new.lamports ≠ 0 := by
      rw [back]
      intro zero
      rw [zero] at rich
      exact absurd rich (by decide)
    exact (stays v vok alive_).trans new_
  have second : Addable v.committed money := by
    have vafter : cfgOf v.cfg.new = v.cfg.after := rfl
    have fields : v.cfg.after = { cfgOf (c.acctOrEmpty cfgKey) with
        targetCount := v.cfg.after.targetCount, weightReserve := v.cfg.after.weightReserve } := by
      refine vwhole.trans ?_
      rw [vcfg, show d.cfg.after = _ from whole]
      rfl
    have count2 : v.cfg.after.targetCount = 1 := by
      apply UInt64.toNat.inj
      rw [vcfg, count1] at countDown
      exact Nat.add_right_cancel (countDown.trans (by decide))
    have reserve2 : v.cfg.after.weightReserve = 10000 := by
      apply UInt64.toNat.inj
      rw [vcfg, vtarget, heldNone, reserve1] at reserveDown
      exact reserveDown
    refine ⟨(clock v vok).1.trans vslot, ((clock v vok).2.trans (clock d ok).2).trans h.world.rent, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, userBack, rich, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cfg2]
      refine ⟨alive _ vdata, (congrArg ChainAcct.owner vdata.2.1).trans ?_, vdata.2.2.trans ?_, vetoAdd_keeps v vok⟩
      · change (d.committed.acctOrEmpty cfgKey).owner = pid
        rw [cfg1]
        exact (congrArg ChainAcct.owner cdata.2.1).trans h.cfg.is.2.1
      · change (d.committed.acctOrEmpty cfgKey).data.size = _
        rw [cfg1]
        exact cdata.2.2.trans h.cfg.is.2.2.1
    all_goals try rw [cfg2, vafter]
    · rw [fields]; exact h.voting.program
    · rw [fields]; exact h.voting.realm
    · rw [fields]; exact h.voting.delay
    · rw [fields]; exact h.cfg.len
    · rw [fields]; exact h.cfg.gen
    · exact count2
    · rw [fields]; exact h.voting.max
    · exact reserve2
    · have plain : (v.committed.acctOrEmpty target2).executable = false := by
        rw [keepsExecutable v vok]
        change (d.committed.acctOrEmpty target2).executable = false
        rw [keepsExecutable d ok]
        exact first.free.2.2.2
      exact ⟨closed.2.2, closed.2.1, closed.1, plain⟩
    · rw [vout _ (by decide), out _ (by decide)]; exact first.prop
    · rw [vout _ (by decide), out _ (by decide)]; exact first.veto
    · rw [vout _ (by decide), out _ (by decide)]; exact first.sys
    · rw [vout _ (by decide), out _ (by decide)]; exact first.rewarded
  let d₂ := targetCall v.committed second.fits
  have ok₂ : d₂.ok := addOk second _
  have between : HistoryPath (EntryStep dep) d.committed [.ours v.metas v.sg v.ix v.calls] d₂.c :=
    .entry (stepped v rfl vok) (.nil _)
  obtain ⟨cfgA, keyA, targetA, propA⟩ := targetReads c first.fits
  obtain ⟨cfgB, keyB, -, propB⟩ := targetReads v.committed second.fits
  have sameProp : v.committed.acctOrEmpty addProp = c.acctOrEmpty addProp := second.prop.trans first.prop.symm
  rw [sameProp] at propB
  refine ⟨d, d₂, _, reach (.nil _), ⟨rfl, stepped d rfl ok⟩, ⟨rfl, stepped d₂ rfl ok₂⟩, between,
    cfgA.trans cfgB.symm, keyA.trans keyB.symm, congrArg GovProposal.targetKey (propB.trans propA.symm),
    _, List.mem_cons_self, v.metas, v.sg, v.ix, v.calls, rfl, ?_, ?_⟩
  · change byteArrayRead (bytes [11]) 0 = 11
    decide +kernel
  · rw [targetA]; rfl

end Percolator.Incentives.ExampleLong
