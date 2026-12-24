import Percolator.Core.Proofs.PriceAnswers
import Percolator.Oracles.Proofs.EwmaRuns

/-!
# Percolator.Oracles.Proofs.EwmaCrankReal

An EWMA oracle's crank with the real Core: that Core accepts the price is Core's own promise
(`Core.Proofs.PriceAnswers`), used on chains that the oracle is cranked on.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaCrankReal
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Svm.WitnessKit
open Percolator Percolator.Oracle Percolator.EwmaOracle Percolator.OracleAdapter Percolator.Oracles.Abi
open Percolator.Core.Audit.Cranks (Price)
open Percolator.Core.Audit.PriceAnswers
open Percolator.Oracles.Audit Percolator.Oracles.Audit.EwmaCrank
open Percolator.Oracles.Audit.AdapterRead (Young)
open Percolator.Oracles.Proofs.EwmaRuns

/-! ### Chains on which all of this holds: one with a feed, one settling -/

/-- A market of Core at the address that the oracle names, with nobody in it. Its price key is the oracle's
address. -/
def coreMarket (mark : UInt64) : ChainAcct :=
  ⟨ewoMktKey, ewoPercKey, 1_000_000, ⟨⟨(List.range 424).map fun i =>
    ([(0, u32ToLeBytes MAGIC_MARKET), (48, pubkeyToBytes ewoPdaKey),
      (Percolator.Rec.Market.markPriceOff.toNat, u64ToLeBytes mark),
      (Percolator.Rec.Market.maxStalenessOff.toNat, u64ToLeBytes 1000),
      (Percolator.Rec.Market.maxMoveBpsOff.toNat, u64ToLeBytes 100),
      (304, u64ToLeBytes K_ZERO), (312, u64ToLeBytes K_ZERO)].findSome?
        fun f => if f.1 ≤ i then f.2[i - f.1]? else none).getD 0⟩⟩, false⟩

def chainOf (oracle market : ChainAcct) : Chain :=
  mkChain
    [ (ewoCfgKey,  oracle),
      (ewoMktKey,  market),
      (ewoLiveKey, mkEwoFeedAcct 110_000 10 210),
      (ewoPdaKey,  ⟨ewoPdaKey, Pubkey.zero, 1, ByteArray.empty, false⟩),
      (ewoPercKey, ⟨ewoPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩) ]
    220

/-- A live oracle with a Custom feed that was published ten slots ago. -/
def liveOracle : ChainAcct := mkInitEwmaAcct STATE_LIVE MODE_TERMINAL 1000 0

/-- An oracle that is settling its market at 105000. -/
def settlingOracle : ChainAcct := mkInitEwmaAcct STATE_SETTLING MODE_TERMINAL 200 105_000

def priceCall (c : Chain) (o : CrankOut)
    (fits : AgaveTxBounds c (metasOf (asked ewoMktKey ewoPdaKey)) [ewoPdaKey] ⟨(request o).toArray⟩)
    (op : 0 < (request o).toArray.size ∧ byteArrayRead ⟨(request o).toArray⟩ 0 = IxOp.updateOracle) : Price where
  c := c
  pid := ewoPercKey
  sg := [ewoPdaKey]
  ix := ⟨(request o).toArray⟩
  metas := metasOf (asked ewoMktKey ewoPdaKey)
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 2
  fits := fits
  opcode := op
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

/-- The two chains: a live oracle that takes its feed's price, and a settling one. -/
def decisionOf (settling : Bool) : CrankOut :=
  if settling then ⟨105_000, false, 100_000, true⟩ else ⟨110_000, true, 110_000, false⟩

def marketOf (settling : Bool) : ChainAcct := coreMarket (if settling then 100_000 else 0)

def oracleOf (settling : Bool) : ChainAcct := if settling then settlingOracle else liveOracle

def callOf (settling : Bool) : Price :=
  priceCall (chainOf (oracleOf settling) (marketOf settling)) (decisionOf settling)
    (by cases settling
        all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩)
    (by cases settling
        all_goals exact ⟨by decide +kernel, by decide +kernel⟩)

theorem call_allowed (settling : Bool) : (callOf settling).Allowed := by
  have old : (callOf settling).mkt.old = marketOf settling := by
    cases settling
    all_goals rfl
  have before : (callOf settling).mkt.before = Percolator.Rec.Market.readBytes (marketOf settling).data := by
    cases settling
    all_goals rfl
  have new : (callOf settling).new = (decisionOf settling).mark := by
    change byteArrayReadU64 ⟨(request (decisionOf settling)).toArray⟩ 1 = _
    cases settling
    all_goals decide +kernel
  have side : (callOf settling).side = 0 := rfl
  have funding : (callOf settling).funding = 0 := by
    change (byteArrayReadU64 ⟨(request (decisionOf settling)).toArray⟩ 10).toNat = _
    cases settling
    all_goals decide +kernel
  have slot : (callOf settling).c.slot = 220 := rfl
  have oracle : (callOf settling).oracle.key = ewoPdaKey := rfl
  have signed : (callOf settling).oracle.signed := List.mem_singleton_self ewoPdaKey
  have writable : (callOf settling).mkt.writable := by
    change metaIsWritable (metasOf (asked ewoMktKey ewoPdaKey)) ewoMktKey = true
    decide +kernel
  have distinct : (callOf settling).Distinct := by
    change ([ewoMktKey, ewoPdaKey] : List Pubkey).Nodup
    decide
  have size : (callOf settling).ix.size = 18 := by
    change (request (decisionOf settling)).toArray.size = 18
    cases settling
    all_goals decide +kernel
  have record : Percolator.Core.Audit.MarketAt (callOf settling).mkt.old (callOf settling).pid := by
    rw [old]
    cases settling
    all_goals exact ⟨show (1_000_000 : UInt64) ≠ 0 by decide, rfl, by decide +kernel, by decide +kernel⟩
  unfold Price.Allowed
  simp only [Price.diff, Price.budget, Price.fundingCap, Price.gain, Price.step, Price.up, Price.down, Price.kLong,
    Price.kShort, Price.empty, Price.dt, before, new, side, funding, slot, oracle]
  unfold Percolator.Core.Audit.Fits
  refine ⟨rfl, distinct, size, writable, signed, record, ?_⟩
  cases settling
  all_goals decide +kernel

/-! ### The crank of either chain -/

def startOf (settling : Bool) : Chain := chainOf (oracleOf settling) (marketOf settling)

def kindOf (settling : Bool) : UInt8 := if settling then KIND_SETTLING else FEED_CUSTOM

def quoteOf (settling : Bool) : Quote := if settling then ⟨false, 0, 0⟩ else ⟨true, 110_000, 10⟩

theorem fits (settling : Bool) : AgaveTxBounds (startOf settling) ewoCrankMetas [] ⟨#[1, kindOf settling]⟩ := by
  cases settling
  all_goals exact ⟨by decide, by decide +kernel, by decide +kernel⟩

theorem unlinked : PinnedUnlinked [pubkeyToBytes ewoPercKey] := by
  unfold PinnedUnlinked
  decide +kernel

/-- The crank of this chain, with Core behaving as `cpi`. -/
abbrev crank (settling : Bool) (cpi : VerifyCpiHandler) (policy : CpiPolicyNested ewoPid cpi) : Crank :=
  crankOn (startOf settling) (kindOf settling) cpi [pubkeyToBytes ewoPercKey] policy unlinked (fits settling)

theorem decides_here (settling : Bool) : (crank settling core core_policy).Decides (decisionOf settling) := by
  refine ⟨quoteOf settling, ?_, ?_⟩
  · cases settling
    · feeds! ⟨true, true, 210, 210, 110_000, 10⟩
    · unfold Crank.Reads
      rw [ite_eq_left (by decide +kernel)]
      rfl
  · cases settling
    all_goals decide +kernel

theorem ready (settling : Bool) :
    Ready (startOf settling) (if kindOf settling = KIND_SETTLING then STATE_SETTLING else STATE_LIVE) := by
  cases settling
  all_goals ready!

section
variable {cpi : VerifyCpiHandler} (policy : CpiPolicyNested ewoPid cpi)

theorem decides (settling : Bool) : (crank settling cpi policy).Decides (decisionOf settling) := decides_here settling

theorem allowed (settling : Bool) : (crank settling cpi policy).Allowed :=
  crank_allowed (by cases settling
                    all_goals decide) (ready settling) (decides policy settling)
end

/-- The program decides one thing. -/
theorem decides_one {d : Crank} {o o' : CrankOut} (one : d.Decides o) (two : d.Decides o') : o = o' := by
  obtain ⟨q, reads, is⟩ := one
  obtain ⟨q', reads', is'⟩ := two
  suffices q = q' by
    subst this
    exact Except.ok.inj (is.symm.trans is')
  unfold Crank.Reads at reads reads'
  dsimp only at reads reads'
  split at reads
  · rename_i settling
    rw [ite_eq_left settling] at reads'
    exact reads.trans reads'.symm
  · rename_i live
    rw [ite_eq_right live] at reads'
    obtain ⟨-, s, says, -, price, conf, fresh, -⟩ := reads
    obtain ⟨-, s', says', -, price', conf', fresh', -⟩ := reads'
    obtain rfl : s = s' := Except.ok.inj (says.symm.trans says')
    obtain ⟨f, p, c⟩ := q
    obtain ⟨f', p', c'⟩ := q'
    exact Quote.mk.injEq .. ▸ ⟨Bool.eq_iff_iff.mpr (fresh.trans fresh'.symm), price.trans price'.symm,
      conf.trans conf'.symm⟩

theorem realExample (settling : Bool) : ∃ d : Crank, d.kind = kindOf settling ∧ d.Allowed ∧
    CanonicalBump (EwmaInit.seeds d.oracle.key) d.pid d.authority.key d.oracle.before.pdaBump ∧
    d.TheRealCoreTakesIt ∧ Deployed d.core.key Percolator.Core.program d.cpi d.linked := by
  obtain ⟨real, isCore, isData, isAccounts, isStart, isEntry⟩ :=
    Percolator.Core.Proofs.PriceAnswers.payment (callOf settling) (market := ewoMktKey) (oracle := ewoPdaKey)
      (data := request (decisionOf settling)) rfl rfl rfl (call_allowed settling)
      (by cases settling
          all_goals decide +kernel)
  have isCore : real.program = ewoPercKey := isCore
  have isStart : real.start = startOf settling := isStart
  have policy : CpiPolicyNested ewoPid real.cpi := by
    refine real.policy (isCore ▸ show ewoPercKey ≠ splTokenProgId by decide)
      (isCore ▸ show ewoPercKey ≠ systemProgId by decide) ?_
    rw [isAccounts, isStart]
    cases settling
    all_goals decide +kernel
  refine ⟨crank settling real.cpi policy, rfl, allowed policy settling, ownAddress ?_, ⟨?_, ?_, fun o is => ?_⟩, ?_⟩
  · cases settling
    all_goals decide +kernel
  · change metaIsWritable ewoCrankMetas ewoMktKey = true
    decide +kernel
  · change ((startOf settling).acctOrEmpty ewoMktKey).executable = false
    cases settling
    all_goals decide +kernel
  · obtain rfl := decides_one (decides policy settling) is
    refine ⟨⟨show ewoPercKey ≠ ewoPid by decide, callOf settling, rfl, rfl, rfl, rfl, rfl, call_allowed settling⟩,
      fun c₁ wrote _ _ => ?_⟩
    change Accepts real.cpi ewoPercKey (request (decisionOf settling)) (asked ewoMktKey ewoPdaKey) c₁
    rw [← isCore, ← isData, ← isAccounts]
    exact real.accepts fun a _ => by
      rw [isStart]
      exact wrote.others a.1 List.not_mem_nil
  · change Deployed ewoPercKey Percolator.Core.program real.cpi [pubkeyToBytes ewoPercKey]
    exact isEntry ▸ isCore ▸ real.deployed

theorem someCallSucceeds : SomeCallSucceeds := by
  refine ⟨fun k listed => ?_, fun kind listed => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl
    · exact custom
    · exact pyth
    · exact afterHours
    · exact settling
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact realExample false
    · exact realExample true

theorem promises : Audit.EwmaCrank.Promises :=
  ⟨EwmaCrankPlan.thePrice, EwmaCrankPlan.alwaysWhenItCan, EwmaCrankPlan.neverStuck, EwmaCrankPlan.cranksAddUp, EwmaCrankPromises.whoCan,
    EwmaCrankPromises.succeedsWithTheRealCore, EwmaCrankPromises.asksCoreForThePrice, EwmaCrankPromises.nothingElse,
    someCallSucceeds⟩

#print axioms promises

end Percolator.Oracles.Proofs.EwmaCrankReal

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.EwmaCrankReal."
