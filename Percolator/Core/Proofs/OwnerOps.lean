import LeanSVM.Verify.HandlerMeets
import Percolator.Core.Audit.OwnerOps
import Percolator.Core.Proofs.Records

/-!
# Percolator.Core.Proofs.OwnerOps

Proofs of `Percolator.Core.Audit.OwnerOps`: Ops 22, 19 and 26.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.OwnerOps
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl.SetMatcher Percolator.Core.Impl.ClosePortfolio Percolator.Core.Impl.CloseMarket

/-! ### The dispatch reaches the handlers -/

theorem matcherEntry_eq : setMatcherEntry =
    exactly SetMatcher.count (Handler.entry setMatcher LeanSVM.getClockSlot 1) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 3 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem routes_matcher : Attempt.Routes dispatch IxOp.setPortfolioMatcher
    (exactly SetMatcher.count (Handler.entry setMatcher LeanSVM.getClockSlot 1) Err.invalidArgument) := by
  rw [← matcherEntry_eq]
  intro c ms sg ix pid st bounds same nonEmpty byte
  obtain ⟨_, _, _, _, hP, hR, hL⟩ := opcode_prefix_ok (byte ▸ Handler.opcodeInput_at bounds same nonEmpty)
  simp only [dispatch, bind_ok hP, bind_ok hR, bind_ok hL]
  rfl

theorem portfolioEntry_eq : closePortfolioEntry =
    exactly ClosePortfolio.count (Handler.entry closePortfolio LeanSVM.getClockSlot 1) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 2 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem routes_portfolio : Attempt.Routes dispatch IxOp.closeAccount
    (exactly ClosePortfolio.count (Handler.entry closePortfolio LeanSVM.getClockSlot 1) Err.invalidArgument) := by
  rw [← portfolioEntry_eq]
  intro c ms sg ix pid st bounds same nonEmpty byte
  obtain ⟨_, _, _, _, hP, hR, hL⟩ := opcode_prefix_ok (byte ▸ Handler.opcodeInput_at bounds same nonEmpty)
  simp only [dispatch, bind_ok hP, bind_ok hR, bind_ok hL]
  rfl

theorem marketEntry_eq : closeMarketEntry =
    exactly CloseMarket.count (Handler.entry closeMarket LeanSVM.getClockSlot 1) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 2 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem routes_market : Attempt.Routes dispatch IxOp.closeMarket
    (exactly CloseMarket.count (Handler.entry closeMarket LeanSVM.getClockSlot 1) Err.invalidArgument) := by
  rw [← marketEntry_eq]
  intro c ms sg ix pid st bounds same nonEmpty byte
  obtain ⟨_, _, _, _, hP, hR, hL⟩ := opcode_prefix_ok (byte ▸ Handler.opcodeInput_at bounds same nonEmpty)
  simp only [dispatch, bind_ok hP, bind_ok hR, bind_ok hL]
  rfl

/-! ### Op 22 -/

theorem matcher_safe (now : UInt64) : (setMatcher now).toUpdateN.Safe := by
  refine (setMatcher now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => Rec.Portfolio.accountOf PflOff.size { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  exact Rec.Portfolio.set_fits _ _ (by decide)

theorem matcher_bounded (now : UInt64) : (setMatcher now).toUpdateN.Bounded := by
  refine (setMatcher now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [setMatcher, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 976 by decide⟩
    · exact ⟨trivial, trivial⟩
  · have held : UInt64.ofNat (x.acct SetMatcher.pfl).data.size = 976 :=
      (sat _ (List.Mem.head _)).exactSize 976 rfl
    simp only [setMatcher]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals
      show (_ : Nat) ≤ (UInt64.ofNat (x.acct SetMatcher.pfl).data.size).toNat
      rw [held]
      decide

theorem matcher_meets_iff (d : Matcher) : d.Meets (setMatcher d.c.slot) ↔
    d.metas.length = 3 ∧ d.Distinct ∧
    (d.pfl.writable ∧ PortfolioAt d.pfl.old d.pid ∧ d.owner.signed) ∧
    UInt64.ofNat d.ix.size = 1 ∧ d.pfl.before.owner = d.owner.key := by
  have specs : (∀ p ∈ (setMatcher d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      d.pfl.writable ∧ PortfolioAt d.pfl.old d.pid ∧ d.owner.signed := by
    spec_facts [setMatcher, Rec.Portfolio.accountOf]
    exact and_assoc
  have reads : (∃ v, (setMatcher d.c.slot).read.eval d.inputs = .ok v) ↔
      UInt64.ofNat d.ix.size = 1 ∧ d.pfl.before.owner = d.owner.key := by
    simp only [setMatcher]
    query_ok [Rec.Portfolio.q.owner, LeanSVM.Verify.DslPubkeyQuery.readKey]
    exact ⟨fun ⟨len, owner, _⟩ => ⟨len, owner⟩, fun ⟨len, owner⟩ => ⟨len, owner, _, rfl⟩⟩
  constructor
  · rintro ⟨count, distinct, sat, v, _, read, done⟩
    exact ⟨count, distinct, specs.mp sat, reads.mp ⟨v, read⟩⟩
  · rintro ⟨count, distinct, sat, rest⟩
    obtain ⟨v, read⟩ := reads.mpr rest
    exact ⟨count, distinct, specs.mpr sat, v, (), read, rfl⟩

/-- A successful call met the handler. -/
theorem matcher_met (d : Matcher) (ok : d.ok) : d.Meets (setMatcher d.c.slot) :=
  d.met_routed setMatcher routes_matcher (matcher_safe _) (matcher_bounded _) ok

theorem matcher_onlyIf : Matcher.OnlyIf := by
  intro d ok
  obtain ⟨count, distinct, ⟨writable, record, signed⟩, len, owner⟩ := (matcher_meets_iff d).mp (matcher_met d ok)
  exact ⟨count, distinct, (d.ix_size_iff 1 (by decide)).mp len, writable, signed, record, owner⟩

theorem matcher_works : Matcher.Works := by
  intro d ⟨count, distinct, one, writable, signed, record, owner⟩
  refine d.meets_routed setMatcher routes_matcher (matcher_safe _) (matcher_bounded _) (fun _ _ _ => rfl)
    (fun p listed => (List.not_mem_nil listed).elim) (show UInt64.toNat 1 ≤ d.ix.size by rw [one]; decide) ?_
  exact (matcher_meets_iff d).mpr
    ⟨count, distinct, ⟨writable, record, signed⟩, (d.ix_size_iff 1 (by decide)).mpr one, owner⟩

theorem matcher_effect : Matcher.Effect := by
  intro d ok
  have met := matcher_met d ok
  obtain ⟨_, _, ⟨_, record, _⟩, _, _⟩ := (matcher_meets_iff d).mp met
  have ran := d.ran_routed routes_matcher ok
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 3 < 2 ^ 64 by decide)
  obtain ⟨count, v, new, saw, _, read, _, _, _, wrote⟩ := Handler.ran_quiet setMatcher (matcher_safe _)
    (matcher_bounded _) (fun _ _ _ _ => rfl) d.fits ran (show 3 < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have target : d.key SetMatcher.pfl =
      (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 3 count) 3).key SetMatcher.pfl := key _
  have value : v = d.ctx.key := by
    have third : d.ctx.key = (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 3 count) 3).key SetMatcher.ctx :=
      key _
    simp only [setMatcher] at read
    query_ok [Rec.Portfolio.q.owner, LeanSVM.Verify.DslPubkeyQuery.readKey] at read
    obtain ⟨_, _, _, same⟩ := read
    rw [third]
  obtain ⟨live, owned, size, marker⟩ := record
  have size' : d.pfl.old.data.size = 976 := size
  have big : 144 ≤ d.pfl.old.data.size := by omega
  have listed : (d.key SetMatcher.pfl, (Rec.Portfolio.set [.matcherCtx v]).words) ∈
      List.ofFn (fun i : Fin 1 =>
        ((trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 3 count) 3).key
          ((setMatcher d.c.slot).targets i), ((setMatcher d.c.slot).fields i v d.c.slot new).words)) := by
    rw [target]
    exact List.mem_cons_self
  have data := d.newData ok wrote listed (List.not_mem_nil) live Rec.Portfolio.readBytes
  have newData : d.pfl.new.data =
      DslLifecycle.applyWordsBytes d.pfl.old.data (Rec.Portfolio.set [.matcherCtx v]).words :=
    (congrArg ChainAcct.data data).trans (TypedRecord.afterWrites_eq _ _)
  refine ⟨?_, fun j small => ?_, ?_, ?_, ?_⟩
  · change Rec.Portfolio.readBytes d.pfl.new.data = _
    rw [newData, Rec.Portfolio.readBytes_set d.pfl.old.data _ big, value]
    rfl
  · unfold place
    rw [newData]
    refine Rec.Leg.readBytesAt_outside _ _ _ ?_ (Rec.Portfolio.set_miss _ _ _ ?_)
    all_goals
      revert j
      decide
  · exact d.onlyData ok wrote listed (List.not_mem_nil) live Rec.Portfolio.readBytes
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change d.pfl.new.lamports ≠ 0
      rw [data]
      exact live
    · rw [data]
      exact owned
    · rw [newData, DslLifecycle.applyWordsBytes_size]
      exact size
    · rw [newData]
      exact Rec.Portfolio.set_marker _ _ big marker
  · refine d.onlyChanges wrote (fun p member => ?_) (fun k member => (List.not_mem_nil member).elim)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    change _ ∈ [d.key SetMatcher.pfl]
    rw [target]
    exact List.mem_singleton.mpr rfl

end Percolator.Core.Audit.OwnerOps
