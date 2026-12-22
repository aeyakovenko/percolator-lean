import Percolator.Core.Audit.OpOutcome
import Percolator.Core.Proofs.Core

/-!
# Percolator.Core.Proofs.OpOutcomeInstances

`CoreOpOutcome` instances over REAL compiled `Percolator.Core.dispatch` (`percolator-lean#333`):

| Op | Arm | Accounts | Footprint (one account) |
|----|-----|----------|-------------------------|
| 4 `updateOracle` | | `2 ≤ len` | market: `kLong`, `kShort`, `premiumEwma`, `markPrice`, `lastOracleSlot` |
| 5 `initPortfolio` | | `3 ≤ len` | portfolio: every byte |
| 14 `startWindDown` | | `1 ≤ len` | market: word 0 (`magic` and `status`) |
| 22 `setPortfolioMatcher` | bind | `3 ≤ len` | portfolio: `matcherCtx` |
| 22 `setPortfolioMatcher` | clear | `len = 2` | portfolio: `matcherCtx` |

Each instance holds on the `LocalTxSetup` domain only (see `Percolator.Core.Audit.OpOutcome`).
Byte spans are word-granular: the Op 14 span includes the `magic` bytes, which the store rewrites
with their old value (the exact decoded effect is `StartWindDownPermissionless`).

Only Op 14 is a permissionless crank. Ops 4 and 22 need an authority signature.

Non-vacuity: an accepting transaction for Ops 4, 5, 14 and the Op 22 bind arm, and a rejected one
for Op 14. The Op 22 clear arm has no witness here.
-/

set_option autoImplicit false

namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslEvent
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPubkeyQuery
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit

/-! ### 1. One Bridge For All Single-Target Handlers -/

/-- A span list covers every 8-byte store of the word list. -/
def WordsInSpans (spans : List (Nat × Nat)) (fs : Contract.Words) : Prop :=
  ∀ f ∈ fs, ∃ s ∈ spans, s.1 ≤ f.1.toNat ∧ f.1.toNat + 8 ≤ s.1 + s.2

/-- The footprint of a single-target handler. -/
def targetFootprint {ι : Type} (x : Query.Inputs ι) (target : ι) (spans : List (Nat × Nat)) :
    FieldFootprint :=
  ⟨[x.key target], fun _ => spans⟩

theorem storesWithin_words {k : Pubkey} {spans : List (Nat × Nat)} :
    ∀ fs : Contract.Words, WordsInSpans spans fs →
      StoresWithin ⟨[k], fun _ => spans⟩ (Contract.words k fs)
  | [], _ => trivial
  | (off, v) :: rest, h => by
    refine ⟨⟨List.mem_singleton.mpr rfl, fun j lo hi => ?_⟩,
      storesWithin_words rest fun f hf => h f (List.mem_cons_of_mem _ hf)⟩
    obtain ⟨s, hs, hlo, hhi⟩ := h (off, v) List.mem_cons_self
    have hlen : (u64ToLeBytes v).length = 8 := rfl
    dsimp only at hlo hhi
    exact ⟨List.mem_singleton.mpr rfl, s, hs, by omega, by omega⟩

theorem storesWithin_model {ι α β : Type} {len : UInt64} (h : VerifiedHandlerEv ι len α β)
    (spans : List (Nat × Nat)) (x : Query.Inputs ι) (slot : UInt64)
    (inside : ∀ a b, WordsInSpans spans (h.fields a slot b).words) :
    StoresWithin (targetFootprint x h.target spans) (h.model x slot) := by
  change StoresWithin _ (Query.Update.contract (x.key h.target) (h.toUpdateEv.evalWords x slot))
  unfold UpdateEv.evalWords
  cases hEval : h.toUpdateEv.eval x slot with
  | error _ => trivial
  | ok p =>
    obtain ⟨_, a, _, b, _, hfs, _⟩ := (h.toUpdateEv.eval_ok_iff x slot p.1 p.2).mp hEval
    refine storesWithin_words _ ?_
    rw [← hfs]
    exact inside a b

/-! ### 2. Footprint Spans -/

def oracleSpans : List (Nat × Nat) :=
  [(Market.kLongOff.toNat, 8), (Market.kShortOff.toNat, 8), (Market.premiumEwmaOff.toNat, 8),
    (Market.markPriceOff.toNat, 8), (Market.lastOracleSlotOff.toNat, 8)]

def initPortfolioSpans : List (Nat × Nat) := [(0, PflOff.size.toNat)]

def windDownSpans : List (Nat × Nat) := [(Market.magicOff.toNat, 8)]

def matcherSpans : List (Nat × Nat) := [(PortfolioHeader.matcherCtxOff.toNat, 32)]

theorem zeroWordList_bound (n : Nat) (off : UInt64) (hn : off.toNat + 8 * n < 2 ^ 64) :
    ∀ f ∈ zeroWordList n off, f.1.toNat + 8 ≤ off.toNat + 8 * n := by
  induction n generalizing off with
  | zero => intro f hf; cases hf
  | succ n ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · dsimp only
      omega
    have h8 : (off + 8).toNat = off.toNat + 8 := by
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt (show off.toNat + 8 < 2 ^ 64 by omega)
    have := ih (off + 8) (by omega) f hf
    omega

/-! ### 3. Instances -/

theorem updateOracle_opOutcome :
    CoreOpOutcome IxOp.updateOracle updateOracleHandler.model Chain.slot (fun m => 2 ≤ m)
      (fun x => targetFootprint x updateOracleHandler.target oracleSpans) := by
  refine ⟨updateOracle_refines_dispatch, fun x slot => storesWithin_model _ _ x slot ?_⟩
  intro a b f hf
  obtain ⟨⟨newP, _, _⟩, _, _, _⟩ := a
  obtain ⟨kL, kS, prem⟩ := b
  simp only [updateOracleHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_cons,
    List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [oracleSpans] <;> decide

theorem initPortfolio_opOutcome :
    CoreOpOutcome IxOp.initPortfolio initPortfolioHandler.model (fun _ => 0) (fun m => 3 ≤ m)
      (fun x => targetFootprint x initPortfolioHandler.target initPortfolioSpans) := by
  refine ⟨initPortfolio_refines_dispatch, fun x slot => storesWithin_model _ _ x slot ?_⟩
  intro a r f hf
  refine ⟨_, List.mem_singleton.mpr rfl, Nat.zero_le _, ?_⟩
  change f.1.toNat + 8 ≤ 0 + PflOff.size.toNat
  change f ∈ zeroWordList (PflOff.size.toNat / 8) 0 ++ _ at hf
  rcases List.mem_append.mp hf with hf | hf
  · have := zeroWordList_bound _ 0 (by decide) f hf
    exact Nat.le_trans this (by decide)
  simp only [putPubkey, LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_cons,
    List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide

theorem startWindDown_opOutcome :
    CoreOpOutcome IxOp.startWindDown startWindDownHandler.model Chain.slot (fun m => 1 ≤ m)
      (fun x => targetFootprint x startWindDownHandler.target windDownSpans) := by
  refine ⟨startWindDownPermissionless_proved.1, fun x slot => storesWithin_model _ _ x slot ?_⟩
  intro a b f hf
  simp only [startWindDownHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_singleton] at hf
  subst hf
  exact ⟨_, List.mem_singleton.mpr rfl, Nat.le_refl _, Nat.le_refl _⟩

theorem bindMatcher_opOutcome :
    CoreOpOutcome IxOp.setPortfolioMatcher bindMatcherHandler.model (fun _ => 0) (fun m => 3 ≤ m)
      (fun x => targetFootprint x bindMatcherHandler.target matcherSpans) := by
  refine ⟨setMatcherOwnerOnly_proved.1, fun x slot => storesWithin_model _ _ x slot ?_⟩
  intro a k f hf
  simp only [bindMatcherHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_cons,
    List.not_mem_nil, or_false] at hf
  refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
  rcases hf with rfl | rfl | rfl | rfl <;> dsimp only <;> decide

theorem clearMatcher_opOutcome :
    CoreOpOutcome IxOp.setPortfolioMatcher clearMatcherHandler.model (fun _ => 0) (fun m => m = 2)
      (fun x => targetFootprint x clearMatcherHandler.target matcherSpans) := by
  refine ⟨setMatcherOwnerOnly_proved.2.1, fun x slot => storesWithin_model _ _ x slot ?_⟩
  intro a k f hf
  simp only [clearMatcherHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_cons,
    List.not_mem_nil, or_false] at hf
  refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
  rcases hf with rfl | rfl | rfl | rfl <;> dsimp only <;> decide

/-! ### 4. Permissionless Crank (Op 14) -/

/-- Op 14 passes exactly on a writable, program-owned, stale active market. No signer condition
    appears on the right-hand side. -/
theorem startWindDown_passes_iff_state (t : OpTx 1 IxOp.startWindDown (fun m => 1 ≤ m)) :
    t.Passes ↔
      let x := t.inputs
      let m := Market.readBytes (x.acct 0).data
      x.writable 0 = true ∧ (x.acct 0).owner = x.pid ∧
      UInt64.ofNat (x.acct 0).data.size = Market.size ∧ m.magic = MAGIC_MARKET ∧
      m.status = STATUS_ACTIVE ∧ m.lastOracleSlot.toNat + m.maxStaleness.toNat < t.c.slot.toNat := by
  have hIx : 1 ≤ t.inputs.ix.size := t.pos
  rw [startWindDown_opOutcome.passes_iff]
  refine (Percolator.Verify.WindDown.updateEv_enabled startWindDown_safe
    (VerifiedHandler.prefixIndex 1 t.hLen) t.c.slot).trans ⟨?_, ?_⟩
  · rintro ⟨fs, ev, hEv⟩
    obtain ⟨_, wr, own, size, magic, status, stale, _⟩ :=
      (Percolator.Verify.WindDown.allowed ..).mp hEv
    exact ⟨wr, own, size, magic, status, stale⟩
  · rintro ⟨wr, own, size, magic, status, stale⟩
    exact ⟨_, _, (Percolator.Verify.WindDown.allowed t.inputs t.c.slot _ _).mpr
      ⟨hIx, wr, own, size, magic, status, stale, rfl, rfl⟩⟩

/-! ### 5. Non-Vacuity Witnesses -/

theorem updateOracle_accepting_witness :
    ∃ t : OpTx 2 IxOp.updateOracle (fun m => 2 ≤ m), t.Passes ∧
      ∃ k old new, t.c.accts k = some old ∧ t.post k = some new ∧
        (Market.readBytes old.data).markPrice ≠ (Market.readBytes new.data).markPrice := by
  obtain ⟨c, pid, mkt, auth, m0, m', price, S, _, pos, tag, found, _, _, changed, ok, after,
    mark, _⟩ := updateOracleAuthAndBudgetNV_proved
  refine ⟨⟨c, pid, updateOracleMetas mkt auth, [auth], updateOracleIx price 0 0,
    Nat.le_refl 2, Nat.le_refl 2, S, pos, tag⟩, ok,
    mkt, m0, m',
    found, after, ?_⟩
  rw [mark]
  exact changed

theorem initPortfolio_accepting_witness :
    ∃ t : OpTx 3 IxOp.initPortfolio (fun m => 3 ≤ m), t.Passes ∧
      ∃ k old new, t.c.accts k = some old ∧ t.post k = some new ∧
        byteArrayReadU32 old.data 0 = 0 ∧ (PortfolioHeader.readBytes new.data).magic = MAGIC_PORTFOLIO := by
  obtain ⟨c, pid, dex, pfl, owner, p0, p', S, _, pos, tag, found, fresh, ok, after, magic, _⟩ :=
    initPortfolioFreshAndZeroLegsNV_proved
  exact ⟨⟨c, pid, initPortfolioMetas dex pfl owner, [owner], initPortfolioIx,
    Nat.le_refl 3, Nat.le_refl 3, S, pos, tag⟩, ok,
    pfl, p0, p',
    found, after, fresh, magic⟩

theorem startWindDown_accepting_witness :
    ∃ t : OpTx 1 IxOp.startWindDown (fun m => 1 ≤ m), t.Passes ∧ t.sg = [] ∧
      ∃ k old new, t.c.accts k = some old ∧ t.post k = some new ∧
        (Market.readBytes old.data).status = STATUS_ACTIVE ∧
        (Market.readBytes new.data).status = STATUS_WINDDOWN := by
  obtain ⟨c, pid, mkt, ix, a, a', S, pos, tag, found, active, ok, after, wound⟩ :=
    startWindDownPermissionlessNV_proved
  exact ⟨⟨c, pid, windDownMetas mkt, [], ix,
    Nat.le_refl 1, Nat.le_refl 1, S, pos, tag⟩, ok,
    rfl, mkt, a, a',
    found, after, active, wound⟩

theorem startWindDown_rejecting_witness :
    ∃ t : OpTx 1 IxOp.startWindDown (fun m => 1 ≤ m), ¬ t.Passes ∧ t.post = t.c.accts := by
  obtain ⟨c, pid, mkt, ix, a, S, pos, tag, _, _, _, rejected, _⟩ := startWindDownRejectsFreshNV_proved
  let t : OpTx 1 IxOp.startWindDown (fun m => 1 ≤ m) :=
    ⟨c, pid, windDownMetas mkt, [], ix, Nat.le_refl 1, Nat.le_refl 1, S, pos, tag⟩
  have hf : ¬ t.Passes := fun h => Bool.false_ne_true (rejected.symm.trans h)
  exact ⟨t, hf, startWindDown_opOutcome.failed_unchanged t hf⟩

theorem bindMatcher_accepting_witness :
    ∃ t : OpTx 3 IxOp.setPortfolioMatcher (fun m => 3 ≤ m), t.Passes ∧
      ∃ k old new, t.c.accts k = some old ∧ t.post k = some new ∧
        (PortfolioHeader.readBytes old.data).matcherCtx ≠
          (PortfolioHeader.readBytes new.data).matcherCtx := by
  obtain ⟨c, pid, pfl, owner, matcher, ix, a, a', S, pos, tag, found, changed, ok, after, bound⟩ :=
    setMatcherOwnerOnlyNV_proved
  refine ⟨⟨c, pid, bindMatcherMetas pfl owner matcher, [owner], ix,
    Nat.le_refl 3, Nat.le_refl 3, S, pos, tag⟩, ok,
    pfl, a, a',
    found, after, ?_⟩
  rw [bound]
  exact changed

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Core.Proofs."

end Percolator.Core.Proofs
