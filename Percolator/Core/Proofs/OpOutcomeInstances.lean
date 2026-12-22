import Percolator.Core.Audit.OpOutcome
import Percolator.Core.Proofs.Core
import Percolator.Audit.ExitStepShort

/-!
# Percolator.Core.Proofs.OpOutcomeInstances

`CoreOpOutcome` instances over REAL compiled `Percolator.Core.dispatch` (`percolator-lean#333`):

| Op | Arm | Accounts | `n` / `minLen` | Footprint (one account) |
|----|-----|----------|----------------|-------------------------|
| 4 `updateOracle` | | `2 ≤ len` | 2 / 2 | market: `kLong`, `kShort`, `premiumEwma`, `markPrice`, `lastOracleSlot` |
| 5 `initPortfolio` | | `3 ≤ len` | 3 / 3 | portfolio: every byte |
| 14 `startWindDown` | | `1 ≤ len` | 1 / 1 | market: word 0 |
| 22 `setPortfolioMatcher` | bind | `3 ≤ len` | 3 / 2 | portfolio: `matcherCtx` |
| 22 `setPortfolioMatcher` | clear | `len = 2` | 2 / 2 | portfolio: `matcherCtx` |

All roles are `.distinct`: an alias inside the first `n` accounts is rejected, and accounts after
them may repeat any key (see `Percolator.Core.Audit.OpOutcome`). For Op 14 (`n = 1`) no alias is
possible. The bind arm's `minLen` is 2 because a 2-account Op 22 is the clear arm.

Byte spans are word-granular. Op 14's word 0 holds `magic` (bytes 0 to 3), `status` (byte 4), a
reserved byte (byte 5) and `maxFrontBps` (bytes 6 to 7). Only `status` changes; the store rewrites
the other fields with their old values (the exact decoded effect is
`StartWindDownPermissionless`).

Only Op 14 is a permissionless crank. Ops 4, 5 and 22 need a signature.

Non-vacuity: an accepting transaction for Ops 4, 5, 14 and both Op 22 arms, and a rejected one for
Op 14.
-/

set_option autoImplicit false

namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslEvent
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslTrailAndMatcher
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit Percolator.Audit
open Percolator.Verify.PromiseCoreWindDownCranksFwd (dispatch_route_slots windDown_refines_slots)
open LeanSVM.Verify.ConstructiveChainAuto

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

/-! ### 3. Rejection Arms -/

private theorem rejected_of_err {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray}
    (h : ∃ e t, Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .err e t) :
    Rejected c pid ms sg ix := by
  obtain ⟨e, t, h⟩ := h
  simp [Rejected, coreOk, runCore, executeChainTxn, h, Contract.succeeded]

private theorem dispatch_arm {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {op : UInt8} (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = op) :
    Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      Percolator.Verify.TypedChainComposition.route op ACC_MEM_LO
        (serializeTx c ms sg ix pid) := by
  have h := dispatch_route_slots (canonical hB pid) hPos
  rw [hOp] at h
  exact h

/-- A handler that starts with a strict parser rejects whenever that parser cannot succeed. -/
private theorem rejected_of_parser {α : Type} {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {op : UInt8} (hB : AgaveTxBounds c ms sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op) {m : SolanaM α} {f : α → SolanaM Unit}
    (arm : Percolator.Verify.TypedChainComposition.route op ACC_MEM_LO
      (serializeTx c ms sg ix pid) = (m >>= f) (serializeTx c ms sg ix pid))
    (no : ∀ r t, m (serializeTx c ms sg ix pid) ≠ .ok r t) : Rejected c pid ms sg ix := by
  refine rejected_of_err ?_
  rw [dispatch_arm hB hPos hOp, arm]
  exact err_of_bind_parse no

/-- Op 22 reads the account count, then takes the bind or the clear parser. -/
private theorem matcher_arm {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix) :
    Input.numAccounts ACC_MEM_LO (serializeTx c ms sg ix pid) =
      .ok (UInt64.ofNat ms.length) (serializeTx c ms sg ix pid) ∧
    (UInt64.ofNat ms.length ≥ 3 ↔ 3 ≤ ms.length) := by
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  have lt : ms.length < 2 ^ 64 := Nat.lt_of_le_of_lt hB.1 (by decide)
  refine ⟨?_, ?_⟩
  · change SvmStep.ok ((serializeTx c ms sg ix pid).readU64 ACC_MEM_LO) _ = _
    rw [hv.numAccsEq, txAccSpecs_length]
  · rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt]
    exact Iff.rfl

private theorem matcher_short {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.setPortfolioMatcher) (short : ms.length < 2) :
    Rejected c pid ms sg ix := by
  refine rejected_of_err ?_
  rw [dispatch_arm hB hPos hOp]
  change ∃ e t, Core.SimpleOps.handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c ms sg ix pid) = .err e t
  have num := matcher_arm (pid := pid) hB
  have no : ¬ UInt64.ofNat ms.length ≥ 3 := fun h => by
    have := num.2.mp h
    omega
  unfold Core.SimpleOps.handleSetPortfolioMatcher
  rw [LeanSVM.Verify.CheckedDispatch.bind_ok num.1]
  simp only [no, ↓reduceIte]
  exact err_of_bind_parse (parseStrict2_short hB short _ rfl)

/-! ### 3. Instances -/

/-- Every one of the first `n` accounts must have its own key. -/
abbrev distinct (n : Nat) : Fin n → DupRole := fun _ => .distinct

/-- On `.distinct` roles the first `n` canonical slots are non-duplicates. -/
private theorem prefix_nonDup {n : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : PrefixWithDup n (distinct n) c ms sg ix pid)
    (i : Fin ms.length) (hi : i.val < n) : S.slots.nonDup i = true :=
  resolvedSlotIdx_nonDup (fun _ => trivial) S ⟨i.val, hi⟩

private theorem aliased_of_dup {n : Nat} {ms : List TxAccMeta} (h : DupViolates (distinct n) ms) :
    n ≤ ms.length ∧ StrictInput.Aliased n ms :=
  dupViolates_iff_aliased_distinct.mp h

theorem updateOracle_opOutcome :
    CoreOpOutcome IxOp.updateOracle (distinct 2) updateOracleHandler.model Chain.slot
      (fun m => 2 ≤ m) 2 (fun x => targetFootprint x updateOracleHandler.target oracleSpans) := by
  refine ⟨fun c pid ms sg ix S _ hIx hOp => ?_, fun c pid ms sg ix hB hPos hOp _ dup => ?_,
    fun c pid ms sg ix hB hPos hOp short => ?_, fun x slot => storesWithin_model _ _ x slot ?_⟩
  · exact updateOracle_refines_slots S.slots S.lenLe (prefix_nonDup S) hIx hOp
  · obtain ⟨len, al⟩ := aliased_of_dup dup
    exact rejected_of_parser hB hPos hOp rfl (parseStrict2_alias hB len al _)
  · exact rejected_of_parser hB hPos hOp rfl (parseStrict2_short hB short _ rfl)
  intro a b f hf
  obtain ⟨⟨newP, _, _⟩, _, _, _⟩ := a
  obtain ⟨kL, kS, prem⟩ := b
  simp only [updateOracleHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_cons,
    List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [oracleSpans] <;> decide

theorem initPortfolio_opOutcome :
    CoreOpOutcome IxOp.initPortfolio (distinct 3) initPortfolioHandler.model (fun _ => 0)
      (fun m => 3 ≤ m) 3
      (fun x => targetFootprint x initPortfolioHandler.target initPortfolioSpans) := by
  refine ⟨fun c pid ms sg ix S _ hIx hOp => ?_, fun c pid ms sg ix hB hPos hOp _ dup => ?_,
    fun c pid ms sg ix hB hPos hOp short => ?_, fun x slot => storesWithin_model _ _ x slot ?_⟩
  · exact initPortfolio_refines_slots S.slots S.lenLe (prefix_nonDup S) hIx hOp
  · obtain ⟨len, al⟩ := aliased_of_dup dup
    exact rejected_of_parser hB hPos hOp rfl (parseStrict3_alias hB len al _)
  · exact rejected_of_parser hB hPos hOp rfl (parseStrict3_short hB short _ rfl)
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
    CoreOpOutcome IxOp.startWindDown (distinct 1) startWindDownHandler.model Chain.slot
      (fun m => 1 ≤ m) 1 (fun x => targetFootprint x startWindDownHandler.target windDownSpans) := by
  refine ⟨fun c pid ms sg ix S _ hIx hOp => ?_, fun c pid ms sg ix _ _ _ _ dup => ?_,
    fun c pid ms sg ix hB hPos hOp short => ?_, fun x slot => storesWithin_model _ _ x slot ?_⟩
  · exact windDown_refines_slots S.slots S.lenLe (prefix_nonDup S _ Nat.one_pos) ⟨hIx, hOp⟩
  · obtain ⟨_, i, j, lt, _⟩ := dup
    omega
  · refine rejected_of_err ?_
    rw [dispatch_arm hB hPos hOp]
    change ∃ e t, Core.SimpleOps.handleStartWindDown ACC_MEM_LO (serializeTx c ms sg ix pid) = .err e t
    rw [show Core.SimpleOps.handleStartWindDown ACC_MEM_LO =
        startWindDownHandler.entry Core.Kernels.getClockSlot PErr.aliasedAccounts ACC_MEM_LO from
      LeanSVM.Verify.DslEvent.verifiedBody_eq _ _]
    unfold LeanSVM.Verify.DslEvent.VerifiedHandlerEv.entry
    exact err_of_bind_parse (parsePrefixStrict_short hB short (by decide) _ rfl)
  intro a b f hf
  simp only [startWindDownHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_singleton] at hf
  subst hf
  exact ⟨_, List.mem_singleton.mpr rfl, Nat.le_refl _, Nat.le_refl _⟩

theorem bindMatcher_opOutcome :
    CoreOpOutcome IxOp.setPortfolioMatcher (distinct 3) bindMatcherHandler.model (fun _ => 0)
      (fun m => 3 ≤ m) 2 (fun x => targetFootprint x bindMatcherHandler.target matcherSpans) := by
  refine ⟨fun c pid ms sg ix S _ hIx hOp => ?_, fun c pid ms sg ix hB hPos hOp _ dup => ?_,
    fun c pid ms sg ix hB hPos hOp short => matcher_short hB hPos hOp short,
    fun x slot => storesWithin_model _ _ x slot ?_⟩
  · exact setMatcher_bind_handler_refines_slots S.slots (prefix_nonDup S) S.lenLe ⟨hIx, hOp⟩
  · obtain ⟨len, al⟩ := aliased_of_dup dup
    have num := matcher_arm (pid := pid) hB
    refine rejected_of_err ?_
    rw [dispatch_arm hB hPos hOp]
    change ∃ e t, Core.SimpleOps.handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c ms sg ix pid) = .err e t
    unfold Core.SimpleOps.handleSetPortfolioMatcher
    rw [LeanSVM.Verify.CheckedDispatch.bind_ok num.1]
    simp only [num.2.mpr len, ↓reduceIte]
    exact err_of_bind_parse (parseStrict3_alias hB len al _)
  intro a k f hf
  simp only [bindMatcherHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_cons,
    List.not_mem_nil, or_false] at hf
  refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
  rcases hf with rfl | rfl | rfl | rfl <;> dsimp only <;> decide

theorem clearMatcher_opOutcome :
    CoreOpOutcome IxOp.setPortfolioMatcher (distinct 2) clearMatcherHandler.model (fun _ => 0)
      (fun m => m = 2) 2 (fun x => targetFootprint x clearMatcherHandler.target matcherSpans) := by
  refine ⟨fun c pid ms sg ix S len hIx hOp => ?_, fun c pid ms sg ix hB hPos hOp two dup => ?_,
    fun c pid ms sg ix hB hPos hOp short => matcher_short hB hPos hOp short,
    fun x slot => storesWithin_model _ _ x slot ?_⟩
  · exact setMatcher_clear_handler_refines_slots S.slots (prefix_nonDup S) len ⟨hIx, hOp⟩
  · obtain ⟨len, al⟩ := aliased_of_dup dup
    have num := matcher_arm (pid := pid) hB
    have no : ¬ UInt64.ofNat ms.length ≥ 3 := fun h => by
      have := num.2.mp h
      omega
    refine rejected_of_err ?_
    rw [dispatch_arm hB hPos hOp]
    change ∃ e t, Core.SimpleOps.handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c ms sg ix pid) = .err e t
    unfold Core.SimpleOps.handleSetPortfolioMatcher
    rw [LeanSVM.Verify.CheckedDispatch.bind_ok num.1]
    simp only [no, ↓reduceIte]
    exact err_of_bind_parse (parseStrict2_alias hB len al _)
  intro a k f hf
  simp only [clearMatcherHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_cons,
    List.not_mem_nil, or_false] at hf
  refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
  rcases hf with rfl | rfl | rfl | rfl <;> dsimp only <;> decide

/-! ### 4. Permissionless Crank (Op 14) -/

/-- Op 14 passes exactly on a writable, program-owned, stale active market. No signer condition
    appears on the right-hand side. -/
theorem startWindDown_passes_iff_state (t : OpTx 1 IxOp.startWindDown (distinct 1) (fun m => 1 ≤ m)) :
    t.Passes ↔
      let x := t.inputs
      let m := Market.readBytes (x.acct 0).data
      x.writable 0 = true ∧ (x.acct 0).owner = x.pid ∧
      UInt64.ofNat (x.acct 0).data.size = Market.size ∧ m.magic = MAGIC_MARKET ∧
      m.status = STATUS_ACTIVE ∧ m.lastOracleSlot.toNat + m.maxStaleness.toNat < t.c.slot.toNat := by
  have hIx : 1 ≤ t.inputs.ix.size := t.pos
  rw [startWindDown_opOutcome.passes_iff]
  refine (Percolator.Verify.WindDown.updateEv_enabled startWindDown_safe
    (resolvedSlotIdx (distinct 1) t.ms t.setup.lenLe) t.c.slot).trans ⟨?_, ?_⟩
  · rintro ⟨fs, ev, hEv⟩
    obtain ⟨_, wr, own, size, magic, status, stale, _⟩ :=
      (Percolator.Verify.WindDown.allowed ..).mp hEv
    exact ⟨wr, own, size, magic, status, stale⟩
  · rintro ⟨wr, own, size, magic, status, stale⟩
    exact ⟨_, _, (Percolator.Verify.WindDown.allowed t.inputs t.c.slot _ _).mpr
      ⟨hIx, wr, own, size, magic, status, stale, rfl, rfl⟩⟩

/-! ### 5. Non-Vacuity Witnesses -/

theorem updateOracle_accepting_witness :
    ∃ t : OpTx 2 IxOp.updateOracle (distinct 2) (fun m => 2 ≤ m), t.Passes ∧
      ∃ k old new, t.c.accts k = some old ∧ t.post k = some new ∧
        (Market.readBytes old.data).markPrice ≠ (Market.readBytes new.data).markPrice := by
  obtain ⟨c, pid, mkt, auth, m0, m', price, S, _, pos, tag, found, _, _, changed, ok, after,
    mark, _⟩ := updateOracleAuthAndBudgetNV_proved
  refine ⟨⟨c, pid, updateOracleMetas mkt auth, [auth], updateOracleIx price 0 0,
    Nat.le_refl 2, .ofLocal (fun _ => trivial) S (Nat.le_refl 2), pos, tag⟩, ok,
    mkt, m0, m',
    found, after, ?_⟩
  rw [mark]
  exact changed

theorem initPortfolio_accepting_witness :
    ∃ t : OpTx 3 IxOp.initPortfolio (distinct 3) (fun m => 3 ≤ m), t.Passes ∧
      ∃ k old new, t.c.accts k = some old ∧ t.post k = some new ∧
        byteArrayReadU32 old.data 0 = 0 ∧ (PortfolioHeader.readBytes new.data).magic = MAGIC_PORTFOLIO := by
  obtain ⟨c, pid, dex, pfl, owner, p0, p', S, _, pos, tag, found, fresh, ok, after, magic, _⟩ :=
    initPortfolioFreshAndZeroLegsNV_proved
  exact ⟨⟨c, pid, initPortfolioMetas dex pfl owner, [owner], initPortfolioIx,
    Nat.le_refl 3, .ofLocal (fun _ => trivial) S (Nat.le_refl 3), pos, tag⟩, ok,
    pfl, p0, p',
    found, after, fresh, magic⟩

theorem startWindDown_accepting_witness :
    ∃ t : OpTx 1 IxOp.startWindDown (distinct 1) (fun m => 1 ≤ m), t.Passes ∧ t.sg = [] ∧
      ∃ k old new, t.c.accts k = some old ∧ t.post k = some new ∧
        (Market.readBytes old.data).status = STATUS_ACTIVE ∧
        (Market.readBytes new.data).status = STATUS_WINDDOWN := by
  obtain ⟨c, pid, mkt, ix, a, a', S, pos, tag, found, active, ok, after, wound⟩ :=
    startWindDownPermissionlessNV_proved
  exact ⟨⟨c, pid, windDownMetas mkt, [], ix,
    Nat.le_refl 1, .ofLocal (fun _ => trivial) S (Nat.le_refl 1), pos, tag⟩, ok,
    rfl, mkt, a, a',
    found, after, active, wound⟩

theorem startWindDown_rejecting_witness :
    ∃ t : OpTx 1 IxOp.startWindDown (distinct 1) (fun m => 1 ≤ m), ¬ t.Passes ∧ t.post = t.c.accts := by
  obtain ⟨c, pid, mkt, ix, a, S, pos, tag, _, _, _, rejected, _⟩ := startWindDownRejectsFreshNV_proved
  let t : OpTx 1 IxOp.startWindDown (distinct 1) (fun m => 1 ≤ m) :=
    ⟨c, pid, windDownMetas mkt, [], ix, Nat.le_refl 1,
      .ofLocal (fun _ => trivial) S (Nat.le_refl 1), pos, tag⟩
  have hf : ¬ t.Passes := fun h => Bool.false_ne_true (rejected.symm.trans h)
  exact ⟨t, hf, startWindDown_opOutcome.failed_unchanged t hf⟩

theorem bindMatcher_accepting_witness :
    ∃ t : OpTx 3 IxOp.setPortfolioMatcher (distinct 3) (fun m => 3 ≤ m), t.Passes ∧
      ∃ k old new, t.c.accts k = some old ∧ t.post k = some new ∧
        (PortfolioHeader.readBytes old.data).matcherCtx ≠
          (PortfolioHeader.readBytes new.data).matcherCtx := by
  obtain ⟨c, pid, pfl, owner, matcher, ix, a, a', S, pos, tag, found, changed, ok, after, bound⟩ :=
    setMatcherOwnerOnlyNV_proved
  refine ⟨⟨c, pid, bindMatcherMetas pfl owner matcher, [owner], ix,
    Nat.le_refl 3, .ofLocal (fun _ => trivial) S (Nat.le_refl 3), pos, tag⟩, ok,
    pfl, a, a',
    found, after, ?_⟩
  rw [bound]
  exact changed

/-- An owner-signed 2-account Op 22 clears a bound matcher through `Core.dispatch`. -/
theorem clearMatcher_accepting_witness :
    ∃ t : OpTx 2 IxOp.setPortfolioMatcher (distinct 2) (fun m => m = 2),
      t.Passes ∧ t.ms.length = 2 ∧ t.sg = [Core.Abi.abiOwnerKey] ∧
      ∃ k old new, t.c.accts k = some old ∧ t.post k = some new ∧
        (PortfolioHeader.readBytes old.data).owner ∈ t.sg ∧
        (PortfolioHeader.readBytes old.data).matcherCtx ≠ Pubkey.zero ∧
        (PortfolioHeader.readBytes new.data).matcherCtx = Pubkey.zero := by
  let a := Core.Abi.mkPortfolioAcct Core.Abi.abiOwnerKey Core.Abi.abiMatcherKey
  let c := WitnessAuto.mkChain 1 [a]
  let ms : List TxAccMeta := [⟨Core.Abi.abiPflKey, true⟩, ⟨Core.Abi.abiOwnerKey, false⟩]
  let ix : ByteArray := ⟨#[IxOp.setPortfolioMatcher]⟩
  have S : LocalTxSetup c ms [Core.Abi.abiOwnerKey] ix Core.Abi.abiPid :=
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have found : c.accts Core.Abi.abiPflKey = some a := rfl
  have bound : (PortfolioHeader.readBytes a.data).matcherCtx ≠ Pubkey.zero := by decide +kernel
  have ok : coreOk c Core.Abi.abiPid ms [Core.Abi.abiOwnerKey] ix = true := by decide +kernel
  have live : Live c ms := fun k _ b hb => by
    change List.find? (fun acct => acct.key == k) [a] = some b at hb
    have mem : b ∈ [a] := List.mem_of_find?_eq_some hb
    rw [List.mem_singleton.mp mem]
    decide
  obtain ⟨pfl, owner, a', h0, _, owns, signed, after, header, _⟩ :=
    setMatcher_backward_proved c Core.Abi.abiPid ms [Core.Abi.abiOwnerKey] ix S live (by decide) rfl ok
  cases Option.some.inj h0
  have ownerSigned : (PortfolioHeader.readBytes a.data).owner ∈ [Core.Abi.abiOwnerKey] := by
    rw [acctOrEmpty_of_lookup found] at owns
    exact owns ▸ signed
  refine ⟨⟨c, Core.Abi.abiPid, ms, [Core.Abi.abiOwnerKey], ix, rfl,
    .ofLocal (fun _ => trivial) S (Nat.le_refl 2), Nat.one_pos, rfl⟩, ok, rfl, rfl,
    Core.Abi.abiPflKey, a, a', found, after, ownerSigned, bound, ?_⟩
  rw [header]
  rfl

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Core.Proofs."

end Percolator.Core.Proofs
