import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.DslEvent
import Percolator.Matchers.Audit.PropAmm
import Percolator.Matchers.Proofs.Declared
import Percolator.PropAmm.Proofs.RecordLemmas
import Percolator.PropAmm.Proofs.QuoteProof
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.HandlerClosesForm

/-! # Proofs of the PropAMM's promises: `UpdatePropAmm` -/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslBranch Percolator Percolator.PropAmm Percolator.PropAmm.Audit
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open Percolator.Declared

namespace Percolator.PropAmm.Proofs

theorem table : entry = CheckedDispatch.dispatchRows rows PErr.invalidInstruction := rfl
theorem unique : (rows.map Prod.fst).Nodup := by decide

theorem updateEntry_eq :
    updateEntry = Handler.entry (fun _ => updateHandler) getClockSlot PErr.aliasedAccounts :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem update_row : ((1 : UInt8), CheckedDispatch.exactly 2
    (Handler.entry (fun _ => updateHandler) getClockSlot PErr.aliasedAccounts)) ∈ rows := by
  rw [← updateEntry_eq]
  exact List.Mem.tail _ (List.Mem.head _)

end Percolator.PropAmm.Proofs

namespace Percolator.PropAmm.Steps

/-- What the read gives on the instruction and the context. -/
def seenOf (x : Inputs (Fin 2)) : Update :=
  let c := view (x.acct 0).data
  { paused := byteArrayRead x.ix 1, allowedCount := c.allowedCount, unused1 := c.unused1, unused2 := c.unused2,
    unused3 := c.unused3, halfSpread := byteArrayReadU64 x.ix 4, impact := byteArrayReadU64 x.ix 12,
    maxFill := byteArrayReadU64 x.ix 20, maxAge := byteArrayReadU64 x.ix 28, maxConf := byteArrayReadU64 x.ix 36,
    rate := byteArrayReadU64 x.ix 44 }

/-- The checks of the read. -/
def Acceptable (x : Inputs (Fin 2)) : Prop :=
  x.key 1 = (view (x.acct 0).data).owner ∧ byteArrayRead x.ix 1 ≤ 1 ∧ byteArrayReadU64 x.ix 4 ≤ BPS_DEN ∧
    byteArrayReadU64 x.ix 12 ≤ BPS_DEN ∧ 0 < byteArrayReadU64 x.ix 20 ∧ 0 < byteArrayReadU64 x.ix 28 ∧
    byteArrayReadU64 x.ix 36 ≤ BPS_DEN ∧
    NeverOverflows (byteArrayReadU64 x.ix 4) (byteArrayReadU64 x.ix 12) (byteArrayReadU64 x.ix 20)
      (byteArrayReadU64 x.ix 28) (byteArrayReadU64 x.ix 44)

/-- `largestMove` is the impact of the largest fill, whole. -/
theorem largestMove_nat (maxFill impact : UInt64) (small : impact ≤ BPS_DEN) :
    (largestMove maxFill impact).toNat = maxFill.toNat * impact.toNat / POS_SCALE.toNat := by
  have low : impact.toNat ≤ 10000 := UInt64.le_iff_toNat_le.mp small
  have scale : (1000000 : UInt64).toNat = 1000000 := rfl
  have size := maxFill.toNat_lt
  have rest : maxFill.toNat % 1000000 < 1000000 := Nat.mod_lt _ (by omega)
  have part : maxFill.toNat % 1000000 * impact.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt rest) low) (by omega)
  have whole : maxFill.toNat / 1000000 * impact.toNat ≤ maxFill.toNat / 1000000 * 10000 :=
    Nat.mul_le_mul_left _ low
  have split : maxFill.toNat * impact.toNat / 1000000 =
      maxFill.toNat / 1000000 * impact.toNat + maxFill.toNat % 1000000 * impact.toNat / 1000000 := by
    conv => lhs; rw [← Nat.div_add_mod maxFill.toNat 1000000]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_add_div (by omega)]
  have scaled : POS_SCALE.toNat = 1000000 := rfl
  unfold largestMove
  rw [scaled, split, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_div, UInt64.toNat_mul,
    UInt64.toNat_mod, scale, Nat.mod_eq_of_lt part,
    Nat.mod_eq_of_lt (show maxFill.toNat / 1000000 * impact.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- The program's test is the page's `NeverOverflows`. -/
theorem settings_iff (half impact maxFill maxAge rate : UInt64) (small : half ≤ BPS_DEN) (low : impact ≤ BPS_DEN) :
    spreadFits half (largestMove maxFill impact) maxAge rate = true ↔
      NeverOverflows half impact maxFill maxAge rate := by
  rw [spreadFits_iff _ _ _ _ (UInt64.le_iff_toNat_le.mp small), largestMove_nat _ _ low]
  exact Iff.rfl

theorem update_read (x : Inputs (Fin 2)) (v : Update) :
    updateHandler.read.eval x = .ok v ↔ Acceptable x ∧ v = seenOf x := by
  unfold updateHandler
  dsimp only
  query_ok [Query.argByteAt, Query.arg, Context.q.owner, Context.q.allowedCount, Context.q.unused1, Context.q.unused2,
    Context.q.unused3]
  change (x.key 1 = (view (x.acct 0).data).owner ∧ byteArrayRead x.ix 1 ≤ 1 ∧
    ((byteArrayReadU64 x.ix 4 ≤ BPS_DEN ∧ byteArrayReadU64 x.ix 12 ≤ BPS_DEN) ∧ 0 < byteArrayReadU64 x.ix 20) ∧
    (0 < byteArrayReadU64 x.ix 28 ∧ byteArrayReadU64 x.ix 36 ≤ BPS_DEN) ∧
    spreadFits (byteArrayReadU64 x.ix 4) (largestMove (byteArrayReadU64 x.ix 20) (byteArrayReadU64 x.ix 12))
      (byteArrayReadU64 x.ix 28) (byteArrayReadU64 x.ix 44) = true ∧
    seenOf x = v) ↔ Acceptable x ∧ v = seenOf x
  unfold Acceptable
  exact ⟨fun ⟨a, b, c, m, f, e⟩ =>
      ⟨⟨a, b, c.1.1, c.1.2, c.2, m.1, m.2, (settings_iff _ _ _ _ _ c.1.1 c.1.2).mp f⟩, e.symm⟩,
    fun ⟨⟨a, b, c, d, g, h, i, f⟩, e⟩ =>
      ⟨a, b, ⟨⟨c, d⟩, g⟩, ⟨h, i⟩, (settings_iff _ _ _ _ _ c d).mpr f, e.symm⟩⟩

end Percolator.PropAmm.Steps

namespace Percolator.PropAmm.Proofs
open Percolator.PropAmm.Steps

theorem computed_iff (r b : Update) : (updateHandler.compute r 0).eval = .ok b ↔ b = r := by
  change Except.ok r = Except.ok b ↔ _
  exact ⟨fun h => (Except.ok.inj h).symm, fun h => by rw [h]⟩

/-- The writes of an update lie in the settings. -/
def settingWords (v : Update) : Contract.Words :=
  (Context.set [.halfSpreadBps v.halfSpread, .impactBps v.impact, .maxFillQty v.maxFill,
    .word25 v.paused v.allowedCount v.unused1 v.unused2 v.unused3, .maxAge v.maxAge, .maxConfBps v.maxConf,
    .staleCentiBps v.rate]).words

theorem settings_miss (v : Update) (j n : Nat) (away : j + n ≤ 176 ∨ 296 ≤ j) :
    TypedRecord.Miss (settingWords v) j n := by
  intro w member
  have offsets : w.1 ∈ ([176, 184, 192, 200, 272, 280, 288] : List UInt64) :=
    List.mem_map_of_mem (f := Prod.fst) member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at offsets
  rcases offsets with h | h | h | h | h | h | h <;> rw [h] <;> simp only [UInt64.reduceToNat] <;> omega

theorem update_safe : updateHandler.toUpdateN.Safe := by
  refine updateHandler.safe (tSpecs := fun _ => contextSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne)
    (fun _ => List.Mem.tail _ (List.Mem.head _)) (fun _ => rfl) (fun _ => rfl)
    (fun x a slot b long sat apart read computed _ => ?_)
  change Contract.Fits 776 (Context.set _).words
  exact Context.set_fits _ _ (by decide)

theorem update_bounded : updateHandler.toUpdateN.Bounded := by
  refine updateHandler.bounded (fun p listed => ?_) (fun x long sat _ => ?_)
  · simp only [updateHandler, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, show 0 + 4 ≤ 776 by decide⟩
  · have size : UInt64.ofNat (x.acct 0).data.size = 776 :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize 776 rfl
    have has : ∀ n : Nat, n ≤ 52 → n ≤ x.ix.size := fun n h => Nat.le_trans h long
    unfold updateHandler
    dsimp only
    repeat' first
      | exact trivial
      | refine bind_bounded _ _ x ⟨trivial, Context.fits_q.owner size (by decide)⟩ fun _ _ => ?_
      | refine bind_bounded _ _ x (has _ (by decide)) fun _ _ => ?_
      | refine bind_bounded _ _ x (Context.fits_q.allowedCount size (by decide)) fun _ _ => ?_
      | refine bind_bounded _ _ x (Context.fits_q.unused1 size (by decide)) fun _ _ => ?_
      | refine bind_bounded _ _ x (Context.fits_q.unused2 size (by decide)) fun _ _ => ?_
      | refine bind_bounded _ _ x (Context.fits_q.unused3 size (by decide)) fun _ _ => ?_
      | refine bind_bounded _ _ x trivial fun _ _ => ?_

/-- The two accounts' checks, in the words of the promise. -/
theorem specs_iff (d : Audit.Update) :
    (∀ p ∈ updateHandler.specs, p.2.Sat d.inputs p.1) ↔
      d.key 1 ∈ d.sg ∧ metaIsWritable d.metas (d.key 0) = true ∧
        IsContext (d.c.acctOrEmpty (d.key 0)) d.pid := by
  have one : ({ signer := true } : AccountSpec (Fin 2)).Sat d.inputs (1 : Fin 2) ↔ d.key 1 ∈ d.sg := by
    refine (d.sat_plain 1 _ rfl rfl rfl rfl rfl).trans ⟨fun h => h.2 rfl, fun h => ⟨fun w => ?_, fun _ => h⟩⟩
    cases w
  have two : contextSpec.Sat d.inputs (0 : Fin 2) ↔
      metaIsWritable d.metas (d.key 0) = true ∧ IsContext (d.c.acctOrEmpty (d.key 0)) d.pid := by
    refine (d.sat_record 0 contextSpec rfl rfl rfl rfl (UInt64.le_refl _)).trans
      ⟨fun h => ⟨h.1 rfl, h.2.2⟩, fun h => ⟨fun _ => h.1, fun s => ?_, h.2⟩⟩
    cases s
  simp only [updateHandler, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    one, two]

theorem update_exactly : Audit.Update.ExactlyThisManyAccounts :=
  Attempt.exactlyOf (fun d h => d.row table update_row h unique)

theorem update_both (d : Audit.Update) (ok : d.ok) :
    d.Allowed ∧ d.Effect ∧ d.context.OnlyDataChanges ∧ d.OnlyChanges [d.context.key] ∧ d.calls = [] := by
  have met := d.met (fun _ => updateHandler) table update_row update_safe update_bounded ok (by decide) unique
  have long := long_of_ok d (fun _ => updateHandler) table update_row update_safe update_bounded ok (by decide) unique
  obtain ⟨count, distinct, specs, v, new, read, computed⟩ := met
  obtain ⟨accept, rfl⟩ := (update_read _ v).mp read
  have same := (computed_iff _ _).mp computed
  subst same
  obtain ⟨own, paused, half, low, fill, age, conf, never⟩ := accept
  obtain ⟨signs, writes, record⟩ := (specs_iff d).mp specs
  have ran := d.row table update_row ok unique
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (by decide)
  obtain ⟨_, v', new', _, -, read', computed', -, silent, wrote⟩ :=
    Handler.ran_quiet (fun _ => updateHandler) update_safe update_bounded (fun _ _ _ _ => rfl) d.fits ran (by decide)
  have vv : v' = seenOf d.inputs := Except.ok.inj (read'.symm.trans read)
  subst vv
  have nn := (computed_iff _ _).mp computed'
  subst nn
  have listed : (d.key 0, (updateHandler.fields 0 (seenOf d.inputs) d.c.slot (seenOf d.inputs)).words) ∈
      List.ofFn fun i : Fin 1 => (d.key (updateHandler.targets i),
        (updateHandler.fields i (seenOf d.inputs) d.c.slot (seenOf d.inputs)).words) :=
    List.mem_ofFn.mpr ⟨0, rfl⟩
  have live := record.1
  have data := d.newData ok wrote listed (List.not_mem_nil) live (R := ByteArray) id
  have only := d.onlyData ok wrote listed (List.not_mem_nil) live (R := ByteArray) id
  have others : d.OnlyChanges [d.key 0] := by
    refine d.onlyChanges wrote (fun p member => ?_) (fun _ m => nomatch m)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact List.mem_singleton.mpr rfl
  have size : (d.c.acctOrEmpty (d.key 0)).data.size = 776 := record.2.2.1
  refine ⟨⟨count, distinct, long, writes, record, signs, own.symm, paused, half, low, fill, age, conf, never⟩, ?_,
    only, others, silent⟩
  have bytes : d.context.new.data = applyWordsBytes d.context.old.data (settingWords (seenOf d.inputs)) :=
    (congrArg ChainAcct.data data).trans (afterWrites_data _ _)
  unfold Audit.Update.Effect
  dsimp only
  rw [bytes]
  have word : ∀ j, j + 8 ≤ 176 ∨ 296 ≤ j →
      byteArrayReadU64 (applyWordsBytes d.context.old.data (settingWords (seenOf d.inputs))) j =
        byteArrayReadU64 d.context.old.data j :=
    fun j away => TypedRecord.read64_miss _ _ _ (settings_miss _ _ _ away)
  refine ⟨?_, ?_, fun i small => word _ (.inl (by omega)), fun i _ => ?_⟩
  · exact TypedRecord.read32_miss _ _ _ (settings_miss _ _ _ (.inl (by decide)))
  · show Context.readBytes (applyWordsBytes (d.c.acctOrEmpty (d.key 0)).data (settingWords (seenOf d.inputs))) = _
    unfold settingWords
    rw [Context.readBytes_set _ _ (by rw [size]; decide)]
    rfl
  · refine ⟨?_, word _ (.inr (by omega)), word _ (.inr (by omega)), word _ (.inr (by omega))⟩
    unfold adapterOf byteArrayReadPubkey
    rw [word _ (.inr (by omega)), word _ (.inr (by omega)), word _ (.inr (by omega)), word _ (.inr (by omega))]

theorem update_works (d : Audit.Update) (al : d.Allowed) : d.ok := by
  obtain ⟨count, distinct, long, writes, record, signs, own, paused, half, low, fill, age, conf, never⟩ := al
  refine d.meets (fun _ => updateHandler) table update_row update_safe update_bounded (fun _ _ _ => rfl)
    (fun _ m => nomatch m) long ?_ (by decide) unique
  have accept : Acceptable d.inputs := ⟨own.symm, paused, half, low, fill, age, conf, never⟩
  exact ⟨count, distinct, (specs_iff d).mpr ⟨signs, writes, record⟩, seenOf d.inputs, seenOf d.inputs,
    (update_read _ _).mpr ⟨accept, rfl⟩, (computed_iff _ _).mpr rfl⟩

theorem exactlyWhenAllowed : Audit.UpdateExactlyWhenAllowed :=
  ⟨update_exactly, fun d => ⟨fun ok => (update_both d ok).1, update_works d⟩⟩

theorem effect : Audit.UpdateEffect := fun d ok => (update_both d ok).2

/-! ### An update that works -/

def progKey : Pubkey := ⟨1, 0, 0, 0⟩
def contextKey : Pubkey := ⟨2, 0, 0, 0⟩
def ownerKey : Pubkey := ⟨3, 0, 0, 0⟩

/-- A context of `ownerKey`, all settings zero. -/
def contextAcct : ChainAcct :=
  ⟨contextKey, progKey, 1, ⟨⟨u32ToLeBytes Context.marker ++ List.replicate 140 0 ++ pubkeyToBytes ownerKey ++
    List.replicate 600 0⟩⟩, false⟩

def ownerAcct : ChainAcct := ⟨ownerKey, Pubkey.zero, 1, ByteArray.empty, false⟩

/-- Spread 10 bps, impact 0, fill limit 100, age limit 60, no discount of confidence, no age part, not paused. -/
def updateIx : ByteArray :=
  ⟨#[1, 0, 0, 0] ++ (u64ToLeBytes 10).toArray ++ (u64ToLeBytes 0).toArray ++ (u64ToLeBytes 100).toArray ++
    (u64ToLeBytes 60).toArray ++ (u64ToLeBytes 0).toArray ++ (u64ToLeBytes 0).toArray⟩

def attempt : Audit.Update where
  c := WitnessAuto.mkChain 10 [contextAcct, ownerAcct]
  pid := progKey
  sg := [ownerKey]
  ix := updateIx
  metas := [⟨contextKey, true⟩, ⟨ownerKey, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 2
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 2 ≤ _ by decide) (by decide) fun m member =>
    Nat.le_trans (by
      revert m
      decide +kernel : ((WitnessAuto.mkChain 10 [contextAcct, ownerAcct]).acctOrEmpty m.key).data.size ≤ 10_000)
      (by decide)
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested progKey
  unlinked := unlinked_nil

theorem someUpdateSucceeds : Audit.SomeUpdateSucceeds :=
  ⟨attempt, update_works attempt (by
    unfold Audit.Update.Allowed Attempt.Distinct IsContext IsRecord NeverOverflows
    refine ⟨rfl, by decide +kernel, by decide +kernel, rfl, ⟨by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩, .head _, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)⟩

theorem updateLeavesQuotable : Audit.UpdateLeavesQuotable := by
  intro d ok
  obtain ⟨allowed, effect, -⟩ := update_both d ok
  obtain ⟨-, -, -, -, -, -, -, -, half, -, fill, age, conf, never⟩ := allowed
  dsimp only
  rw [effect.2.1]
  exact ⟨fill, age, half, conf, never, rfl⟩

end Percolator.PropAmm.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.PropAmm.Proofs."
