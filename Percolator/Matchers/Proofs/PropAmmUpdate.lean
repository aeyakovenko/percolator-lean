import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.DslEvent
import Percolator.Matchers.Audit.PropAmm
import Percolator.Matchers.Proofs.LimitBook
import Percolator.PropAmm.RecordLemmas
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.HandlerClosesForm

/-! # Proofs of the PropAMM's promises: `UpdatePropAmm` -/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslBranch Percolator Percolator.PropAmm Percolator.PropAmm.Audit
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open Percolator.LimitBook.Proofs (long_of_ok bind_bounded afterWrites_data)

namespace Percolator.PropAmm.Proofs

theorem table : entry = CheckedDispatch.dispatchRows rows PErr.invalidInstruction := rfl
theorem unique : (rows.map Prod.fst).Nodup := by decide

theorem updateEntry_eq :
    updateEntry = Handler.entry (fun _ => updateHandler) getClockSlot PErr.aliasedAccounts :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem update_row : ((1 : UInt8), CheckedDispatch.exactly 2
    (Handler.entry (fun _ => updateHandler) getClockSlot PErr.aliasedAccounts)) ∈ rows := by
  rw [← updateEntry_eq]
  exact List.Mem.head _

end Percolator.PropAmm.Proofs

namespace Percolator.PropAmm.Steps

/-- What the read gives on the instruction and the context. -/
def seenOf (x : Inputs (Fin 2)) : Update :=
  let c := view (x.acct 0).data
  { paused := byteArrayRead x.ix 1, allowedCount := c.allowedCount, unused1 := c.unused1, unused2 := c.unused2,
    unused3 := c.unused3, halfSpread := byteArrayReadU64 x.ix 4, impact := byteArrayReadU64 x.ix 12,
    maxFill := byteArrayReadU64 x.ix 20 }

/-- The checks of the read. -/
def Acceptable (x : Inputs (Fin 2)) : Prop :=
  x.key 1 = (view (x.acct 0).data).owner ∧ byteArrayRead x.ix 1 ≤ 1 ∧ byteArrayReadU64 x.ix 4 ≤ BPS_DEN ∧
    byteArrayReadU64 x.ix 12 ≤ BPS_DEN ∧ 0 < byteArrayReadU64 x.ix 20 ∧
    (byteArrayReadU64 x.ix 20).toNat * (byteArrayReadU64 x.ix 12).toNat + (byteArrayReadU64 x.ix 4).toNat < 2 ^ 64

theorem quoteFits_iff (half impact maxFill : UInt64) (small : half ≤ BPS_DEN) :
    quoteFits half impact maxFill = true ↔ maxFill.toNat * impact.toNat + half.toNat < 2 ^ 64 := by
  have low : half.toNat ≤ 10000 := UInt64.le_iff_toNat_le.mp small
  have top : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have room : ((0xFFFFFFFFFFFFFFFF : UInt64) - half).toNat = 2 ^ 64 - 1 - half.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), top]
  unfold quoteFits
  by_cases zero : impact = 0
  · subst zero
    simp
    omega
  · have positive : 0 < impact.toNat := Nat.pos_of_ne_zero fun h => zero (UInt64.toNat_inj.mp h)
    simp only [Bool.or_eq_true, beq_iff_eq, zero, false_or, decide_eq_true_eq]
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_div, room, Nat.le_div_iff_mul_le positive]
    omega

theorem update_read (x : Inputs (Fin 2)) (v : Update) :
    updateHandler.read.eval x = .ok v ↔ Acceptable x ∧ v = seenOf x := by
  unfold updateHandler
  dsimp only
  query_ok [Query.argByteAt, Query.arg, Context.q.owner, Context.q.allowedCount, Context.q.unused1, Context.q.unused2,
    Context.q.unused3]
  change (x.key 1 = (view (x.acct 0).data).owner ∧ byteArrayRead x.ix 1 ≤ 1 ∧
    ((byteArrayReadU64 x.ix 4 ≤ BPS_DEN ∧ byteArrayReadU64 x.ix 12 ≤ BPS_DEN) ∧ 0 < byteArrayReadU64 x.ix 20) ∧
    quoteFits (byteArrayReadU64 x.ix 4) (byteArrayReadU64 x.ix 12) (byteArrayReadU64 x.ix 20) = true ∧
    seenOf x = v) ↔ Acceptable x ∧ v = seenOf x
  unfold Acceptable
  exact ⟨fun ⟨a, b, c, f, e⟩ => ⟨⟨a, b, c.1.1, c.1.2, c.2, (quoteFits_iff _ _ _ c.1.1).mp f⟩, e.symm⟩,
    fun ⟨⟨a, b, c, d, g, f⟩, e⟩ => ⟨a, b, ⟨⟨c, d⟩, g⟩, (quoteFits_iff _ _ _ c).mpr f, e.symm⟩⟩

end Percolator.PropAmm.Steps

namespace Percolator.PropAmm.Proofs
open Percolator.PropAmm.Steps

theorem computed_iff (r b : Update) : (updateHandler.compute r 0).eval = .ok b ↔ b = r := by
  change Except.ok r = Except.ok b ↔ _
  exact ⟨fun h => (Except.ok.inj h).symm, fun h => by rw [h]⟩

theorem update_safe : updateHandler.toUpdateN.Safe := by
  refine updateHandler.safe (tSpecs := fun _ => contextSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne)
    (fun _ => List.Mem.tail _ (List.Mem.head _)) (fun _ => rfl) (fun _ => rfl)
    (fun x a slot b long sat apart read computed _ => ?_)
  change Contract.Fits 272 (Context.set _).words
  exact Context.set_fits _ _ (Nat.le_refl _)

theorem update_bounded : updateHandler.toUpdateN.Bounded := by
  refine updateHandler.bounded (fun p listed => ?_) (fun x long sat _ => ?_)
  · simp only [updateHandler, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, show 0 + 4 ≤ 272 by decide⟩
  · have size : UInt64.ofNat (x.acct 0).data.size = 272 :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize 272 rfl
    have has : ∀ n : Nat, n ≤ 28 → n ≤ x.ix.size := fun n h => Nat.le_trans h long
    unfold updateHandler
    dsimp only
    refine bind_bounded _ _ x ⟨trivial, Context.fits_q.owner size (by decide)⟩ fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x (has 2 (by decide)) fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x (Context.fits_q.allowedCount size (by decide)) fun _ _ => ?_
    refine bind_bounded _ _ x (Context.fits_q.unused1 size (by decide)) fun _ _ => ?_
    refine bind_bounded _ _ x (Context.fits_q.unused2 size (by decide)) fun _ _ => ?_
    exact bind_bounded _ _ x (Context.fits_q.unused3 size (by decide)) fun _ _ => trivial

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

theorem paused_le (d : Audit.Update) : byteArrayRead d.ix 1 = d.paused := rfl

theorem update_both (d : Audit.Update) (ok : d.ok) :
    d.Allowed ∧ d.Effect ∧ d.context.OnlyDataChanges ∧ d.OnlyChanges [d.context.key] ∧ d.calls = [] := by
  have met := d.met (fun _ => updateHandler) table update_row update_safe update_bounded ok (by decide) unique
  have long := long_of_ok d (fun _ => updateHandler) table update_row update_safe update_bounded ok (by decide) unique
  obtain ⟨count, distinct, specs, v, new, read, computed⟩ := met
  obtain ⟨accept, rfl⟩ := (update_read _ v).mp read
  have same := (computed_iff _ _).mp computed
  subst same
  obtain ⟨own, paused, half, low, fill, fits⟩ := accept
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
  have size : (d.c.acctOrEmpty (d.key 0)).data.size = 272 := record.2.2.1
  refine ⟨⟨count, distinct, long, writes, record, signs, own.symm, paused, half, low, fill, fits⟩, ?_, only, others, ?_⟩
  · have bytes : d.context.new.data = applyWordsBytes d.context.old.data
        (updateHandler.fields 0 (seenOf d.inputs) d.c.slot (seenOf d.inputs)).words := by
      exact (congrArg ChainAcct.data data).trans (afterWrites_data _ _)
    unfold Audit.Update.Effect
    dsimp only
    rw [bytes]
    have offsets : ∀ w ∈ (updateHandler.fields 0 (seenOf d.inputs) d.c.slot (seenOf d.inputs)).words,
        176 ≤ w.1.toNat := by
      intro w member
      have : w.1 ∈ ([176, 184, 192, 200] : List UInt64) := List.mem_map_of_mem (f := Prod.fst) member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with h | h | h | h <;> rw [h] <;> decide
    refine ⟨?_, ?_, fun i small => ?_⟩
    · exact TypedRecord.read32_miss _ _ _ fun w member => Or.inr (by have := offsets w member; omega)
    · show Context.readBytes (applyWordsBytes (d.c.acctOrEmpty (d.key 0)).data _) = _
      change Context.readBytes (applyWordsBytes (d.c.acctOrEmpty (d.key 0)).data
        (Context.set [.halfSpreadBps (byteArrayReadU64 d.ix 4), .impactBps (byteArrayReadU64 d.ix 12),
          .maxFillQty (byteArrayReadU64 d.ix 20), .word25 (byteArrayRead d.ix 1)
            (view (d.c.acctOrEmpty (d.key 0)).data).allowedCount (view (d.c.acctOrEmpty (d.key 0)).data).unused1
            (view (d.c.acctOrEmpty (d.key 0)).data).unused2
            (view (d.c.acctOrEmpty (d.key 0)).data).unused3]).words) = _
      rw [Context.readBytes_set _ _ (by rw [size]; decide)]
      rfl
    · exact TypedRecord.read64_miss _ _ _ fun w member => Or.inr (by have := offsets w member; omega)
  · exact silent

theorem update_works (d : Audit.Update) (al : d.Allowed) : d.ok := by
  obtain ⟨count, distinct, long, writes, record, signs, own, paused, half, low, fill, fits⟩ := al
  refine d.meets (fun _ => updateHandler) table update_row update_safe update_bounded (fun _ _ _ => rfl)
    (fun _ m => nomatch m) long ?_ (by decide) unique
  have accept : Acceptable d.inputs := ⟨own.symm, paused, half, low, fill, fits⟩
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
    List.replicate 96 0⟩⟩, false⟩

def ownerAcct : ChainAcct := ⟨ownerKey, Pubkey.zero, 1, ByteArray.empty, false⟩

/-- Spread 10 bps, impact 0, fill limit 100, not paused. -/
def updateIx : ByteArray :=
  ⟨#[1, 0, 0, 0] ++ (u64ToLeBytes 10).toArray ++ (u64ToLeBytes 0).toArray ++ (u64ToLeBytes 100).toArray⟩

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

theorem works : Audit.UpdateWorks :=
  ⟨attempt, update_works attempt (by
    unfold Audit.Update.Allowed Attempt.Distinct IsContext IsRecord
    refine ⟨rfl, by decide +kernel, by decide +kernel, rfl, ⟨by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩, .head _, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩)⟩

theorem updateLeavesQuotable : Audit.UpdateLeavesQuotable := by
  intro d ok
  obtain ⟨allowed, effect, -⟩ := update_both d ok
  obtain ⟨-, -, -, -, -, -, -, -, half, -, fill, fits⟩ := allowed
  dsimp only
  rw [effect.2.1]
  exact ⟨fill, half, fits, rfl⟩

end Percolator.PropAmm.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.PropAmm.Proofs."

