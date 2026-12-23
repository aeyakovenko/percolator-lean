import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.PromiseCreate
import LeanSVM.Verify.TransactionHandlerCreate
import LeanSVM.Verify.TypedRecordLemmas
import Percolator.Incentives.Audit.AddFirst
import Percolator.Incentives.Proofs.Records
import Percolator.Incentives.Proofs.Shared

/-!
# Percolator.Incentives.Proofs.AddFirst

Not yet part of the deployed program: the Incentives module still runs the old handlers.

The handler of op 5 in the words of its audit: what it checks, reads, calculates and writes.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.DslMultiWrite

theorem addFirstCreate_eq :
    addFirstCreate = Handler.createEntry firstTarget addFirst Err.invalidAccountData := rfl

theorem first_safe (now : UInt64) : (addFirst now).toUpdateN.Safe := by
  refine (addFirst now).safe (tSpecs := fun _ => buildingSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  intro f hf
  change f ∈ (_ :: (IncentiveConfig.set _).words) at hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact show 0 + 8 ≤ 208 by decide
  · exact IncentiveConfig.set_inside _ f hf

/-- What the address of a target is made of. -/
def targetSeeds (cfg key : Pubkey) : List UInt8 :=
  u32ToLeBytes seedTarget ++ pubkeyToBytes cfg ++ pubkeyToBytes key

theorem first_accepted_iff (x : Query.Inputs (Fin FirstAcc.count)) : firstTarget.address.matchesPda x = true ↔
    AtCanonical (targetSeeds (x.key FirstAcc.cfg) (x.key FirstAcc.rewarded)) x.pid (x.key FirstAcc.target) := by
  have bytes : firstTarget.address.flatBytes x = targetSeeds (x.key FirstAcc.cfg) (x.key FirstAcc.rewarded) := by
    rw [targetSeeds, List.append_assoc]
    rfl
  constructor
  · intro ok
    rw [PdaCheck.matchesPda_iff] at ok
    unfold PdaSeeds.canonical at ok
    rw [bytes] at ok
    exact ⟨_, ok⟩
  · rintro ⟨bump, found⟩
    rw [PdaCheck.matchesPda_iff]
    unfold PdaSeeds.canonical
    rw [bytes]
    have same : firstTarget.address.bump x = bump := by
      unfold PdaCheck.bump PdaSeeds.canonical
      rw [bytes]
      exact congrArg (fun r : Option (List UInt8 × UInt8) => (r.map Prod.snd).getD 0) found
    rw [same]
    exact found

def firstView (d : AddFirst) : FirstView :=
  let c := d.cfg.before
  ⟨c.initEpochMint, c.maxTargets, c.targetCount, c.weightReserve, d.kind, d.last, d.weight,
    byteArrayReadPubkey d.ix 2, d.cfg.key, d.rewarded.key, d.payer.key⟩

/-- What the calculation of op 5 gives. -/
def firstOut (d : AddFirst) : FirstOut :=
  ⟨d.cfg.before.targetCount + 1, d.cfg.before.weightReserve + d.weight,
    if d.last == 1 then 0x147434E49 else 0x142434E49, if d.last == 1 then d.c.slot else 0⟩

theorem first_specs_iff (d : AddFirst) : (∀ p ∈ (addFirst d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
    (d.cfg.writable ∧ d.cfg.signed ∧ IsRecord d.cfg.old d.pid IncentiveConfig.size BUILDING) ∧ d.target.writable ∧
    (d.payer.writable ∧ d.payer.signed) := by
  spec_facts [addFirst, buildingSpec]
  exact Iff.rfl

theorem first_bounded (now : UInt64) : (addFirst now).toUpdateN.Bounded := by
  refine (addFirst now).bounded (fun p hp => ?_) (fun x long sat _ => ?_)
  · simp only [addFirst, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 208 by decide⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
  · have cfgSize : UInt64.ofNat (x.acct FirstAcc.cfg).data.size = 208 :=
      (sat _ (List.Mem.head _)).exactSize 208 rfl
    change 43 ≤ x.ix.size at long
    simp only [addFirst]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals first
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct FirstAcc.cfg).data.size).toNat
         rw [cfgSize]
         decide)
      | exact Nat.le_trans (show _ ≤ 43 by decide) long

theorem first_reads_iff (d : AddFirst) (v : FirstView) : (addFirst d.c.slot).read.eval d.inputs = .ok v ↔
    UInt64.ofNat d.ix.size = 43 ∧ firstView d = v := by
  have kind : (Query.argByteAt (ι := Fin FirstAcc.count) (l := 43) 1).eval d.inputs = .ok d.kind := rfl
  have last : (Query.argByteAt (ι := Fin FirstAcc.count) (l := 43) 42).eval d.inputs = .ok d.last := rfl
  have weight (h) : (Query.arg (ι := Fin FirstAcc.count) (l := 43) 34 h).eval d.inputs = .ok d.weight := rfl
  have program (h hL) : (argPubkey (ι := Fin FirstAcc.count) (l := 43) 2 h hL).eval d.inputs =
      .ok (byteArrayReadPubkey d.ix 2) := rfl
  simp only [addFirst]
  query_ok [IncentiveConfig.eval_q.initEpochMint, IncentiveConfig.eval_q.maxTargets,
    IncentiveConfig.eval_q.targetCount, IncentiveConfig.eval_q.weightReserve, readKey, kind, last, weight, program]
  exact Iff.rfl

private theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {c : β} :
    (x >>= f) = .ok c ↔ ∃ a, x = .ok a ∧ f a = .ok c := by
  cases x
  · exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
  · exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, e, h⟩ => by injection e with e; subst e; exact h⟩

private theorem mulDiv_eq_ok {a b k c : UInt64} : (Scalar.mulDiv a b k).eval = .ok c ↔
    k ≠ 0 ∧ a.toNat * b.toNat / k.toNat < 2 ^ 64 ∧ c = UInt64.ofNat (a.toNat * b.toNat / k.toNat) := by
  change (if k ≠ 0 ∧ a.toNat * b.toNat / k.toNat < 2 ^ 64
    then Except.ok (UInt64.ofNat (a.toNat * b.toNat / k.toNat)) else Except.error _) = .ok c ↔ _
  split
  · rename_i h
    simp [h.1, h.2, eq_comm]
  · rename_i h
    exact iff_of_false (fun e => by cases e) (fun p => h ⟨p.1, p.2.1⟩)

/-- What the handler's calculation asks. -/
theorem first_computed_iff (d : AddFirst) (out : FirstOut) :
    ((addFirst d.c.slot).compute (firstView d) d.c.slot).eval = .ok out ↔
    d.kind.toNat ≤ 2 ∧ 0 < d.weight.toNat ∧ d.weight.toNat ≤ FULL ∧
    0 < d.cfg.before.initEpochMint.toNat * d.weight.toNat / FULL ∧
    d.cfg.before.targetCount.toNat < d.cfg.before.maxTargets.toNat ∧
    d.cfg.before.weightReserve.toNat + d.weight.toNat ≤ FULL ∧ d.last.toNat ≤ 1 ∧ out = firstOut d := by
  have le (a b : UInt64) : a ≤ b ↔ a.toNat ≤ b.toNat := UInt64.le_iff_toNat_le
  have lt (a b : UInt64) : a < b ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt
  have byteLe (a b : UInt8) : a ≤ b ↔ a.toNat ≤ b.toNat := UInt8.le_iff_toNat_le
  have zero : (0 : UInt64).toNat = 0 := rfl
  have full : (10000 : UInt64).toNat = 10000 := rfl
  have two8 : (2 : UInt8).toNat = 2 := rfl
  have one : (1 : UInt8).toNat = 1 := rfl
  have max := d.cfg.before.maxTargets.toNat_lt
  have shareFits (part : d.weight.toNat ≤ 10000) :
      d.cfg.before.initEpochMint.toNat * d.weight.toNat / 10000 < 2 ^ 64 := by
    have := Nat.div_le_div_right (c := 10000) (Nat.mul_le_mul_left d.cfg.before.initEpochMint.toNat part)
    rw [Nat.mul_div_cancel _ (by decide : 0 < 10000)] at this
    exact Nat.lt_of_le_of_lt this d.cfg.before.initEpochMint.toNat_lt
  have share (part : d.weight.toNat ≤ 10000) (s : UInt64)
      (is : s = UInt64.ofNat (d.cfg.before.initEpochMint.toNat * d.weight.toNat / 10000)) :
      0 < s ↔ 0 < d.cfg.before.initEpochMint.toNat * d.weight.toNat / 10000 := by
    rw [lt, is, zero, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (shareFits part)]
  simp only [addFirst, Scalar.eval_bind, bind_eq_ok, Scalar.eval_ok_require]
  change (∃ _, decide (d.kind ≤ 2) = true ∧
    ∃ _, (decide (0 < d.weight) && decide (d.weight ≤ 10000)) = true ∧
    ∃ s, (Scalar.mulDiv d.cfg.before.initEpochMint d.weight 10000).eval = .ok s ∧
    ∃ _, decide (0 < s) = true ∧
    ∃ _, decide (d.cfg.before.targetCount < d.cfg.before.maxTargets) = true ∧
    ∃ count, (Scalar.add d.cfg.before.targetCount 1).eval = .ok count ∧
    ∃ reserve, (Scalar.add d.cfg.before.weightReserve d.weight).eval = .ok reserve ∧
    ∃ _, decide (reserve ≤ 10000) = true ∧
    ∃ _, decide (d.last ≤ 1) = true ∧
    Except.ok (FirstOut.mk count reserve (if d.last == 1 then 0x147434E49 else 0x142434E49)
      (if d.last == 1 then d.c.slot else 0)) = .ok out) ↔ _
  simp only [Bool.and_eq_true, decide_eq_true_eq, le, lt, byteLe, mulDiv_eq_ok, add_ok, zero, full, two8, one, FULL]
  constructor
  · rintro ⟨_, kind, _, ⟨some_, part⟩, s, ⟨-, -, is⟩, _, pos, _, room, count, ⟨-, rfl⟩, reserve, ⟨fits, rfl⟩, _,
      under, _, last, result⟩
    have sum : (d.cfg.before.weightReserve + d.weight).toNat = d.cfg.before.weightReserve.toNat + d.weight.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]
    have : 0 < s.toNat := pos
    have pos' := (share part s is).mp ((lt _ _).mpr this)
    rw [sum] at under
    refine ⟨kind, some_, part, pos', room, under, last, ?_⟩
    injection result with result
    exact result.symm
  · rintro ⟨kind, some_, part, pos, room, under, last, rfl⟩
    have countFits : d.cfg.before.targetCount.toNat + (1 : UInt64).toNat < 2 ^ 64 := by
      have : (1 : UInt64).toNat = 1 := rfl
      omega
    have resFits : d.cfg.before.weightReserve.toNat + d.weight.toNat < 2 ^ 64 := by
      have : FULL = 10000 := rfl
      omega
    have sum : (d.cfg.before.weightReserve + d.weight).toNat = d.cfg.before.weightReserve.toNat + d.weight.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt resFits]
    refine ⟨(), kind, (), ⟨some_, part⟩, _, ⟨by decide, shareFits part, rfl⟩, (), ?_, (), room, _,
      ⟨countFits, rfl⟩, _, ⟨resFits, rfl⟩, (), ?_, (), last, rfl⟩
    · exact (lt _ _).mp ((share part _ rfl).mpr pos)
    · rw [sum]
      exact under

/-- Writing the first word of a config: the fields that share it are read from the word. -/
theorem config_head (data : ByteArray) (w : UInt64) (long : 208 ≤ data.size) :
    IncentiveConfig.readBytes (TypedRecord.store data 0 w) =
      { IncentiveConfig.readBytes data with
        version := (w >>> 32).toUInt8, pad := (w >>> 40).toUInt8, reservedHead := (w >>> 48).toUInt16 } := by
  have version := TypedRecord.read8_in data 0 4 w ⟨by omega, by omega, by omega⟩
  have pad := TypedRecord.read8_in data 0 5 w ⟨by omega, by omega, by omega⟩
  have rest := TypedRecord.read16_in data 0 6 w ⟨by omega, by omega, by omega⟩
  have far64 (j : Nat) (h : 8 ≤ j) := TypedRecord.read64_out data 0 j w (.inr h)
  have farKey (j : Nat) (h : 8 ≤ j) := TypedRecord.readPubkey_out data 0 j w (.inr h)
  simp (disch := decide) only [IncentiveConfig.readBytes, far64, farKey]
  simp only [IncentiveConfig.versionOff, IncentiveConfig.padOff, IncentiveConfig.reservedHeadOff, UInt64.reduceToNat,
    version, pad, rest]
  rfl

end Percolator.Incentives
