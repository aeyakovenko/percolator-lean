import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.PromiseCreate
import LeanSVM.Verify.TransactionHandlerCreate
import Percolator.Incentives.Audit.OpenCheckpoint
import Percolator.Incentives.Proofs.Records

/-!
# Percolator.Incentives.Proofs.OpenCheckpoint

Not yet part of the deployed program: the Incentives module still runs the old handlers.

The handler of op 13 in the words of its audit: what it checks, and the address it checks.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery

theorem openCheckpointCreate_eq :
    openCheckpointCreate = Handler.createEntry newCheckpoint openCheckpoint Err.invalidAccountData := rfl

theorem open_safe (now : UInt64) : (openCheckpoint now).toUpdateN.Safe := by
  refine (openCheckpoint now).safe (tSpecs := nofun) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun _ _ _ _ _ _ _ _ _ i => i.elim0)

/-- What the address of a checkpoint is made of. -/
def checkpointSeeds (cfg receipt : Pubkey) : List UInt8 :=
  u32ToLeBytes seedCheckpoint ++ pubkeyToBytes cfg ++ pubkeyToBytes receipt

theorem open_accepted_iff (x : Query.Inputs (Fin OpenChkAcc.count)) : newCheckpoint.address.matchesPda x = true ↔
    AtCanonical (checkpointSeeds (x.key OpenChkAcc.cfg) (x.key OpenChkAcc.receipt)) x.pid (x.key OpenChkAcc.chk) := by
  have bytes : newCheckpoint.address.flatBytes x =
      checkpointSeeds (x.key OpenChkAcc.cfg) (x.key OpenChkAcc.receipt) := by
    rw [checkpointSeeds, List.append_assoc]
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
    have same : newCheckpoint.address.bump x = bump := by
      unfold PdaCheck.bump PdaSeeds.canonical
      rw [bytes]
      exact congrArg (fun r : Option (List UInt8 × UInt8) => (r.map Prod.snd).getD 0) found
    rw [same]
    exact found

def openView (d : OpenCheckpoint) : OpenChkView := ⟨d.cfg.key, d.target.key, d.receipt.key, d.owner.key⟩

/-- The check of the receipt account only asks for its length. -/
theorem receipt_sat_iff {ι : Type} (x : Query.Inputs ι) (i : ι) (small : (x.acct i).data.size < 2 ^ 64) :
    AccountSpec.Sat x i { minSize := 136 } ↔ 136 ≤ (x.acct i).data.size := by
  have least : 136 ≤ UInt64.ofNat (x.acct i).data.size ↔ 136 ≤ (x.acct i).data.size := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
    exact Iff.rfl
  constructor
  · intro sat
    exact least.mp (sat.minSize (show (136 : UInt64) > 0 by decide))
  · intro long
    exact {
      writable := nofun
      signer := nofun
      owner := trivial
      minSize := fun _ => least.mpr long
      magic := nofun
      tag := nofun
      lamports := nofun
      exactSize := nofun }

theorem receipt_small (d : OpenCheckpoint) : d.receipt.old.data.size < 2 ^ 64 := by
  have := d.fits.2.1 (d.metas[OpenChkAcc.receipt.val]'(Nat.lt_of_lt_of_le (by decide) d.enough))
    (List.getElem_mem _)
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this

theorem open_specs_iff (d : OpenCheckpoint) : (∀ p ∈ (openCheckpoint d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
    IsRecord d.cfg.old d.pid IncentiveConfig.size IncentiveConfig.marker ∧
    IsRecord d.target.old d.pid IncentiveTarget.size IncentiveTarget.marker ∧ d.chk.writable ∧
    136 ≤ d.receipt.old.data.size ∧ (d.owner.writable ∧ d.owner.signed) := by
  have long := receipt_sat_iff d.inputs OpenChkAcc.receipt (receipt_small d)
  spec_facts [openCheckpoint, IncentiveConfig.account, IncentiveConfig.accountOf, IncentiveTarget.account,
    IncentiveTarget.accountOf]
  rw [long]
  exact Iff.rfl

theorem open_bounded (now : UInt64) : (openCheckpoint now).toUpdateN.Bounded := by
  refine (openCheckpoint now).bounded (fun p hp => ?_) (fun x long sat _ => ?_)
  · simp only [openCheckpoint, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 208 by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ 168 by decide⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
  · have targetSize : UInt64.ofNat (x.acct OpenChkAcc.target).data.size = 168 :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize 168 rfl
    have receiptSize : 136 ≤ (UInt64.ofNat (x.acct OpenChkAcc.receipt).data.size).toNat :=
      (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))).minSize
        (show (136 : UInt64) > 0 by decide)
    change 1 ≤ x.ix.size at long
    simp only [openCheckpoint, receiptFits]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals first
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct OpenChkAcc.target).data.size).toNat
         rw [targetSize]
         decide)
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct OpenChkAcc.receipt).data.size).toNat
         exact Nat.le_trans (by decide) receiptSize)
      | exact Nat.le_trans (show _ ≤ 1 by decide) long

theorem open_reads_iff (d : OpenCheckpoint) (v : OpenChkView) :
    (openCheckpoint d.c.slot).read.eval d.inputs = .ok v ↔
    UInt64.ofNat d.ix.size = 1 ∧ d.target.before.cfg = d.cfg.key ∧ d.target.before.targetKind.toNat ≤ 2 ∧
    d.receipt.old.owner = d.target.before.receiptProgram ∧ d.receipt.old.lamports ≠ 0 ∧
    d.receipt.old.data.size = (if d.target.before.targetKind = 0 then 152 else 136) ∧
    byteArrayReadU32 d.receipt.old.data 0 =
      (if d.target.before.targetKind = 0 then 0x524C5650 else 0x52534E49) ∧
    (receiptOf d.target.before.targetKind d.receipt.old.data).target = d.target.before.targetKey ∧
    d.owner.key = (receiptOf d.target.before.targetKind d.receipt.old.data).owner ∧ openView d = v := by
  have small := receipt_small d
  have kindLe : d.target.before.targetKind ≤ 2 ↔ d.target.before.targetKind.toNat ≤ 2 := UInt8.le_iff_toNat_le
  have length (n : UInt64) : UInt64.ofNat d.receipt.old.data.size = n ↔ d.receipt.old.data.size = n.toNat := by
    rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  have sized : (size (l := 1) OpenChkAcc.receipt).eval d.inputs = .ok (UInt64.ofNat d.receipt.old.data.size) := rfl
  simp only [openCheckpoint, receiptFits]
  query_ok [IncentiveTarget.q.cfg, IncentiveTarget.q.receiptProgram, IncentiveTarget.q.targetKey,
    IncentiveTarget.eval_q.targetKind, readKey, sized]
  by_cases vault : d.target.before.targetKind = 0
  all_goals
    have vault' : ((IncentiveTarget.readBytes (d.inputs.acct OpenChkAcc.target).data).targetKind = 0) ↔
        d.target.before.targetKind = 0 := Iff.rfl
    simp only [vault', vault, ↓reduceIte, receiptOf, decide_eq_true_eq]
  · constructor
    · rintro ⟨len, ⟨cfg, _, owner, live, long, magic, target, signer⟩, out⟩
      exact ⟨len, cfg, by decide, owner, live, (length 152).mp long, magic, target, signer.symm, out⟩
    · rintro ⟨len, cfg, _, owner, live, long, magic, target, signer, out⟩
      refine ⟨len, ⟨cfg, ?_, owner, live, (length 152).mpr long, magic, target, signer.symm⟩, out⟩
      change d.target.before.targetKind ≤ 2
      rw [vault]
      decide
  · constructor
    · rintro ⟨len, ⟨cfg, kind, owner, live, long, magic, target, signer⟩, out⟩
      exact ⟨len, cfg, kindLe.mp kind, owner, live, (length 136).mp long, magic, target, signer.symm, out⟩
    · rintro ⟨len, cfg, kind, owner, live, long, magic, target, signer, out⟩
      exact ⟨len, ⟨cfg, kindLe.mpr kind, owner, live, (length 136).mpr long, magic, target, signer.symm⟩, out⟩

end Percolator.Incentives
