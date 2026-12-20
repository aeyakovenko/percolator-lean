import Percolator.Core.SimpleOps

/-! Permissionless wind-down over the account database. No signature is needed. -/
namespace Percolator.Verify.WindDown
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler HandlerContract Core.Impl Query

def scope (pid k : Pubkey) : Scope := ⟨pid, [⟨k, true⟩], []⟩

private theorem age (now last limit : UInt64) :
    ((if now ≥ last then now - last else 0) > limit) ↔ last.toNat + limit.toNat < now.toNat := by
  rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]
  split
  · rw [UInt64.toNat_sub_of_le _ _ ‹_›]
    omega
  · change limit.toNat < 0 ↔ _
    have h := mt UInt64.le_iff_toNat_le.mpr (show ¬last ≤ now from ‹¬now ≥ last›)
    omega

theorem allowed (x : Inputs (Fin 1)) (slot : UInt64) (fs : Contract.Words) :
    startWindDownHandler.toUpdate.eval x slot = .ok fs ↔
      1 ≤ x.ix.size ∧ x.writable 0 = true ∧ (x.acct 0).owner = x.pid ∧
      UInt64.ofNat (x.acct 0).data.size = Market.size ∧
      (Market.readBytes (x.acct 0).data).magic = MAGIC_MARKET ∧
      (Market.readBytes (x.acct 0).data).status = STATUS_ACTIVE ∧
      (Market.readBytes (x.acct 0).data).lastOracleSlot.toNat +
        (Market.readBytes (x.acct 0).data).maxStaleness.toNat < slot.toNat ∧
      fs = [(Market.magicOff,
        (byteArrayReadU64 (x.acct 0).data 0 &&& ~~~((0xFF : UInt64) <<< (Market.statusOff * 8))) |||
          (STATUS_WINDDOWN.toUInt64 <<< (Market.statusOff * 8)))] := by
  rw [Query.Update.eval_ok]
  simp only [VerifiedHandler.toUpdate, guardedRead_eval_ok_iff, startWindDownHandler,
    List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  constructor
  · rintro ⟨hIx, ⟨w0, last, limit⟩, ⟨⟨hSat, _⟩, hRead⟩, w0', hComp, rfl⟩
    svm_query_ok [Scalar.eval_ok_require] at hRead hComp
    obtain ⟨_, hSz, hSt, hTup⟩ := hRead
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hTup
    obtain ⟨hAge, hw0'⟩ := hComp
    subst hw0'
    exact ⟨hIx, hSat.writable rfl, hSat.owner, hSz, hSat.tag 0 MAGIC_MARKET rfl, hSt,
      (age slot _ _).mp hAge, rfl⟩
  · rintro ⟨hIx, hWr, hOwn, hSz, hMag, hSt, hAge, rfl⟩
    refine ⟨hIx, (byteArrayReadU64 (x.acct 0).data 0,
      byteArrayReadU64 (x.acct 0).data Market.lastOracleSlotOff.toNat,
      byteArrayReadU64 (x.acct 0).data Market.maxStalenessOff.toNat), ⟨⟨?_, fun _ => trivial⟩, ?_⟩, _, ?_, rfl⟩
    · exact
        { writable := fun _ => hWr
          signer   := fun h => by cases h
          owner    := hOwn
          minSize  := fun _ => by
            rw [hSz]
            exact UInt64.le_refl _
          magic    := fun _ _ h => by cases h
          tag      := fun off exp h => by
            simp only [marketSpec, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact hMag }
    · svm_query_ok [Market.magicOff]
      exact ⟨trivial, hSz, hSt, rfl⟩
    · svm_query_ok [Scalar.eval_ok_require]
      exact (age slot _ _).mpr hAge

theorem bounded : startWindDownHandler.toUpdate.Bounded :=
  startWindDownHandler.bounded
    (fun p hp => by
      simp only [startWindDownHandler, List.mem_singleton] at hp
      subst hp
      decide)
    (fun x _ hSat _ => by
      have hM := hSat (0, marketSpec) (by simp [startWindDownHandler])
      have hFit (off : UInt64) (w : Nat) (hw : 0 < w) (h : off.toNat + w ≤ Market.size.toNat) :
          Query.Fits x 0 off w := hM.fits hw h
      simp only [startWindDownHandler]
      refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨hFit Market.statusOff 1 (by decide) (by decide),
        fun _ _ => ⟨trivial, fun _ _ => ⟨hFit Market.magicOff 8 (by decide) (by decide),
          fun _ _ => ⟨hFit Market.lastOracleSlotOff 8 (by decide) (by decide),
            fun _ _ => ⟨hFit Market.maxStalenessOff 8 (by decide) (by decide), fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩)

theorem layout : startWindDownHandler.toUpdate.Safe :=
  startWindDownHandler.safe (specT := marketSpec) (by simp [startWindDownHandler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [startWindDownHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_singleton] at hf
      rw [hf]
      dsimp only [marketSpec]
      decide)

abbrev args (c : Chain) (pid k : Pubkey) (ix : ByteArray) :=
  inputs c (scope pid k).metas [] ix pid (fun _ : Fin 1 => ⟨0, Nat.one_pos⟩)

abbrev contract (c : Chain) (pid k : Pubkey) (ix : ByteArray) :=
  startWindDownHandler.model (args c pid k ix) c.slot

abbrev enabled (c : Chain) (pid k : Pubkey) (ix : ByteArray) :=
  (contract c pid k ix).Enabled (fun _ _ => False) (scope pid k) c.acctOrEmpty

variable {c : Chain} {pid k : Pubkey} {a : ChainAcct}

theorem permissionless (ix : ByteArray) (hIx : 0 < ix.size)
    (ha : c.accts k = some a) (owner : a.owner = pid)
    (size : a.data.size = Market.size.toNat) (magic : (Market.readBytes a.data).magic = MAGIC_MARKET)
    (active : (Market.readBytes a.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes a.data).lastOracleSlot.toNat + (Market.readBytes a.data).maxStaleness.toNat <
      c.slot.toNat) :
    enabled c pid k ix := by
  have lookup : c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, ha]
  have run : startWindDownHandler.toUpdate.eval (args c pid k ix) c.slot = .ok _ :=
    (allowed ..).mpr ⟨hIx, by simp [args, inputs, scope, metaIsWritable], by
      change (c.acctOrEmpty k).owner = pid ∧ _
      simp only [args, inputs, scope, List.getElem_cons_zero, lookup, owner, size, UInt64.ofNat_toNat,
        magic, active, stale]
      exact ⟨trivial, trivial, trivial, trivial, trivial, rfl⟩⟩
  exact (startWindDownHandler.toUpdate.enabled layout _ _).mpr ⟨_, run⟩

end Percolator.Verify.WindDown
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.WindDown."
