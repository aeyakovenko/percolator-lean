import LeanSVM.Verify.HandlerCloses
import Percolator.Incentives.Proofs.CloseCheckpoint

/-!
# Percolator.Incentives.Proofs.CloseCheckpointWorks

The audit's promises of op 6.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite
open ConstructiveChainAuto TxForward

theorem checkpoint_works (d : CloseCheckpoint) (allowed : CheckpointAllowed d) : d.ok := by
  obtain ⟨distinct, three, two, signed, writableO, writableK, cfgRecord, chkRecord, cfgIs, ownerIs, fits64, late,
    may, room⟩ := allowed
  obtain ⟨cfgNe, _, chkNe⟩ := keys_of_distinct d three distinct
  have count : CloseChk.count ≤ d.metas.length := d.enough
  have unique : ((d.metas.take CloseChk.count).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq three)]
    exact distinct
  let x := trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex CloseChk.count count) CloseChk.count
  have saw : Saw x d.c d.metas d.sg d.ix d.pid := by
    have s := Saw.of_inputs (c := d.c) (sg := d.sg) (ix := d.ix) (pid := d.pid) count
    exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  have key := d.key_eq saw
  have chkData : x.acct CloseChk.chk = d.chk.old := by
    rw [saw.acct, ← key]
    rfl
  have cfgData : x.acct CloseChk.cfg = d.cfg.old := by
    rw [saw.acct, ← key]
    rfl
  obtain ⟨chkLamports, chkOwner, chkSize, chkTag⟩ := chkRecord
  obtain ⟨cfgLamports, cfgOwner, cfgSize, cfgTag⟩ := cfgRecord
  have chkSize' : d.chk.old.data.size = 160 := chkSize
  have cfgSize' : d.cfg.old.data.size = 208 := cfgSize
  have sat : ∀ p ∈ (closeCheckpointBase d.c.slot).specs, p.2.Sat x p.1 := by
    intro p listed
    simp only [closeCheckpointBase, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · refine ⟨fun _ => ?_, fun _ => ?_, trivial, fun h => absurd h (by decide), (fun _ _ h => (by cases h)),
        (fun _ _ h => (by cases h)), fun h => (by cases h), fun _ h => (by cases h)⟩
      · rw [saw.writable, ← key]
        exact writableO
      · rw [saw.signer, ← key]
        exact decide_eq_true signed
    · refine ⟨fun _ => ?_, fun h => (by cases h), ?_, fun _ => ?_, (fun _ _ h => (by cases h)), fun off v h => ?_,
        fun _ => ?_, fun n h => ?_⟩
      · rw [saw.writable, ← key]
        exact writableK
      · change (x.acct CloseChk.chk).owner = x.pid
        rw [chkData, saw.program]
        exact chkOwner
      · change (160 : UInt64) ≤ UInt64.ofNat (x.acct CloseChk.chk).data.size
        rw [chkData, chkSize']
        decide
      · cases h
        change byteArrayReadU32 (x.acct CloseChk.chk).data 0 = ReceiptCheckpoint.marker
        rw [chkData]
        exact chkTag
      · change (x.acct CloseChk.chk).lamports ≠ 0
        rw [chkData]
        exact chkLamports
      · cases h
        change UInt64.ofNat (x.acct CloseChk.chk).data.size = 160
        rw [chkData, chkSize']
        rfl
    · refine ⟨fun h => (by cases h), fun h => (by cases h), ?_, fun _ => ?_, (fun _ _ h => (by cases h)),
        fun off v h => ?_, fun _ => ?_, fun n h => ?_⟩
      · change (x.acct CloseChk.cfg).owner = x.pid
        rw [cfgData, saw.program]
        exact cfgOwner
      · change (208 : UInt64) ≤ UInt64.ofNat (x.acct CloseChk.cfg).data.size
        rw [cfgData, cfgSize']
        decide
      · cases h
        change byteArrayReadU32 (x.acct CloseChk.cfg).data 0 = IncentiveConfig.marker
        rw [cfgData]
        exact cfgTag
      · change (x.acct CloseChk.cfg).lamports ≠ 0
        rw [cfgData]
        exact cfgLamports
      · cases h
        change UInt64.ofNat (x.acct CloseChk.cfg).data.size = 208
        rw [cfgData, cfgSize']
        rfl
  let v : ChkView := ⟨d.cfg.before.genesisSlot, d.cfg.before.epochLenSlots, d.chk.before.lastEpoch⟩
  have read : (closeCheckpointBase d.c.slot).read.eval x = .ok v := by
    simp only [closeCheckpointBase, query_bind, query_pure]
    have len : UInt64.ofNat x.ix.size = 2 := by
      rw [saw.data, two]
      rfl
    have s1 : (decide (byteArrayReadPubkey (x.acct CloseChk.chk).data 8 = x.key CloseChk.cfg)) = true := by
      refine decide_eq_true ?_
      rw [chkData, ← key]
      exact cfgIs
    have s2 : (decide (byteArrayReadPubkey (x.acct CloseChk.chk).data 104 = x.key CloseChk.owner)) = true := by
      refine decide_eq_true ?_
      rw [chkData, ← key]
      exact ownerIs
    have b3 : (byteArrayRead (x.acct CloseChk.chk).data 4 == 1 || byteArrayReadU64 (x.acct CloseChk.chk).data 152
        == 0 ||
        byteArrayRead x.ix 1 == 1) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq]
      rw [chkData, saw.data]
      exact or_assoc.mpr may
    have genesis : byteArrayReadU64 (x.acct CloseChk.cfg).data 136 = v.genesis := by
      rw [cfgData]
      rfl
    have length : byteArrayReadU64 (x.acct CloseChk.cfg).data 128 = v.len := by
      rw [cfgData]
      rfl
    have epoch : byteArrayReadU64 (x.acct CloseChk.chk).data 136 = v.epoch := by
      rw [chkData]
      rfl
    refine ⟨2, congrArg Except.ok len, (), rfl, true, congrArg Except.ok s1, (), rfl, true, congrArg Except.ok s2, (),
      rfl, _, rfl, _, rfl, _, rfl, (), ?_, _, congrArg Except.ok genesis, _, congrArg Except.ok length, _,
      congrArg Except.ok epoch, rfl⟩
    exact congrArg (fun c : Bool => (if c then Except.ok () else Except.error unclaimed : Except UInt64 Unit)) b3
  have computed : ((closeCheckpointBase d.c.slot).compute v d.c.slot).eval = .ok () :=
    (open_iff v d.c.slot).mpr ⟨fits64, late⟩
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handler.entry closeCheckpointBase getClockSlot 1, isOffCurve := fun _ => False,
      isProgPda := fun _ => False, userSigns := fun _ => True, pdaSigns := fun _ => True }
  have works := Handler.works closeCheckpointBase (checkpoint_safe d.c.slot) (checkpoint_bounded d.c.slot)
    (dupErr := 1) dep
    (ms := d.metas) (sg := d.sg) (ix := d.ix) (cpi := d.cpi) (linked := d.linked) (returns := d.returns)
    d.policy d.unlinked rfl (fun k _ => Or.inl ⟨trivial, fun h => h⟩) d.fits count unique
    (show UInt64.toNat 2 ≤ d.ix.size by rw [two]; decide) sat
    (fun p listed => (List.not_mem_nil listed).elim) read computed (fun s at_ => ⟨s, rfl, at_.synced.1.endAccepted⟩)
  obtain ⟨_, _, _, post, atCall, after, _, run, rfl, _, agree, _, calls, accepted⟩ := works
  cases after
  obtain ⟨a, get⟩ : ∃ a, d.c.accts (d.key CloseChk.chk) = some a := by
    obtain ⟨a, get, _⟩ := saw.account (sat _ (List.Mem.tail _ (List.Mem.head _))) rfl
    exact ⟨a, by rw [key]; exact get⟩
  have old : d.chk.old = a := by
    change d.c.acctOrEmpty (d.key CloseChk.chk) = a
    simp only [Chain.acctOrEmpty, get]
  have written := atCall.wrote.written (d.key CloseChk.chk, []) (List.mem_ofFn.mpr ⟨0, by
    rw [key]
    rfl⟩) a get
  have chk_ : (commitIx d.c d.metas d.sg post).acctOrEmpty (d.key CloseChk.chk) = d.chk.old := by
    rw [old]
    unfold Chain.acctOrEmpty
    rw [agree, written]
    rfl
  have owner_ : (commitIx d.c d.metas d.sg post).acctOrEmpty (d.key CloseChk.owner) = d.owner.old := by
    unfold Chain.acctOrEmpty
    rw [agree]
    refine atCall.wrote.others _ fun member => chkNe ?_
    obtain ⟨p, listed, eq_⟩ := List.mem_map.mp member
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp listed
    exact (key _).trans eq_
  obtain ⟨post', run', -, accepted', -⟩ := Handler.works_closes (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix)
    (pid := d.pid) closeCheckpointBase 0 CloseChk.owner (checkpoint_safe d.c.slot) (checkpoint_bounded d.c.slot)
    ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ ⟨_, List.Mem.head _, rfl, rfl⟩ (by
      change (1 : Fin 3) ≠ 2
      decide) (dupErr := 1) d.fits d.policy d.unlinked run count (.inl ⟨calls.trans atCall.calls, accepted⟩) (by
      intro y
      change ((commitIx d.c d.metas d.sg post).acctOrEmpty (d.key CloseChk.owner)).lamports.toNat +
        ((commitIx d.c d.metas d.sg post).acctOrEmpty (d.key CloseChk.chk)).lamports.toNat < 2 ^ 64
      rw [owner_, chk_]
      exact room) (show 3 < 2 ^ 64 by decide)
  refine ⟨post', ?_, accepted'⟩
  have handler : entry ACC_MEM_LO d.start = closeCheckpointEntry ACC_MEM_LO d.start := by
    have member : (byteArrayRead d.ix 0, closeCheckpointEntry) ∈ rows := by
      rw [d.opcode.2]
      simp [rows]
    exact Handler.dispatchRows_run d.fits d.opcode.1 member
  have counted : closeCheckpointEntry ACC_MEM_LO d.start =
      Handler.entry closeCheckpoint getClockSlot 1 ACC_MEM_LO d.start := by
    rw [checkpointEntry_eq, CheckedDispatch.exactly_run (st := d.start) d.fits rfl (show 3 < 2 ^ 64 by decide),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [handler, counted]
  exact run'

theorem closeCheckpoint_onlyIf : ∀ d : CloseCheckpoint, d.ok → d.Allowed := fun d h => (checkpoint_both d h).1

theorem closeCheckpoint_works : ∀ d : CloseCheckpoint, d.Allowed → d.ok := fun d h => checkpoint_works d h

theorem closeCheckpoint_effect : CloseCheckpoint.Effect := fun d h => (checkpoint_both d h).2

theorem closeCheckpoint_whoCan : CloseCheckpoint.WhoCan := fun d => ⟨closeCheckpoint_onlyIf d, closeCheckpoint_works d⟩

#print axioms closeCheckpoint_whoCan
#print axioms closeCheckpoint_effect

end Percolator.Incentives
