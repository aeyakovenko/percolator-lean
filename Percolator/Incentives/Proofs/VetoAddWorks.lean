import LeanSVM.Verify.HandlerCloses
import Percolator.Incentives.Proofs.VetoAdd

/-!
# Percolator.Incentives.Proofs.VetoAddWorks

Op 11: an allowed veto of an added target succeeds.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite
open ConstructiveChainAuto TxForward

theorem add_onlyIf (d : VetoAdd) (h : d.ok) : AddAllowed d := (add_facts d h).1

theorem add_works (d : VetoAdd) (allowed : AddAllowed d) : d.ok := by
  obtain ⟨distinct, four, one, wcfg, wtarget, wpayer, cfgRecord, targetRecord, govIs, propSize, lamports, magic,
    realm, vetoed, adds, ofCfg, ofKey, same, idle, payerIs, positive, started, early, part', some_, room⟩ := allowed
  have part : d.target.before.pendingWeight.toNat ≤ d.cfg.before.weightReserve.toNat := by
    rwa [reserved_eq early, idle_held _ idle] at part'
  have count : VetoAddAcc.count ≤ d.metas.length := d.enough
  have unique : ((d.metas.take VetoAddAcc.count).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq four)]
    exact distinct
  let x := trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex VetoAddAcc.count count) VetoAddAcc.count
  have saw : Saw x d.c d.metas d.sg d.ix d.pid := by
    have s := Saw.of_inputs (c := d.c) (sg := d.sg) (ix := d.ix) (pid := d.pid) count
    exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  have key := d.key_eq saw
  have cfgData : x.acct VetoAddAcc.cfg = d.cfg.old := by
    rw [saw.acct, ← key]
    rfl
  have propData : x.acct VetoAddAcc.prop = d.prop.old := by
    rw [saw.acct, ← key]
    rfl
  have targetData : x.acct VetoAddAcc.target = d.target.old := by
    rw [saw.acct, ← key]
    rfl
  obtain ⟨cfgLamports, cfgOwner, cfgSize, cfgTag⟩ := cfgRecord
  obtain ⟨targetLamports, targetOwner, targetSize, targetTag⟩ := targetRecord
  have cfgSize' : d.cfg.old.data.size = 208 := cfgSize
  have targetSize' : d.target.old.data.size = 168 := targetSize
  have sat : ∀ p ∈ (vetoAddBase d.c.slot).specs, p.2.Sat x p.1 := by
    intro p listed
    simp only [vetoAddBase, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl
    · refine ⟨fun _ => ?_, fun h => (by cases h), ?_, fun _ => ?_, (fun _ _ h => (by cases h)), fun off v h => ?_,
        fun _ => ?_, fun n h => ?_⟩
      · rw [saw.writable, ← key]
        exact wcfg
      · change (x.acct VetoAddAcc.cfg).owner = x.pid
        rw [cfgData, saw.program]
        exact cfgOwner
      · change (208 : UInt64) ≤ UInt64.ofNat (x.acct VetoAddAcc.cfg).data.size
        rw [cfgData, cfgSize']
        decide
      · cases h
        change byteArrayReadU32 (x.acct VetoAddAcc.cfg).data 0 = IncentiveConfig.marker
        rw [cfgData]
        exact cfgTag
      · change (x.acct VetoAddAcc.cfg).lamports ≠ 0
        rw [cfgData]
        exact cfgLamports
      · cases h
        change UInt64.ofNat (x.acct VetoAddAcc.cfg).data.size = 208
        rw [cfgData, cfgSize']
        rfl
    · refine ⟨fun h => (by cases h), fun h => (by cases h), trivial, fun _ => ?_, (fun _ _ h => (by cases h)),
        fun off v h => ?_, fun h => (by cases h), fun n h => ?_⟩
      · change (144 : UInt64) ≤ UInt64.ofNat (x.acct VetoAddAcc.prop).data.size
        rw [propData, propSize]
        decide
      · cases h
        change byteArrayReadU32 (x.acct VetoAddAcc.prop).data 0 = 0x50525647
        rw [propData]
        exact magic
      · cases h
        change UInt64.ofNat (x.acct VetoAddAcc.prop).data.size = 144
        rw [propData, propSize]
        rfl
    · refine ⟨fun _ => ?_, fun h => (by cases h), ?_, fun _ => ?_, (fun _ _ h => (by cases h)), fun off v h => ?_,
        fun _ => ?_, fun n h => ?_⟩
      · rw [saw.writable, ← key]
        exact wtarget
      · change (x.acct VetoAddAcc.target).owner = x.pid
        rw [targetData, saw.program]
        exact targetOwner
      · change (168 : UInt64) ≤ UInt64.ofNat (x.acct VetoAddAcc.target).data.size
        rw [targetData, targetSize']
        decide
      · cases h
        change byteArrayReadU32 (x.acct VetoAddAcc.target).data 0 = IncentiveTarget.marker
        rw [targetData]
        exact targetTag
      · change (x.acct VetoAddAcc.target).lamports ≠ 0
        rw [targetData]
        exact targetLamports
      · cases h
        change UInt64.ofNat (x.acct VetoAddAcc.target).data.size = 168
        rw [targetData, targetSize']
        rfl
    · refine ⟨fun _ => ?_, fun h => (by cases h), trivial, fun h => absurd h (by decide), (fun _ _ h => by cases h),
        (fun _ _ h => by cases h), fun h => (by cases h), fun _ h => (by cases h)⟩
      rw [saw.writable, ← key]
      exact wpayer
  let t := d.target.before
  let v : AddView := ⟨d.cfg.before.genesisSlot, d.cfg.before.epochLenSlots, t.pendingActivateEpoch,
    t.pendingWeight, d.cfg.before.weightReserve, d.cfg.before.targetCount⟩
  have ok {b : Bool} {e : UInt64} (h : b = true) :
      (check b e : Query (Fin VetoAddAcc.count) 1 Unit).eval x = .ok () :=
    congrArg (fun c : Bool => (if c then Except.ok () else Except.error e : Except UInt64 Unit)) h
  have apart (i j : Fin VetoAddAcc.count) (ne : i.val ≠ j.val) : d.key i ≠ d.key j := by
    have dd := distinct
    unfold Attempt.Distinct at dd
    intro e
    have il : i.val < (d.metas.map TxAccMeta.key).length := by
      rw [List.length_map, four]
      exact i.isLt
    have jl : j.val < (d.metas.map TxAccMeta.key).length := by
      rw [List.length_map, four]
      exact j.isLt
    refine ne ((List.Nodup.getElem_inj dd (hi := il) (hj := jl)).mp ?_)
    rw [List.getElem_map, List.getElem_map]
    exact e
  have read : (vetoAddBase d.c.slot).read.eval x = .ok v := by
    simp only [vetoAddBase, query_bind, query_pure]
    have len : UInt64.ofNat x.ix.size = 1 := by
      rw [saw.data, one]
      rfl
    have s1 : (decide ((x.acct VetoAddAcc.prop).owner = byteArrayReadPubkey (x.acct VetoAddAcc.cfg).data 40)) =
        true := by
      refine decide_eq_true ?_
      rw [cfgData, propData]
      exact govIs
    have s3 : (decide (byteArrayReadPubkey (x.acct VetoAddAcc.prop).data 8 =
        byteArrayReadPubkey (x.acct VetoAddAcc.cfg).data 72)) = true := by
      refine decide_eq_true ?_
      rw [cfgData, propData]
      exact realm
    have s6 : (decide (byteArrayReadPubkey (x.acct VetoAddAcc.target).data 8 = x.key VetoAddAcc.cfg)) = true := by
      refine decide_eq_true ?_
      rw [targetData, ← key]
      exact ofCfg
    have s9 : (decide (byteArrayReadPubkey (x.acct VetoAddAcc.target).data 136 = x.key VetoAddAcc.payer)) = true := by
      refine decide_eq_true ?_
      rw [targetData, ← key]
      exact payerIs.symm
    have sk : (decide (byteArrayReadPubkey (x.acct VetoAddAcc.prop).data 48 =
        byteArrayReadPubkey (x.acct VetoAddAcc.target).data 40)) = true := by
      refine decide_eq_true ?_
      rw [propData, targetData]
      exact ofKey.symm
    have live : ((x.acct VetoAddAcc.prop).lamports != 0) = true := by
      rw [propData]
      exact bne_iff_ne.mpr lamports
    have passed : (byteArrayRead (x.acct VetoAddAcc.prop).data 4 == 2) = true := by
      rw [propData]
      exact beq_iff_eq.mpr vetoed
    have kind : (byteArrayRead (x.acct VetoAddAcc.prop).data 5 == 0) = true := by
      rw [propData]
      exact beq_iff_eq.mpr adds
    have ids : (byteArrayReadU64 (x.acct VetoAddAcc.target).data 128 ==
        byteArrayReadU64 (x.acct VetoAddAcc.prop).data 40) = true := by
      rw [propData, targetData]
      exact beq_iff_eq.mpr same
    have still : (byteArrayReadU64 (x.acct VetoAddAcc.target).data 104 == 0) = true := by
      rw [targetData]
      exact beq_iff_eq.mpr idle
    have r1 : byteArrayReadU64 (x.acct VetoAddAcc.cfg).data 136 = v.genesis := by
      rw [cfgData]
      rfl
    have r2 : byteArrayReadU64 (x.acct VetoAddAcc.cfg).data 128 = v.len := by
      rw [cfgData]
      rfl
    have r3 : byteArrayReadU64 (x.acct VetoAddAcc.target).data 120 = v.activate := by
      rw [targetData]
      rfl
    have r4 : byteArrayReadU64 (x.acct VetoAddAcc.target).data 112 = v.pending := by
      rw [targetData]
      rfl
    have r5 : byteArrayReadU64 (x.acct VetoAddAcc.cfg).data 200 = v.reserve := by
      rw [cfgData]
      rfl
    have r6 : byteArrayReadU64 (x.acct VetoAddAcc.cfg).data 184 = v.count := by
      rw [cfgData]
      rfl
    exact ⟨1, congrArg Except.ok len, (), ok (show ((1 : UInt64) == 1) = true from rfl),
      true, congrArg Except.ok s1, (), ok rfl, _, rfl, (), ok live, true, congrArg Except.ok s3, (), ok rfl,
      _, rfl, (), ok passed, _, rfl, (), ok kind, true, congrArg Except.ok s6, (), ok rfl,
      true, congrArg Except.ok sk, (), ok rfl, _, rfl, _, rfl, (), ok ids, _, rfl, (), ok still, true, congrArg Except.ok s9, (), ok rfl,
      _, congrArg Except.ok r1, _, congrArg Except.ok r2, _, congrArg Except.ok r3, _, congrArg Except.ok r4,
      _, congrArg Except.ok r5, _, congrArg Except.ok r6, rfl⟩
  let new : UInt64 × UInt64 := (v.reserve - v.pending, v.count - 1)
  have computed : ((vetoAddBase d.c.slot).compute v d.c.slot).eval = .ok new := by
    simp only [vetoAddBase, Scalar.eval_ok_bind, Scalar.eval_ok_require]
    have le : v.genesis.toNat ≤ d.c.slot.toNat := started
    have diff : (d.c.slot - v.genesis).toNat = d.c.slot.toNat - v.genesis.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)
    have nonzero : v.len ≠ 0 := fun zero => by
      change 0 < v.len.toNat at positive
      rw [zero] at positive
      exact absurd positive (by decide)
    have small : (d.c.slot - v.genesis).toNat / v.len.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (UInt64.toNat_lt _)
    have one_ : (1 : UInt64).toNat ≤ v.count.toNat := some_
    refine ⟨d.c.slot - v.genesis, sub_ok.mpr ⟨le, rfl⟩,
      UInt64.ofNat ((d.c.slot - v.genesis).toNat / v.len.toNat), ?_, (), decide_eq_true ?_,
      _, sub_ok.mpr ⟨part, rfl⟩, _, sub_ok.mpr ⟨one_, rfl⟩, rfl⟩
    · change (if v.len ≠ 0 ∧ (d.c.slot - v.genesis).toNat * (1 : UInt64).toNat / v.len.toNat < 2 ^ 64
        then Except.ok (UInt64.ofNat ((d.c.slot - v.genesis).toNat * (1 : UInt64).toNat / v.len.toNat))
        else Except.error _) = .ok _
      rw [show (1 : UInt64).toNat = 1 from rfl, Nat.mul_one]
      exact ite_eq_left ⟨nonzero, small⟩
    · rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small, diff]
      exact early
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handler.entry vetoAddBase getClockSlot 1, isOffCurve := fun _ => False,
      isProgPda := fun _ => False, userSigns := fun _ => True, pdaSigns := fun _ => True }
  have works := Handler.works vetoAddBase (add_safe d.c.slot) (add_bounded d.c.slot) (dupErr := 1) dep
    (ms := d.metas) (sg := d.sg) (ix := d.ix) (cpi := d.cpi) (linked := d.linked) (returns := d.returns)
    d.policy d.unlinked rfl (fun k _ => Or.inl ⟨trivial, fun h => h⟩) d.fits count unique
    (show UInt64.toNat 1 ≤ d.ix.size by rw [one]; decide) sat
    (fun p listed => by
      simp only [vetoAddBase, List.mem_cons, List.not_mem_nil, or_false] at listed
      subst listed
      have ne := apart VetoAddAcc.cfg VetoAddAcc.target (show 0 ≠ 2 by decide)
      rwa [key, key] at ne) read computed (fun s at_ => ⟨s, rfl, at_.synced.1.endAccepted⟩)
  obtain ⟨before, done, c', post, atCall, after, _, run, rfl, _, agree, _, calls, accepted⟩ := works
  cases after
  obtain ⟨a', get2⟩ : ∃ a, d.c.accts (d.key VetoAddAcc.target) = some a := by
    obtain ⟨a, get, _⟩ := saw.account (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl
    exact ⟨a, by rw [key]; exact get⟩
  have old2 : d.target.old = a' := by
    change d.c.acctOrEmpty (d.key VetoAddAcc.target) = a'
    simp only [Chain.acctOrEmpty, get2]
  have written := atCall.wrote.written (d.key VetoAddAcc.target, []) (List.mem_ofFn.mpr ⟨1, by
    rw [key]
    rfl⟩) a' get2
  have target_ : (commitIx d.c d.metas d.sg post).acctOrEmpty (d.key VetoAddAcc.target) = d.target.old := by
    rw [old2]
    unfold Chain.acctOrEmpty
    rw [agree, written]
    rfl
  have payer_ : (commitIx d.c d.metas d.sg post).acctOrEmpty (d.key VetoAddAcc.payer) = d.payer.old := by
    unfold Chain.acctOrEmpty
    rw [agree]
    refine atCall.wrote.others _ fun member => ?_
    obtain ⟨p, listed, eq_⟩ := List.mem_map.mp member
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp listed
    have eq' : x.key ((vetoAddBase d.c.slot).targets j) = d.key VetoAddAcc.payer := eq_
    rw [← key] at eq'
    match j with
    | 0 => exact apart VetoAddAcc.cfg VetoAddAcc.payer (show 0 ≠ 3 by decide) eq'
    | 1 => exact apart VetoAddAcc.target VetoAddAcc.payer (show 2 ≠ 3 by decide) eq'
  have ended := Handler.works_closes (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid)
    vetoAddBase 1 VetoAddAcc.payer (add_safe d.c.slot) (add_bounded d.c.slot)
    ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl, rfl⟩
    ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl, rfl⟩ (by
      change (2 : Fin 4) ≠ 3
      decide) (dupErr := 1) d.fits d.policy d.unlinked run count (.inl ⟨calls.trans atCall.calls, accepted⟩) (by
      intro y
      change ((commitIx d.c d.metas d.sg post).acctOrEmpty (d.key VetoAddAcc.payer)).lamports.toNat +
        ((commitIx d.c d.metas d.sg post).acctOrEmpty (d.key VetoAddAcc.target)).lamports.toNat < 2 ^ 64
      rw [payer_, target_]
      exact room) (show 4 < 2 ^ 64 by decide)
  obtain ⟨post', run', -, accepted', -⟩ := ended
  refine ⟨post', ?_, accepted'⟩
  have handler : entry ACC_MEM_LO d.start = vetoAddEntry ACC_MEM_LO d.start := by
    have member : (byteArrayRead d.ix 0, vetoAddEntry) ∈ rows := by
      rw [d.opcode.2]
      simp [rows]
    exact Handler.dispatchRows_run d.fits d.opcode.1 member
  have counted : vetoAddEntry ACC_MEM_LO d.start =
      Handler.entry vetoAdd getClockSlot 1 ACC_MEM_LO d.start := by
    rw [addEntry_eq, CheckedDispatch.exactly_run (st := d.start) d.fits rfl (show 4 < 2 ^ 64 by decide),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [handler, counted]
  exact run'

end Percolator.Incentives
