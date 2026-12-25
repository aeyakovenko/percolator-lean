import Percolator.Incentives.Proofs.VetoRate

/-!
# Percolator.Incentives.Proofs.VetoRateWorks

The audit's promises of op 8.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite
open ConstructiveChainAuto TxForward

theorem rate_works (d : VetoRate) (allowed : RateAllowed d) : d.ok := by
  obtain ⟨distinct, two, one, writable, cfgRecord, govIs, propSize, lamports, magic, realm, vetoed, rate, positive,
    started, early, same⟩ := allowed
  have count : VetoRateAcc.count ≤ d.metas.length := d.enough
  have unique : ((d.metas.take VetoRateAcc.count).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq two)]
    exact distinct
  let x := trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex VetoRateAcc.count count) VetoRateAcc.count
  have saw : Saw x d.c d.metas d.sg d.ix d.pid := by
    have s := Saw.of_inputs (c := d.c) (sg := d.sg) (ix := d.ix) (pid := d.pid) count
    exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  have key := d.key_eq saw
  have cfgData : x.acct VetoRateAcc.cfg = d.cfg.old := by
    rw [saw.acct, ← key]
    rfl
  have propData : x.acct VetoRateAcc.prop = d.prop.old := by
    rw [saw.acct, ← key]
    rfl
  obtain ⟨cfgLamports, cfgOwner, cfgSize, cfgTag⟩ := cfgRecord
  have cfgSize' : d.cfg.old.data.size = 208 := cfgSize
  have sat : ∀ p ∈ (vetoRate d.c.slot).specs, p.2.Sat x p.1 := by
    intro p listed
    simp only [vetoRate, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · refine ⟨fun _ => ?_, fun h => (by cases h), ?_, fun _ => ?_, (fun _ _ h => (by cases h)), fun off v h => ?_,
        fun _ => ?_, fun n h => ?_⟩
      · rw [saw.writable, ← key]
        exact writable
      · change (x.acct VetoRateAcc.cfg).owner = x.pid
        rw [cfgData, saw.program]
        exact cfgOwner
      · change (208 : UInt64) ≤ UInt64.ofNat (x.acct VetoRateAcc.cfg).data.size
        rw [cfgData, cfgSize']
        decide
      · cases h
        change byteArrayReadU32 (x.acct VetoRateAcc.cfg).data 0 = IncentiveConfig.marker
        rw [cfgData]
        exact cfgTag
      · change (x.acct VetoRateAcc.cfg).lamports ≠ 0
        rw [cfgData]
        exact cfgLamports
      · cases h
        change UInt64.ofNat (x.acct VetoRateAcc.cfg).data.size = 208
        rw [cfgData, cfgSize']
        rfl
    · refine ⟨fun h => (by cases h), fun h => (by cases h), trivial, fun _ => ?_, (fun _ _ h => (by cases h)),
        fun off v h => ?_, fun h => (by cases h), fun n h => ?_⟩
      · change (144 : UInt64) ≤ UInt64.ofNat (x.acct VetoRateAcc.prop).data.size
        rw [propData, propSize]
        decide
      · cases h
        change byteArrayReadU32 (x.acct VetoRateAcc.prop).data 0 = 0x50525647
        rw [propData]
        exact magic
      · cases h
        change UInt64.ofNat (x.acct VetoRateAcc.prop).data.size = 144
        rw [propData, propSize]
        rfl
  let v : RateView := ⟨d.cfg.before.genesisSlot, d.cfg.before.epochLenSlots, d.cfg.before.pendingMintActivateEpoch⟩
  have ok {b : Bool} {e : UInt64} (h : b = true) :
      (check b e : Query (Fin VetoRateAcc.count) 1 Unit).eval x = .ok () :=
    congrArg (fun c : Bool => (if c then Except.ok () else Except.error e : Except UInt64 Unit)) h
  have read : (vetoRate d.c.slot).read.eval x = .ok v := by
    simp only [vetoRate, query_bind, query_pure]
    have len : UInt64.ofNat x.ix.size = 1 := by
      rw [saw.data, one]
      rfl
    have gov : byteArrayReadPubkey (x.acct VetoRateAcc.cfg).data 40 = d.cfg.before.govProgram := by
      rw [cfgData]
      rfl
    have realm' : byteArrayReadPubkey (x.acct VetoRateAcc.cfg).data 72 = d.cfg.before.govRealm := by
      rw [cfgData]
      rfl
    have s1 : (decide ((x.acct VetoRateAcc.prop).owner = byteArrayReadPubkey (x.acct VetoRateAcc.cfg).data 40)) =
        true := by
      refine decide_eq_true ?_
      rw [gov, propData]
      exact govIs
    have s3 : (decide (byteArrayReadPubkey (x.acct VetoRateAcc.prop).data 8 =
        byteArrayReadPubkey (x.acct VetoRateAcc.cfg).data 72)) = true := by
      refine decide_eq_true ?_
      rw [realm', propData]
      exact realm
    have live : ((x.acct VetoRateAcc.prop).lamports != 0) = true := by
      rw [propData]
      exact bne_iff_ne.mpr lamports
    have passed : (byteArrayRead (x.acct VetoRateAcc.prop).data 4 == 2) = true := by
      rw [propData]
      exact beq_iff_eq.mpr vetoed
    have kind : (byteArrayRead (x.acct VetoRateAcc.prop).data 5 == 2) = true := by
      rw [propData]
      exact beq_iff_eq.mpr rate
    have ids : (byteArrayReadU64 (x.acct VetoRateAcc.prop).data 40 == byteArrayReadU64 (x.acct
        VetoRateAcc.cfg).data 192) =
        true := by
      rw [propData, cfgData]
      exact beq_iff_eq.mpr same.symm
    have genesis : byteArrayReadU64 (x.acct VetoRateAcc.cfg).data 136 = v.genesis := by
      rw [cfgData]
      rfl
    have length : byteArrayReadU64 (x.acct VetoRateAcc.cfg).data 128 = v.len := by
      rw [cfgData]
      rfl
    have activate : byteArrayReadU64 (x.acct VetoRateAcc.cfg).data 176 = v.activate := by
      rw [cfgData]
      rfl
    exact ⟨1, congrArg Except.ok len, (), ok (show ((1 : UInt64) == 1) = true from rfl),
      true, congrArg Except.ok s1, (), ok rfl, _, rfl, (), ok live, true, congrArg Except.ok s3, (), ok rfl,
      _, rfl, (), ok passed, _, rfl, (), ok kind, _, rfl, _, rfl, (), ok ids,
      _, congrArg Except.ok genesis, _, congrArg Except.ok length, _, congrArg Except.ok activate, rfl⟩
  have computed : ((vetoRate d.c.slot).compute v d.c.slot).eval = .ok () := by
    simp only [vetoRate, Scalar.eval_ok_bind, Scalar.eval_ok_require]
    have le : v.genesis.toNat ≤ d.c.slot.toNat := started
    have diff : (d.c.slot - v.genesis).toNat = d.c.slot.toNat - v.genesis.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)
    have nonzero : v.len ≠ 0 := fun zero => by
      change 0 < v.len.toNat at positive
      rw [zero] at positive
      exact absurd positive (by decide)
    have small : (d.c.slot - v.genesis).toNat / v.len.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (UInt64.toNat_lt _)
    refine ⟨d.c.slot - v.genesis, sub_ok.mpr ⟨le, rfl⟩,
      UInt64.ofNat ((d.c.slot - v.genesis).toNat / v.len.toNat), ?_, decide_eq_true ?_⟩
    · change (if v.len ≠ 0 ∧ (d.c.slot - v.genesis).toNat * (1 : UInt64).toNat / v.len.toNat < 2 ^ 64
        then Except.ok (UInt64.ofNat ((d.c.slot - v.genesis).toNat * (1 : UInt64).toNat / v.len.toNat))
        else Except.error _) = .ok _
      rw [show (1 : UInt64).toNat = 1 from rfl, Nat.mul_one]
      exact ite_eq_left ⟨nonzero, small⟩
    · rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small, diff]
      exact early
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handler.entry vetoRate getClockSlot 1, isOffCurve := fun _ => False,
      isProgPda := fun _ => False, userSigns := fun _ => True, pdaSigns := fun _ => True }
  have works := Handler.works vetoRate (rate_safe d.c.slot) (rate_bounded d.c.slot) (dupErr := 1) dep
    (ms := d.metas) (sg := d.sg) (ix := d.ix) (cpi := d.cpi) (linked := d.linked) (returns := d.returns)
    d.policy d.unlinked rfl (fun k _ => Or.inl ⟨trivial, fun h => h⟩) d.fits count unique
    (show UInt64.toNat 1 ≤ d.ix.size by rw [one]; decide) sat
    (fun p listed => (List.not_mem_nil listed).elim) read computed (fun s at_ => ⟨s, rfl, at_.synced.1.endAccepted⟩)
  obtain ⟨_, _, _, post, _, _, _, run, -, -, -, -, -, accepted⟩ := works
  refine ⟨post, ?_, accepted⟩
  have handler : entry ACC_MEM_LO d.start = vetoRateEntry ACC_MEM_LO d.start := by
    have member : (byteArrayRead d.ix 0, vetoRateEntry) ∈ rows := by
      rw [d.opcode.2]
      simp [rows]
    exact Handler.dispatchRows_run d.fits d.opcode.1 member
  have counted : vetoRateEntry ACC_MEM_LO d.start = Handler.entry vetoRate getClockSlot 1 ACC_MEM_LO d.start := by
    rw [rateEntry_eq, CheckedDispatch.exactly_run (st := d.start) d.fits rfl (show 2 < 2 ^ 64 by decide),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [handler, counted]
  exact run

def RateEffect (d : VetoRate) : Prop :=
  d.cfg.after = { d.cfg.before with pendingMintBps := 0, pendingMintActivateEpoch := 0, pendingMintPropId := 0 } ∧
  d.cfg.OnlyDataChanges ∧ d.OnlyChanges [d.cfg.key]

theorem rate_full (d : VetoRate) (h : d.ok) :
    RateEffect d ∧ byteArrayReadU32 d.cfg.new.data 0 = CONFIG := by
  have allowed := rate_onlyIf d h
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((8 : UInt8), vetoRateEntry) ∈ rows) h
  rw [rateEntry_eq] at ran
  obtain ⟨two, ran⟩ := RanCalling.exactly d.fits ran (show 2 < 2 ^ 64 by decide)
  obtain ⟨count, v, new, b, before, done, saw, sat, _, _, _, _, _, _, _, _, _, _, _, _, _, wrote, stepped, agree,
    _, _⟩ := Handler.ran vetoRate (rate_safe d.c.slot) (rate_bounded d.c.slot) d.fits ran (show 2 < 2 ^ 64 by decide)
  cases stepped
  have key := d.key_eq saw
  obtain ⟨_, _, _, _, ⟨cfgLamports, _, cfgSize, cfgTag⟩, _⟩ := allowed
  obtain ⟨a, get, _⟩ := saw.account (sat _ (List.Mem.head _)) rfl
  have get' : d.c.accts (d.key VetoRateAcc.cfg) = some a := by
    rw [key]
    exact get
  have old : d.c.acctOrEmpty (d.key VetoRateAcc.cfg) = a := by simp only [Chain.acctOrEmpty, get']
  have size : a.data.size = 208 := old ▸ cfgSize
  have written := wrote.written (d.key VetoRateAcc.cfg,
      (IncentiveConfig.set [.pendingMintBps 0, .pendingMintActivateEpoch 0, .pendingMintPropId 0]).words)
    (List.mem_ofFn.mpr ⟨0, by
      rw [key]
      rfl⟩) a get'
  let words : HandlerContract.Contract.Words := (IncentiveConfig.set [.pendingMintBps 0,
      .pendingMintActivateEpoch 0, .pendingMintPropId 0]).words
  have now : d.committed.accts (d.key VetoRateAcc.cfg) = some { a with data := afterWrites a words } :=
    (agree _).trans written
  have new : d.cfg.new = { a with data := DslLifecycle.applyWordsBytes a.data words } := by
    have is : d.committed.acctOrEmpty (d.key VetoRateAcc.cfg) = { a with data := afterWrites a words } := by
      simp only [Chain.acctOrEmpty, now]
    have live : a.lamports ≠ 0 := old ▸ cfgLamports
    have after : d.cfg.new = d.committed.acctOrEmpty (d.key VetoRateAcc.cfg) :=
      d.after_acct h (.inl (is ▸ live))
    rw [after, is, show afterWrites a words = DslLifecycle.applyWordsBytes a.data words from
      DslLifecycle.contract_words_apply_data ..]
  have was : d.cfg.old = a := old
  have cfgMark : byteArrayReadU32 d.cfg.new.data 0 = CONFIG := by
    rw [new]
    change byteArrayReadU32 (DslLifecycle.applyWordsBytes a.data words) 0 = _
    unfold words
    rw [IncentiveConfig.set_marker _ _ (show 208 ≤ a.data.size by omega)]
    · rfl
    · exact was ▸ cfgTag
  refine ⟨?_, cfgMark⟩
  refine ⟨?_, ⟨cfgLamports, ?_, ?_⟩, fun k out => ?_⟩
  · unfold words at new
    change IncentiveConfig.readBytes d.cfg.new.data = { IncentiveConfig.readBytes d.cfg.old.data with
      pendingMintBps := 0, pendingMintActivateEpoch := 0, pendingMintPropId := 0 }
    rw [new, was, IncentiveConfig.readBytes_set a.data [.pendingMintBps 0, .pendingMintActivateEpoch 0,
        .pendingMintPropId 0] (show 208 ≤ a.data.size by omega)]
    rfl
  · rw [new, was]
  · rw [new, was]
    exact DslLifecycle.applyWordsBytes_size _ _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at out
    have same : d.committed.acctOrEmpty k = (commitIx d.c d.metas d.sg before).acctOrEmpty k := by
      unfold Chain.acctOrEmpty
      rw [agree k]
    rw [same]
    refine wrote.others k fun member => out ?_
    obtain ⟨p, listed, rfl⟩ := List.mem_map.mp member
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp listed
    exact (key _).symm

theorem rate_effect (d : VetoRate) (h : d.ok) : RateEffect d := (rate_full d h).1

theorem vetoRate_onlyIf : ∀ d : VetoRate, d.ok → d.Allowed := fun d h => by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := rate_onlyIf d h
  exact ⟨a1, a2, a3, ⟨a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩, a15, a16⟩

theorem vetoRate_works : ∀ d : VetoRate, d.Allowed → d.ok := fun d h => by
  obtain ⟨a1, a2, a3, ⟨a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩, a15, a16⟩ := h
  exact rate_works d ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩

theorem vetoRate_effect : VetoRate.Effect := fun d h => rate_effect d h

theorem vetoRate_whoCan : VetoRate.WhoCan := fun d => ⟨vetoRate_onlyIf d, vetoRate_works d⟩

#print axioms vetoRate_whoCan
#print axioms vetoRate_effect

theorem vetoRate_keeps : ∀ d : VetoRate, d.ok → byteArrayReadU32 d.cfg.new.data 0 = CONFIG :=
  fun d h => (rate_full d h).2

end Percolator.Incentives
