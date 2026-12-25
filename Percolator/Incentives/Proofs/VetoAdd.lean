import LeanSVM.Verify.HandlerCloses
import Percolator.Incentives.Proofs.Shared
import Percolator.Incentives.Audit.Veto

/-!
# Percolator.Incentives.Proofs.VetoAdd

Op 11: what a successful veto of an added target had.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite
open ConstructiveChainAuto TxForward

/-! ### An added target -/

theorem addEntry_eq : vetoAddEntry =
    CheckedDispatch.exactly 4 (Handler.entry vetoAdd getClockSlot 1) Err.invalidArgument := rfl

theorem add_safe (now : UInt64) : (vetoAddBase now).toUpdateN.Safe := by
  refine (vetoAddBase now).toVerifiedHandlerN.safe
    (tSpecs := fun i => if i = 0 then IncentiveConfig.account { writable := true } else IncentiveTarget.account {
        writable := true })
    (fun i j ne => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun _ _ _ _ _ _ _ _ _ i => ?_)
  · match i, j with
    | 0, 0 => exact absurd rfl ne
    | 0, 1 => exact .inl (List.Mem.head _)
    | 1, 0 => exact .inr (List.Mem.head _)
    | 1, 1 => exact absurd rfl ne
  · match i with
    | 0 => exact List.Mem.head _
    | 1 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => exact fun f hf => IncentiveConfig.set_inside _ f hf
    | 1 => exact fun f hf => by cases hf

theorem add_bounded (now : UInt64) : (vetoAddBase now).toUpdateN.Bounded := by
  refine (vetoAddBase now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x long sat _ => ?_)
  · simp only [vetoAddBase, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 208 by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ 144 by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ 168 by decide⟩
    · exact ⟨trivial, trivial⟩
  · have cfgSize : UInt64.ofNat (x.acct VetoAddAcc.cfg).data.size = 208 :=
      (sat _ (List.Mem.head _)).exactSize 208 rfl
    have propSize : UInt64.ofNat (x.acct VetoAddAcc.prop).data.size = 144 :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize 144 rfl
    have targetSize : UInt64.ofNat (x.acct VetoAddAcc.target).data.size = 168 :=
      (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))).exactSize 168 rfl
    change 1 ≤ x.ix.size at long
    simp only [vetoAddBase]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals first
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct VetoAddAcc.cfg).data.size).toNat
         rw [cfgSize]
         decide)
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct VetoAddAcc.prop).data.size).toNat
         rw [propSize]
         decide)
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct VetoAddAcc.target).data.size).toNat
         rw [targetSize]
         decide)
      | exact Nat.le_trans (show _ ≤ 1 by decide) long

theorem idle_held {active : UInt64} (pending : UInt64) (idle : active = 0) : held active pending = pending := by
  rw [idle]
  unfold held
  split
  · rfl
  · next no =>
    refine (UInt64.toNat_inj.mp ?_).symm
    have := mt UInt64.lt_iff_toNat_lt.mpr no
    have z : (0 : UInt64).toNat = 0 := rfl
    omega

def addData (data : ByteArray) (new : UInt64 × UInt64) : ByteArray :=
  DslLifecycle.applyWordsBytes data (IncentiveConfig.set [.targetCount new.2, .weightReserve new.1]).words

def AddAllowed (d : VetoAdd) : Prop :=
  let c := d.cfg.before
  let p := d.prop.before
  let t := d.target.before
  d.Distinct ∧ d.metas.length = 4 ∧ d.ix.size = 1 ∧ d.cfg.writable ∧ d.target.writable ∧ d.payer.writable ∧
  IsRecord d.cfg.old d.pid IncentiveConfig.size IncentiveConfig.marker ∧ IsRecord d.target.old d.pid
      IncentiveTarget.size IncentiveTarget.marker ∧
  d.prop.old.owner = c.govProgram ∧ d.prop.old.data.size = 144 ∧ d.prop.old.lamports ≠ 0 ∧
  p.magic = PROPOSAL ∧ p.realm = c.govRealm ∧ p.passed = VETOED ∧ p.actionKind = ADD_TARGET ∧
  t.cfg = d.cfg.key ∧ t.targetKey = p.targetKey ∧ t.pendingPropId = p.proposalId ∧ t.activeWeight = 0 ∧ d.payer.key = t.payer ∧
  0 < c.epochLenSlots.toNat ∧ c.genesisSlot.toNat ≤ d.c.slot.toNat ∧
  epochAt c d.c.slot < t.pendingActivateEpoch.toNat ∧
  reserved t.activeWeight t.pendingWeight t.pendingActivateEpoch ≤ c.weightReserve.toNat ∧
  0 < c.targetCount.toNat ∧ d.payer.old.lamports.toNat + d.target.old.lamports.toNat < 2 ^ 64

/-- What a successful veto of an added target had, and what the handler did before the close. -/
theorem add_facts (d : VetoAdd) (h : d.ok) :
    AddAllowed d ∧ ∃ (c₁ : Chain) (new : UInt64 × UInt64),
      new.1.toNat + d.target.before.pendingWeight.toNat = d.cfg.before.weightReserve.toNat ∧
      new.2.toNat + 1 = d.cfg.before.targetCount.toNat ∧
      c₁.acctOrEmpty d.cfg.key = { d.cfg.old with data := addData d.cfg.old.data new } ∧
      (∀ k, k ≠ d.cfg.key → c₁.acctOrEmpty k = d.c.acctOrEmpty k) ∧
      Handler.ClosedInto d.c c₁ d.committed d.target.key d.payer.key := by
  have ran := d.row (rows := rows) rfl
    (by simp [rows] : ((11 : UInt8), vetoAddEntry) ∈ rows) h
  rw [addEntry_eq] at ran
  obtain ⟨four, ran⟩ := RanCalling.exactly d.fits ran (show 4 < 2 ^ 64 by decide)
  obtain ⟨c₁, count, first, shut⟩ := Handler.ran_closes vetoAddBase 1 VetoAddAcc.payer
    (add_safe d.c.slot) (add_bounded d.c.slot)
    ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl, rfl⟩
    ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl, rfl⟩ (by
      change (2 : Fin 4) ≠ 3
      decide) d.fits ran (show 4 < 2 ^ 64 by decide)
  obtain ⟨_, v, new, b, before, done, saw, sat, read, computed, _, slots, _, _, _, _, _, _, _, _, _, wrote, stepped,
    agree, _, _⟩ := Handler.ran vetoAddBase (add_safe d.c.slot) (add_bounded d.c.slot) d.fits first
      (show 4 < 2 ^ 64 by decide)
  cases stepped
  have key := d.key_eq saw
  have cfgSat := sat _ (List.Mem.head _)
  have propSat := sat _ (List.Mem.tail _ (List.Mem.head _))
  have targetSat := sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have payerSat := sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have data (i : Fin VetoAddAcc.count) := show (trailingInputs d.c d.metas d.sg d.ix d.pid
      (prefixIndex VetoAddAcc.count count) VetoAddAcc.count).acct i = d.c.acctOrEmpty (d.key i) by
    rw [saw.acct, ← key]
  have cfgSize : (d.c.acctOrEmpty (d.key VetoAddAcc.cfg)).data.size = 208 := by
    refine record_size d _ 208 ?_
    have h' := cfgSat.exactSize 208 rfl
    rwa [data] at h'
  have propSize : (d.c.acctOrEmpty (d.key VetoAddAcc.prop)).data.size = 144 := by
    refine record_size d _ 144 ?_
    have h' := propSat.exactSize 144 rfl
    rwa [data] at h'
  have targetSize : (d.c.acctOrEmpty (d.key VetoAddAcc.target)).data.size = 168 := by
    refine record_size d _ 168 ?_
    have h' := targetSat.exactSize 168 rfl
    rwa [data] at h'
  have record (i : Fin VetoAddAcc.count) {spec : AccountSpec (Fin VetoAddAcc.count)}
      (s : spec.Sat (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex VetoAddAcc.count count)
        VetoAddAcc.count) i) (program : spec.owner = .program) :
      (d.c.acctOrEmpty (d.key i)).lamports ≠ 0 ∧ (d.c.acctOrEmpty (d.key i)).owner = d.pid := by
    obtain ⟨a, get, _, owner, lamports⟩ := saw.account s program
    have is : d.c.acctOrEmpty (d.key i) = a := by
      rw [key]
      simp only [Chain.acctOrEmpty, get]
    rw [is]
    exact ⟨lamports, owner⟩
  have cfgRecord : IsRecord d.cfg.old d.pid IncentiveConfig.size IncentiveConfig.marker := by
    refine ⟨(record _ cfgSat rfl).1, (record _ cfgSat rfl).2, cfgSize, ?_⟩
    have t := cfgSat.tag 0 IncentiveConfig.marker rfl
    rwa [data] at t
  have targetRecord : IsRecord d.target.old d.pid IncentiveTarget.size IncentiveTarget.marker := by
    refine ⟨(record _ targetSat rfl).1, (record _ targetSat rfl).2, targetSize, ?_⟩
    have t := targetSat.tag 0 IncentiveTarget.marker rfl
    rwa [data] at t
  have magic : d.prop.before.magic = PROPOSAL := by
    have t := propSat.tag 0 0x50525647 rfl
    rwa [data] at t
  simp only [vetoAddBase, query_bind, query_pure] at read
  obtain ⟨len, hlen, _, c0, s1, hs1, _, c1, lam, hlam, _, c2, s3, hs3, _, c3, passed, hpassed, _, c4,
    kind, hkind, _, c5, s6, hs6, _, c6, sk, hsk, _, ck, id, hid, pid, hpid, _, c7, w, hw, _, c8, s9, hs9, _, c9,
    g, hg, l, hl, act, hact, p, hp, r, hr, n, hn, hv⟩ := read
  have one : d.ix.size = 1 := by
    refine ix_size d len 1 ?_ (eq_of_beq (check_true c0))
    injection hlen with q
  have govIs : d.prop.old.owner = d.cfg.before.govProgram := by
    injection hs1 with q
    rw [check_true c1] at q
    have q' := of_decide_eq_true q
    change (Inputs.acct _ _).owner = byteArrayReadPubkey (Inputs.acct _ _ ).data 40 at q'
    rw [data, data] at q'
    exact q'
  have lamports : d.prop.old.lamports ≠ 0 := by
    have b2 := check_true c2
    injection hlam with q
    rw [← q, data] at b2
    change (d.c.acctOrEmpty (d.key VetoAddAcc.prop)).lamports ≠ 0
    simpa using b2
  have realm : d.prop.before.realm = d.cfg.before.govRealm := by
    injection hs3 with q
    rw [check_true c3] at q
    have q' := of_decide_eq_true q
    change byteArrayReadPubkey (Inputs.acct _ _).data 8 = byteArrayReadPubkey (Inputs.acct _ _ ).data 72 at q'
    rw [data, data] at q'
    exact q'
  have vetoed : d.prop.before.passed = VETOED := by
    have b4 := eq_of_beq (check_true c4)
    injection hpassed with q
    rw [← q] at b4
    change byteArrayRead (Inputs.acct _ _).data 4 = 2 at b4
    rw [data] at b4
    exact b4
  have adds : d.prop.before.actionKind = ADD_TARGET := by
    have b5 := eq_of_beq (check_true c5)
    injection hkind with q
    rw [← q] at b5
    change byteArrayRead (Inputs.acct _ _).data 5 = 0 at b5
    rw [data] at b5
    exact b5
  have ofCfg : d.target.before.cfg = d.cfg.key := by
    injection hs6 with q
    rw [check_true c6] at q
    have q' := of_decide_eq_true q
    change byteArrayReadPubkey (Inputs.acct _ _).data 8 = (trailingInputs d.c d.metas d.sg d.ix d.pid
      (prefixIndex VetoAddAcc.count count) VetoAddAcc.count).key VetoAddAcc.cfg at q'
    rw [data, ← key] at q'
    exact q'
  have ofKey : d.target.before.targetKey = d.prop.before.targetKey := by
    injection hsk with q
    rw [check_true ck] at q
    have q' := of_decide_eq_true q
    change byteArrayReadPubkey (Inputs.acct _ _).data 48 = byteArrayReadPubkey (Inputs.acct _ _).data 40 at q'
    rw [data, data] at q'
    exact q'.symm
  have same : d.target.before.pendingPropId = d.prop.before.proposalId := by
    have b7 := eq_of_beq (check_true c7)
    injection hid with q
    injection hpid with q'
    rw [← q, ← q'] at b7
    change byteArrayReadU64 (Inputs.acct _ _).data 128 = byteArrayReadU64 (Inputs.acct _ _).data 40 at b7
    rw [data, data] at b7
    exact b7
  have idle : d.target.before.activeWeight = 0 := by
    have b8 := eq_of_beq (check_true c8)
    injection hw with q
    rw [← q] at b8
    change byteArrayReadU64 (Inputs.acct _ _).data 104 = 0 at b8
    rw [data] at b8
    exact b8
  have payerIs : d.payer.key = d.target.before.payer := by
    injection hs9 with q
    rw [check_true c9] at q
    have q' := of_decide_eq_true q
    change byteArrayReadPubkey (Inputs.acct _ _).data 136 = (trailingInputs d.c d.metas d.sg d.ix d.pid
      (prefixIndex VetoAddAcc.count count) VetoAddAcc.count).key VetoAddAcc.payer at q'
    rw [data, ← key] at q'
    exact q'.symm
  have vIs : v = ⟨d.cfg.before.genesisSlot, d.cfg.before.epochLenSlots, d.target.before.pendingActivateEpoch,
      d.target.before.pendingWeight, d.cfg.before.weightReserve, d.cfg.before.targetCount⟩ := by
    rw [← hv]
    have a1 : g = d.cfg.before.genesisSlot := by
      injection hg with q
      rw [← q]
      change byteArrayReadU64 (Inputs.acct _ _).data 136 = _
      rw [data]
      rfl
    have a2 : l = d.cfg.before.epochLenSlots := by
      injection hl with q
      rw [← q]
      change byteArrayReadU64 (Inputs.acct _ _).data 128 = _
      rw [data]
      rfl
    have a3 : act = d.target.before.pendingActivateEpoch := by
      injection hact with q
      rw [← q]
      change byteArrayReadU64 (Inputs.acct _ _).data 120 = _
      rw [data]
      rfl
    have a4 : p = d.target.before.pendingWeight := by
      injection hp with q
      rw [← q]
      change byteArrayReadU64 (Inputs.acct _ _).data 112 = _
      rw [data]
      rfl
    have a5 : r = d.cfg.before.weightReserve := by
      injection hr with q
      rw [← q]
      change byteArrayReadU64 (Inputs.acct _ _).data 200 = _
      rw [data]
      rfl
    have a6 : n = d.cfg.before.targetCount := by
      injection hn with q
      rw [← q]
      change byteArrayReadU64 (Inputs.acct _ _).data 184 = _
      rw [data]
      rfl
    rw [a1, a2, a3, a4, a5, a6]
  simp only [vetoAddBase, Scalar.eval_ok_bind, Scalar.eval_ok_require] at computed
  obtain ⟨since, hsince, now, hnow, _, early, rest, hrest, left, hleft, hnew⟩ := computed
  obtain ⟨started, positive, is⟩ := now_ok hsince hnow
  obtain ⟨part, restIs⟩ := sub_ok.mp hrest
  obtain ⟨some_, leftIs⟩ := sub_ok.mp hleft
  have newIs : new = (rest, left) := by
    change Except.ok (rest, left) = .ok new at hnew
    exact (Except.ok.inj hnew).symm
  rw [vIs] at started positive is early part some_ restIs leftIs
  have apart (i j : Fin VetoAddAcc.count) (ne : i.val ≠ j.val) : d.key i ≠ d.key j := by
    intro e
    have ni := (slots i).1
    have nj := (slots j).1
    exact ne (txAccSpecs_nonDup_unique d.c d.metas d.sg (prefixIndex VetoAddAcc.count count i).isLt
      (prefixIndex VetoAddAcc.count count j).isLt (b.hNonDup _ ni) (b.hNonDup _ nj) e)
  have distinct : d.Distinct := by
    have a1 := apart VetoAddAcc.cfg VetoAddAcc.prop (show 0 ≠ 1 by decide)
    have a2 := apart VetoAddAcc.cfg VetoAddAcc.target (show 0 ≠ 2 by decide)
    have a3 := apart VetoAddAcc.cfg VetoAddAcc.payer (show 0 ≠ 3 by decide)
    have a4 := apart VetoAddAcc.prop VetoAddAcc.target (show 1 ≠ 2 by decide)
    have a5 := apart VetoAddAcc.prop VetoAddAcc.payer (show 1 ≠ 3 by decide)
    have a6 := apart VetoAddAcc.target VetoAddAcc.payer (show 2 ≠ 3 by decide)
    unfold Attempt.Distinct
    match m : d.metas, four with
    | [x, y, z, u], _ =>
      simp only [Attempt.key, VetoAddAcc.cfg, VetoAddAcc.prop, VetoAddAcc.target, VetoAddAcc.payer,
          m] at a1 a2 a3 a4 a5 a6
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, a6⟩
  have writable (i : Fin VetoAddAcc.count) {spec : AccountSpec (Fin VetoAddAcc.count)}
      (s : spec.Sat (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex VetoAddAcc.count count)
        VetoAddAcc.count) i) (flag : spec.writable = true) : metaIsWritable d.metas (d.key i) = true := by
    rw [key, ← saw.writable]
    exact s.writable flag
  have wcfg : d.cfg.writable := writable VetoAddAcc.cfg cfgSat rfl
  have wtarget : d.target.writable := writable VetoAddAcc.target targetSat rfl
  have wpayer : d.payer.writable := writable VetoAddAcc.payer payerSat rfl
  obtain ⟨a, get, _⟩ := saw.account cfgSat rfl
  obtain ⟨a', get2, _⟩ := saw.account targetSat rfl
  have get' : d.c.accts (d.key VetoAddAcc.cfg) = some a := by
    rw [key]
    exact get
  have get2' : d.c.accts (d.key VetoAddAcc.target) = some a' := by
    rw [key]
    exact get2
  have old : d.cfg.old = a := by
    change d.c.acctOrEmpty (d.key VetoAddAcc.cfg) = a
    simp only [Chain.acctOrEmpty, get']
  have old2 : d.target.old = a' := by
    change d.c.acctOrEmpty (d.key VetoAddAcc.target) = a'
    simp only [Chain.acctOrEmpty, get2']
  have mine (k : Pubkey) : c₁.acctOrEmpty k = (commitIx d.c d.metas d.sg before).acctOrEmpty k := by
    unfold Chain.acctOrEmpty
    rw [agree k]
  have written := wrote.written (d.key VetoAddAcc.cfg,
      (IncentiveConfig.set [.targetCount new.2, .weightReserve new.1]).words) (List.mem_ofFn.mpr ⟨0, by
    rw [key]
    rfl⟩) a get'
  have written2 := wrote.written (d.key VetoAddAcc.target, []) (List.mem_ofFn.mpr ⟨1, by
    rw [key]
    rfl⟩) a' get2'
  have cfgNow : c₁.acctOrEmpty d.cfg.key = { d.cfg.old with data := addData d.cfg.old.data new } := by
    rw [mine, old]
    change (commitIx d.c d.metas d.sg before).acctOrEmpty (d.key VetoAddAcc.cfg) = _
    unfold Chain.acctOrEmpty
    rw [written]
    change ({ a with data := afterWrites a _ } : ChainAcct) = _
    rw [show ∀ words, afterWrites a words = DslLifecycle.applyWordsBytes a.data words from
      fun _ => DslLifecycle.contract_words_apply_data ..]
    rfl
  have others (k : Pubkey) (out : k ≠ d.cfg.key) : c₁.acctOrEmpty k = d.c.acctOrEmpty k := by
    rw [mine]
    by_cases here : k = d.key VetoAddAcc.target
    · subst here
      unfold Chain.acctOrEmpty
      rw [written2, get2']
      rfl
    · refine wrote.others k fun member => ?_
      obtain ⟨p, listed, rfl⟩ := List.mem_map.mp member
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp listed
      match j with
      | 0 => exact out (key _).symm
      | 1 => exact here (key _).symm
  have shut' : Handler.ClosedInto d.c c₁ d.committed d.target.key d.payer.key := by
    change Handler.ClosedInto d.c c₁ d.committed (d.key VetoAddAcc.target) (d.key VetoAddAcc.payer)
    rw [key, key]
    exact shut
  have payerCfg : d.payer.key ≠ d.cfg.key := (apart VetoAddAcc.cfg VetoAddAcc.payer (show 0 ≠ 3 by decide)).symm
  have targetCfg : d.target.key ≠ d.cfg.key := (apart VetoAddAcc.cfg VetoAddAcc.target (show 0 ≠ 2 by decide)).symm
  have room : d.payer.old.lamports.toNat + d.target.old.lamports.toNat < 2 ^ 64 := by
    have sum := shut'.lamports
    rw [others _ payerCfg, others _ targetCfg] at sum
    change (d.c.acctOrEmpty d.payer.key).lamports.toNat + (d.c.acctOrEmpty d.target.key).lamports.toNat < 2 ^ 64
    rw [← sum]
    exact UInt64.toNat_lt _
  have less : epochAt d.cfg.before d.c.slot < d.target.before.pendingActivateEpoch.toNat := by
    unfold epochAt
    rw [← is]
    exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true early)
  have part' : reserved d.target.before.activeWeight d.target.before.pendingWeight
      d.target.before.pendingActivateEpoch ≤ d.cfg.before.weightReserve.toNat := by
    rw [reserved_eq less, idle_held _ idle]
    exact part
  refine ⟨⟨distinct, four, one, wcfg, wtarget, wpayer, cfgRecord, targetRecord, govIs, propSize, lamports, magic,
    realm, vetoed, adds, ofCfg, ofKey, same, idle, payerIs, positive, started, less, part', some_, room⟩,
    c₁, new, ?_, ?_, cfgNow, others, shut'⟩
  · rw [newIs, restIs, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr part)]
    exact Nat.sub_add_cancel part
  · rw [newIs, leftIs, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr some_)]
    exact Nat.sub_add_cancel some_

end Percolator.Incentives
