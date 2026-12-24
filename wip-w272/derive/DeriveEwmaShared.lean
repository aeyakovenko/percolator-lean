import OldEwma
import DeriveRecord
import Percolator.Oracles.Proofs.EwmaHistory

/-! What the derivations about the EWMA oracle share. An oracle's record and its marker are all bytes of the account, so
the page, which says what the record is afterwards, also says which words were written. -/
set_option autoImplicit false

namespace DeriveEwmaShared
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Oracle Percolator.EwmaOracle Percolator.OracleAdapter
open Percolator.Oracles Percolator.Oracles.Audit Percolator.HistoryKit

theorem byte_of_two (d : ByteArray) (o : Nat) {k : Nat} (lt : k < 2) :
    byteArrayRead d (o + k) = (byteArrayReadU16 d o >>> UInt16.ofNat (8 * k)).toUInt8 := by
  unfold byteArrayReadU16
  have cases : k = 0 ∨ k = 1 := by omega
  rcases cases with rfl | rfl
  all_goals
    try simp only [Nat.add_zero]
    apply UInt8.toBitVec_inj.mp
    ext i hi
    have bits : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases bits with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [BitVec.getElem_or]

theorem all_bytes {a b : ByteArray} (sizeA : a.size = Rec.Oracle.size.toNat) (sizeB : b.size = Rec.Oracle.size.toNat)
    (marker : byteArrayReadU32 a 0 = byteArrayReadU32 b 0)
    (fields : Rec.Oracle.readBytes a = Rec.Oracle.readBytes b) : a = b := by
  have words : ∀ w, 2 ≤ w → w < 52 → byteArrayReadU64 a (8 * w) = byteArrayReadU64 b (8 * w) := by
    have key {o : Nat} (same : byteArrayReadPubkey a o = byteArrayReadPubkey b o) :
        byteArrayReadU64 a o = byteArrayReadU64 b o ∧ byteArrayReadU64 a (o + 8) = byteArrayReadU64 b (o + 8) ∧
        byteArrayReadU64 a (o + 16) = byteArrayReadU64 b (o + 16) ∧
        byteArrayReadU64 a (o + 24) = byteArrayReadU64 b (o + 24) := by
      unfold byteArrayReadPubkey at same
      injection same with h0 h1 h2 h3
      exact ⟨h0, h1, h2, h3⟩
    have k0 := key (o := 16) (congrArg Rec.Oracle.percProg fields)
    have k1 := key (o := 48) (congrArg Rec.Oracle.market fields)
    have k2 := key (o := 80) (congrArg Rec.Oracle.liveFeed fields)
    have k3 := key (o := 112) (congrArg Rec.Oracle.liveFeedOwner fields)
    have k4 := key (o := 144) (congrArg Rec.Oracle.liveFeedId fields)
    have k5 := key (o := 176) (congrArg Rec.Oracle.settleFeed fields)
    have k6 := key (o := 208) (congrArg Rec.Oracle.settleFeedOwner fields)
    have k7 := key (o := 240) (congrArg Rec.Oracle.settleFeedId fields)
    have k8 := key (o := 376) (congrArg Rec.Oracle.dex fields)
    intro w low high
    have cases : (w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6) ∨
        (w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 ∨ w = 11) ∨
        (w = 12 ∨ w = 13 ∨ w = 14 ∨ w = 15 ∨ w = 16) ∨
        (w = 17 ∨ w = 18 ∨ w = 19 ∨ w = 20 ∨ w = 21) ∨
        (w = 22 ∨ w = 23 ∨ w = 24 ∨ w = 25 ∨ w = 26) ∨
        (w = 27 ∨ w = 28 ∨ w = 29 ∨ w = 30 ∨ w = 31) ∨
        (w = 32 ∨ w = 33 ∨ w = 34 ∨ w = 35 ∨ w = 36) ∨
        (w = 37 ∨ w = 38 ∨ w = 39 ∨ w = 40 ∨ w = 41) ∨
        (w = 42 ∨ w = 43 ∨ w = 44 ∨ w = 45 ∨ w = 46) ∨
        (w = 47 ∨ w = 48 ∨ w = 49 ∨ w = 50 ∨ w = 51) := by omega
    rcases cases with h | h | h | h | h | h | h | h | h | h
    · rcases h with rfl | rfl | rfl | rfl | rfl
      · exact k0.1
      · exact k0.2.1
      · exact k0.2.2.1
      · exact k0.2.2.2
      · exact k1.1
    · rcases h with rfl | rfl | rfl | rfl | rfl
      · exact k1.2.1
      · exact k1.2.2.1
      · exact k1.2.2.2
      · exact k2.1
      · exact k2.2.1
    · rcases h with rfl | rfl | rfl | rfl | rfl
      · exact k2.2.2.1
      · exact k2.2.2.2
      · exact k3.1
      · exact k3.2.1
      · exact k3.2.2.1
    · rcases h with rfl | rfl | rfl | rfl | rfl
      · exact k3.2.2.2
      · exact k4.1
      · exact k4.2.1
      · exact k4.2.2.1
      · exact k4.2.2.2
    · rcases h with rfl | rfl | rfl | rfl | rfl
      · exact k5.1
      · exact k5.2.1
      · exact k5.2.2.1
      · exact k5.2.2.2
      · exact k6.1
    · rcases h with rfl | rfl | rfl | rfl | rfl
      · exact k6.2.1
      · exact k6.2.2.1
      · exact k6.2.2.2
      · exact k7.1
      · exact k7.2.1
    · rcases h with rfl | rfl | rfl | rfl | rfl
      · exact k7.2.2.1
      · exact k7.2.2.2
      · exact congrArg Rec.Oracle.maxFeedAge fields
      · exact congrArg Rec.Oracle.maxConfBps fields
      · exact congrArg Rec.Oracle.markHorizonSlots fields
    · rcases h with rfl | rfl | rfl | rfl | rfl
      · exact congrArg Rec.Oracle.expirySlot fields
      · exact congrArg Rec.Oracle.minSettlePrice fields
      · exact congrArg Rec.Oracle.maxSettlePrice fields
      · exact congrArg Rec.Oracle.settleMaxAge fields
      · exact congrArg Rec.Oracle.settleMaxConfBps fields
    · rcases h with rfl | rfl | rfl | rfl | rfl
      · exact congrArg Rec.Oracle.ewmaPrice fields
      · exact congrArg Rec.Oracle.settledPrice fields
      · exact congrArg Rec.Oracle.lastCrankSlot fields
      · exact congrArg Rec.Oracle.decaySlots fields
      · exact congrArg Rec.Oracle.lastLivePrice fields
    · rcases h with rfl | rfl | rfl | rfl | rfl
      · exact k8.1
      · exact k8.2.1
      · exact k8.2.2.1
      · exact k8.2.2.2
      · exact congrArg Rec.Oracle.marketId fields
  refine ByteArray.ext_getElem (sizeA.trans sizeB.symm) fun i ha hb => ?_
  have same : byteArrayRead a i = byteArrayRead b i := by
    rw [sizeA, show Rec.Oracle.size.toNat = 416 from rfl] at ha
    by_cases first : i < 4
    · have ea := DeriveRecord.byte_of_half a 0 first
      have eb := DeriveRecord.byte_of_half b 0 first
      rw [Nat.zero_add] at ea eb
      rw [ea, eb, marker]
    · by_cases second : i < 16
      · have cases : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ (10 ≤ i ∧ i < 12) ∨ (12 ≤ i ∧ i < 16) := by omega
        rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | h | h
        · exact congrArg Rec.Oracle.state fields
        · exact congrArg Rec.Oracle.pdaBump fields
        · exact congrArg Rec.Oracle.feedKind fields
        · exact congrArg Rec.Oracle.settleFeedKind fields
        · exact congrArg Rec.Oracle.flags fields
        · exact congrArg Rec.Oracle.mode fields
        · have two : byteArrayReadU16 a 10 = byteArrayReadU16 b 10 := congrArg Rec.Oracle.ahBandBps fields
          rw [show i = 10 + (i - 10) by omega, byte_of_two a _ (by omega), byte_of_two b _ (by omega), two]
        · have four : byteArrayReadU32 a 12 = byteArrayReadU32 b 12 := congrArg Rec.Oracle.reserved fields
          rw [show i = 12 + (i - 12) by omega, DeriveRecord.byte_of_half a _ (by omega),
            DeriveRecord.byte_of_half b _ (by omega), four]
      · have split_ : i = 8 * (i / 8) + i % 8 := (Nat.div_add_mod i 8).symm
        rw [split_, byte_of_word a _ (Nat.mod_lt _ (by decide)), byte_of_word b _ (Nat.mod_lt _ (by decide)),
          words _ (by omega) (by omega)]
  unfold byteArrayRead at same
  rwa [dite_eq_left ha, dite_eq_left hb] at same

/-- The state and the fields `ps` were written, and nothing else in the account: that is what the page says of the
record. -/
theorem bytes_of {old new : ChainAcct} {pid : Pubkey} {st : UInt8} {ps : List Rec.Oracle.Put}
    (before : IsRecord old pid Rec.Oracle.size Rec.Oracle.marker) (after : IsRecord new pid Rec.Oracle.size Rec.Oracle.marker)
    (is : Rec.Oracle.readBytes new.data =
      ps.foldl (fun r q => q.apply r) { Rec.Oracle.readBytes old.data with state := st }) :
    new.data = afterWrites old
      ((0, patchStateWord0 (byteArrayReadU64 old.data 0) st) :: (Rec.Oracle.set ps).words) := by
  obtain ⟨read, marker⟩ := Proofs.EwmaHandler.state_then_set old.data st ps before.2.2.1 before.2.2.2
  rw [show afterWrites old _ = _ from DslLifecycle.contract_words_apply_data ..]
  exact all_bytes after.2.2.1 ((DslLifecycle.applyWordsBytes_size _ _).trans before.2.2.1)
    (after.2.2.2.trans marker.symm) (is.trans read.symm)

section
variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat}

/-- What the page says of the accounts, in the old words. -/
theorem wroteBut {R : Type} {read : ByteArray → R} {d : Attempt entry op n} (ok : d.ok) {i : Fin n}
    {words : Contract.Words} {passed : List Pubkey}
    (owned : (d.account i read).old.owner = d.pid)
    (only : d.OnlyChanges (d.key i :: passed)) (data : (d.account i read).OnlyDataChanges)
    (there : (d.account i read).new.lamports ≠ 0)
    (bytes : (d.account i read).new.data = afterWrites (d.account i read).old words) :
    WroteBut d.c d.committed d.pid [(d.key i, words)] passed := by
  have now : d.committed.acctOrEmpty (d.key i) = (d.account i read).new := (d.after_survivor ok there).symm
  refine ⟨fun p listed => ?_, fun p listed _ acct get => ?_, fun k acct get out apart => ?_, fun k out apart => ?_, ?_⟩
  · rw [List.mem_singleton.mp listed]
    exact owned
  · rw [List.mem_singleton.mp listed] at get ⊢
    have get : d.c.accts (d.key i) = some acct := get
    have held : (d.account i read).old = acct := by
      change d.c.acctOrEmpty (d.key i) = acct
      simp [Chain.acctOrEmpty, get]
    refine (DeriveRecord.there_after ok get).trans (congrArg some ?_)
    refine Eq.trans now (data.2.1.trans ?_)
    rw [bytes, ← held]
  · have kept := only k (fun listed => by
      rcases List.mem_cons.mp listed with is | is
      · exact out (List.mem_singleton.mpr is)
      · exact apart is)
    refine (DeriveRecord.there_after ok get).trans (congrArg some (kept.trans ?_))
    simp [Chain.acctOrEmpty, get]
  · exact only k (fun listed => by
      rcases List.mem_cons.mp listed with is | is
      · exact out (List.mem_singleton.mpr is)
      · exact apart is)
  · obtain ⟨post, is⟩ := committed_eq ok
    rw [is]
    rfl

/-- A successful attempt is a step of the chain. -/
theorem step_of {dep : Deployment} (program : dep.entrypoint = entry) {d : Attempt entry op n} (pid : d.pid = dep.progId)
    (signed : ExtendedSignerOk dep.isOffCurve dep.userSigns dep.pdaSigns d.sg) (ok : d.ok) :
    EntryStep dep d.c (.ours d.metas d.sg d.ix d.calls) d.committed := by
  obtain ⟨post, run⟩ := ok
  have stop : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [run]
  have made : d.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [run]
  rw [stop, made]
  have policy := d.policy
  have run : dep.entrypoint ACC_MEM_LO (Handler.start d.c d.metas d.sg d.ix dep.progId d.cpi d.linked d.returns) =
      .ok () post := by
    rw [program, ← pid]
    exact run
  rw [pid] at policy
  exact .ours (cpi := d.cpi) (linked := d.linked) (returns := d.returns) policy signed d.fits d.unlinked run rfl

theorem saw (d : Attempt entry op n) : Saw d.inputs d.c d.metas d.sg d.ix d.pid :=
  ⟨(Saw.of_inputs (n := n) (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid) d.enough).keys,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

/-- `Saw` fixes all of the inputs but the trailing accounts. -/
theorem same_inputs {d : Attempt entry op n} {x : Query.Inputs (Fin n)} (sees : Saw x d.c d.metas d.sg d.ix d.pid) :
    x = { d.inputs with rest := x.rest } := by
  have keys : x.key = d.inputs.key := funext fun i => by
    have same := congrArg (·[i.val]?) (sees.keys.symm.trans (saw d).keys)
    simpa using same
  have accts : x.acct = d.inputs.acct := funext fun i => by rw [sees.acct i, (saw d).acct i, keys]
  have writable : x.writable = d.inputs.writable := funext fun i => by
    rw [sees.writable i, (saw d).writable i, keys]
  have signer : x.signer = d.inputs.signer := funext fun i => by rw [sees.signer i, (saw d).signer i, keys]
  have data : x.ix = d.inputs.ix := sees.data.trans (saw d).data.symm
  have program : x.pid = d.inputs.pid := sees.program.trans (saw d).program.symm
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := x
  dsimp only at *
  rw [keys, accts, writable, signer, data, program]

theorem size_eq {d : Attempt entry op n} (i : Fin n) {size : UInt64}
    (is : UInt64.ofNat (d.inputs.acct i).data.size = size) : (d.inputs.acct i).data.size = size.toNat := by
  have small : (d.inputs.acct i).data.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (d.fits.2.1 (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough))
      (List.getElem_mem _))
  exact (UInt64.toNat_ofNat_of_lt' small).symm.trans (congrArg UInt64.toNat is)
end

theorem size_of {a : ChainAcct} {size : UInt64} (is : a.data.size = size.toNat) : UInt64.ofNat a.data.size = size := by
  rw [is, UInt64.ofNat_toNat]

/-- No reader looks at the trailing accounts. -/
theorem reader_rest {n : Nat} (format : UInt8) (feed : Fin n) (pinned : Bool) (id : Query.Key (Fin n)) (now : Now)
    (x : Query.Inputs (Fin n)) (r : List TrailEntry) :
    (EwmaCrank.reader format feed pinned id now).eval { x with rest := r } =
      (EwmaCrank.reader format feed pinned id now).eval x := by
  unfold EwmaCrank.reader
  split
  · cases id
    all_goals rfl
  split
  · rfl
  split
  · rfl
  · rfl

/-- The chain after the writes of the words `ws` to the account `k`. -/
def put (c : Chain) (k : Pubkey) (ws : Contract.Words) : Chain :=
  { c with
    accts := fun j => if j = k then (c.accts j).map fun a => { a with data := afterWrites a ws } else c.accts j
    keysConsistent := fun j a found => by
      split at found
      · obtain ⟨b, get, rfl⟩ := Option.map_eq_some_iff.mp found
        exact c.keysConsistent j b get
      · exact c.keysConsistent j a found }

theorem put_wrote {c : Chain} {k pid : Pubkey} (ws : Contract.Words) (owned : (c.acctOrEmpty k).owner = pid) :
    Wrote c (put c k ws) pid [(k, ws)] := by
  refine ⟨fun p listed => ?_, fun p listed a get => ?_, fun j a get out => ?_, fun j out => ?_, rfl⟩
  · rw [List.mem_singleton.mp listed]
    exact owned
  · rw [List.mem_singleton.mp listed] at get ⊢
    unfold put
    dsimp only
    rw [ite_eq_left rfl, get]
    rfl
  · unfold put
    dsimp only
    rw [ite_eq_right fun is => out (List.mem_singleton.mpr is)]
    exact get
  · unfold put Chain.acctOrEmpty
    dsimp only
    rw [ite_eq_right fun is => out (List.mem_singleton.mpr is)]

/-- A program that accepts a call after writes to accounts that it is not given accepts it before them too. -/
theorem accepts_back {c c₁ : Chain} {pid program : Pubkey} {cpi : VerifyCpiHandler} {data : List UInt8}
    {accounts : List (Pubkey × Bool × Bool)} {writes : List (Pubkey × Contract.Words)}
    (wrote : Wrote c c₁ pid writes) (apart : ∀ a ∈ accounts, a.1 ∉ writes.map Prod.fst)
    (accepts : LeanSVM.Verify.Accepts cpi program data accounts c₁) :
    LeanSVM.Verify.Accepts cpi program data accounts c := by
  intro mem inv at_
  have same : ∀ a ∈ accounts, c₁.acctOrEmpty a.1 = c.acctOrEmpty a.1 := fun a inside => wrote.others _ (apart a inside)
  refine accepts mem inv { at_ with infos := ?_, executable := ?_ }
  · rw [at_.infos]
    exact List.map_congr_left fun a inside => by rw [same a inside]
  · intro i a info ha hi notProgram
    exact at_.executable i a info ha hi (by
      rw [← same a (List.mem_of_getElem? ha)]
      exact notProgram)

theorem not_empty {ix : ByteArray} {op : UInt8} (is : byteArrayRead ix 0 = op) (some_ : op ≠ 0) : 0 < ix.size := by
  refine Nat.pos_of_ne_zero fun none_ => some_ ?_
  unfold byteArrayRead at is
  rw [dite_eq_right (by omega)] at is
  exact is.symm

/-- What the old pages said of a reading. -/
theorem quoted_iff {pyth : Bool} {s : Seen} {now : Now} {age : UInt64} {q : Quote} :
    OldEwma.EwmaCrankProgram.Quoted pyth s now age q ↔ EwmaCrank.Judged pyth now age s q := by
  unfold OldEwma.EwmaCrankProgram.Quoted EwmaCrank.Judged
  rw [Proofs.AdapterRead.young]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h4, h5, h2, h3⟩
  · rintro ⟨h1, h4, h5, h2, h3⟩
    exact ⟨h1, h2, h3, h4, h5⟩
end DeriveEwmaShared

#eval LeanSVM.Verify.Hygiene.auditNamespace "DeriveEwmaShared."
