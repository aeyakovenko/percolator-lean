import OldRecord
import Percolator.HistoryEffect
import Percolator.Oracles.Audit.AdapterRecord
import Percolator.Oracles.Proofs.AdapterRecordPromises

/-! The old sentences about a record of the oracle adapter (`OldRecord.lean`), proved from the page `AdapterRecord`
alone. Two of them now speak of the deployed program and the first two bytes of the data instead of one entry inside of
it: `RecordedNow` is `Recorded` with only that changed. Its other words are the old ones. -/
set_option autoImplicit false

namespace DeriveRecord
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Oracle Percolator.OracleAdapter
open Percolator.Oracles.Audit Percolator.HistoryKit

/-! ### The rules -/
section
variable (page : AdapterRecord.Promises)
include page

theorem staysSound : OldRecord.StaysSound := page.2.2.2.2.2.2.1
theorem movesWhen : OldRecord.MovesWhen := page.2.2.2.2.1

theorem older : OldRecord.OlderChangesNothing := by
  intro s r slot ok old
  rw [page.2.2.2.1 s r slot, ite_eq_right (by simp [ok]), ite_eq_left old]

theorem newest : OldRecord.NewestDecides := by
  intro s r slot ok new
  rw [page.2.2.2.1 s r slot, ite_eq_right (by simp [ok]), ite_eq_right (UInt64.not_lt.mpr new)]

theorem broken : OldRecord.BrokenIsNotLive := by
  intro s r slot bad
  rw [page.2.2.2.1 s r slot, ite_eq_left bad]

theorem movesOnce : OldRecord.MovesOnce := by
  intro s r slot moved
  obtain ⟨ok, new, usable, fresh⟩ := (movesWhen page s r).mp moved
  refine ⟨?_, fresh⟩
  rw [newest page s r slot ok new, ite_eq_left usable]

theorem neverBack : OldRecord.NeverBack := by
  intro s r slot sound
  rw [page.2.2.2.1 s r slot]
  split
  · exact UInt64.le_refl _
  · split
    · exact UInt64.le_refl _
    · next new =>
      split
      · exact UInt64.le_trans sound.1 (UInt64.not_lt.mp new)
      · exact UInt64.le_refl _

theorem looked : OldRecord.Looked := by
  intro s r slot
  rw [page.2.2.2.1 s r slot]
  repeat' split
  all_goals rfl

theorem averageOnce : OldRecord.AverageOnlyMovesOnce :=
  fun s r a alpha dev slot => (page.2.2.2.2.2.1 s r a alpha dev slot).1

theorem averageRule : OldRecord.AverageRule :=
  fun s r a alpha dev slot => (page.2.2.2.2.2.1 s r a alpha dev slot).2
end

/-! ### The fields and the marker are all bytes of the adapter -/

theorem byte_of_half (d : ByteArray) (o : Nat) {k : Nat} (lt : k < 4) :
    byteArrayRead d (o + k) = (byteArrayReadU32 d o >>> UInt32.ofNat (8 * k)).toUInt8 := by
  unfold byteArrayReadU32
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  all_goals
    try simp only [Nat.add_zero]
    apply UInt8.toBitVec_inj.mp
    ext i hi
    have bits : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases bits with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [BitVec.getElem_or]

theorem all_bytes {a b : ByteArray} (sizeA : a.size = Rec.Adapter.size.toNat) (sizeB : b.size = Rec.Adapter.size.toNat)
    (marker : byteArrayReadU32 a 0 = byteArrayReadU32 b 0)
    (fields : Rec.Adapter.readBytes a = Rec.Adapter.readBytes b) : a = b := by
  have words : ∀ w, 1 ≤ w → w < 59 → byteArrayReadU64 a (8 * w) = byteArrayReadU64 b (8 * w) := by
    have key {o : Nat} (same : byteArrayReadPubkey a o = byteArrayReadPubkey b o) :
        byteArrayReadU64 a o = byteArrayReadU64 b o ∧ byteArrayReadU64 a (o + 8) = byteArrayReadU64 b (o + 8) ∧
        byteArrayReadU64 a (o + 16) = byteArrayReadU64 b (o + 16) ∧
        byteArrayReadU64 a (o + 24) = byteArrayReadU64 b (o + 24) := by
      unfold byteArrayReadPubkey at same
      injection same with h0 h1 h2 h3
      exact ⟨h0, h1, h2, h3⟩
    have k0 := key (o := 8) (congrArg Rec.Adapter.percProg fields)
    have k1 := key (o := 40) (congrArg Rec.Adapter.market fields)
    have k2 := key (o := 72) (congrArg Rec.Adapter.feedAccount fields)
    have k3 := key (o := 128) (congrArg Rec.Adapter.feedOwner fields)
    have k4 := key (o := 160) (congrArg Rec.Adapter.feedId fields)
    have k5 := key (o := 192) (congrArg Rec.Adapter.quoteFeed fields)
    have k6 := key (o := 224) (congrArg Rec.Adapter.quoteFeedOwner fields)
    have k7 := key (o := 256) (congrArg Rec.Adapter.quoteFeedId fields)
    have k8 := key (o := 432) (congrArg Rec.Adapter.dex fields)
    intro w low high
    have cases : (w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4) ∨ (w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8) ∨
        (w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12) ∨ (w = 13 ∨ w = 14 ∨ w = 15) ∨
        (w = 16 ∨ w = 17 ∨ w = 18 ∨ w = 19) ∨ (w = 20 ∨ w = 21 ∨ w = 22 ∨ w = 23) ∨
        (w = 24 ∨ w = 25 ∨ w = 26 ∨ w = 27) ∨ (w = 28 ∨ w = 29 ∨ w = 30 ∨ w = 31) ∨
        (w = 32 ∨ w = 33 ∨ w = 34 ∨ w = 35) ∨ (w = 36 ∨ w = 37 ∨ w = 38 ∨ w = 39) ∨
        (w = 40 ∨ w = 41 ∨ w = 42 ∨ w = 43 ∨ w = 44 ∨ w = 45 ∨ w = 46) ∨
        (w = 47 ∨ w = 48 ∨ w = 49 ∨ w = 50 ∨ w = 51 ∨ w = 52 ∨ w = 53) ∨
        (w = 54 ∨ w = 55 ∨ w = 56 ∨ w = 57 ∨ w = 58) := by omega
    rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h
    · rcases h with rfl | rfl | rfl | rfl
      · exact k0.1
      · exact k0.2.1
      · exact k0.2.2.1
      · exact k0.2.2.2
    · rcases h with rfl | rfl | rfl | rfl
      · exact k1.1
      · exact k1.2.1
      · exact k1.2.2.1
      · exact k1.2.2.2
    · rcases h with rfl | rfl | rfl | rfl
      · exact k2.1
      · exact k2.2.1
      · exact k2.2.2.1
      · exact k2.2.2.2
    · rcases h with rfl | rfl | rfl
      · exact congrArg Rec.Adapter.maxFeedAge fields
      · exact congrArg Rec.Adapter.maxConfBps fields
      · exact congrArg Rec.Adapter.fundingBps fields
    · rcases h with rfl | rfl | rfl | rfl
      · exact k3.1
      · exact k3.2.1
      · exact k3.2.2.1
      · exact k3.2.2.2
    · rcases h with rfl | rfl | rfl | rfl
      · exact k4.1
      · exact k4.2.1
      · exact k4.2.2.1
      · exact k4.2.2.2
    · rcases h with rfl | rfl | rfl | rfl
      · exact k5.1
      · exact k5.2.1
      · exact k5.2.2.1
      · exact k5.2.2.2
    · rcases h with rfl | rfl | rfl | rfl
      · exact k6.1
      · exact k6.2.1
      · exact k6.2.2.1
      · exact k6.2.2.2
    · rcases h with rfl | rfl | rfl | rfl
      · exact k7.1
      · exact k7.2.1
      · exact k7.2.2.1
      · exact k7.2.2.2
    · rcases h with rfl | rfl | rfl | rfl
      · exact congrArg Rec.Adapter.ewmaAlphaBps fields
      · exact congrArg Rec.Adapter.average fields
      · exact congrArg Rec.Adapter.ewmaMaxDevBps fields
      · exact congrArg Rec.Adapter.movedAt fields
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact congrArg Rec.Adapter.baseSeen fields
      · exact congrArg Rec.Adapter.baseLive fields
      · exact congrArg Rec.Adapter.baseId fields
      · exact congrArg Rec.Adapter.basePrice fields
      · exact congrArg Rec.Adapter.baseConf fields
      · exact congrArg Rec.Adapter.baseTime fields
      · exact congrArg Rec.Adapter.baseLookedAt fields
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact congrArg Rec.Adapter.quoteSeen fields
      · exact congrArg Rec.Adapter.quoteLive fields
      · exact congrArg Rec.Adapter.quoteId fields
      · exact congrArg Rec.Adapter.quotePrice fields
      · exact congrArg Rec.Adapter.quoteConf fields
      · exact congrArg Rec.Adapter.quoteTime fields
      · exact congrArg Rec.Adapter.quoteLookedAt fields
    · rcases h with rfl | rfl | rfl | rfl | rfl
      · exact k8.1
      · exact k8.2.1
      · exact k8.2.2.1
      · exact k8.2.2.2
      · exact congrArg Rec.Adapter.marketId fields
  refine ByteArray.ext_getElem (sizeA.trans sizeB.symm) fun i ha hb => ?_
  have same : byteArrayRead a i = byteArrayRead b i := by
    rw [sizeA, show Rec.Adapter.size.toNat = 472 from rfl] at ha
    by_cases first : i < 4
    · have ea := byte_of_half a 0 first
      have eb := byte_of_half b 0 first
      rw [Nat.zero_add] at ea eb
      rw [ea, eb, marker]
    · by_cases second : i < 8
      · have cases : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases cases with rfl | rfl | rfl | rfl
        · exact congrArg Rec.Adapter.pdaBump fields
        · exact congrArg Rec.Adapter.feedType fields
        · exact congrArg Rec.Adapter.quoteFeedType fields
        · exact congrArg Rec.Adapter.flags fields
      · have split_ : i = 8 * (i / 8) + i % 8 := (Nat.div_add_mod i 8).symm
        rw [split_, byte_of_word a _ (Nat.mod_lt _ (by decide)), byte_of_word b _ (Nat.mod_lt _ (by decide)),
          words _ (by omega) (by omega)]
  unfold byteArrayRead at same
  rwa [dite_eq_left ha, dite_eq_left hb] at same

/-! ### What the old `written` does to the fields -/

/-- The fields that a record writes. -/
def puts (quote : Bool) (a : Rec.Adapter) (r : Reading) (slot : UInt64) : List Rec.Adapter.Put :=
  let s := record (AdapterRecord.side a quote) r slot
  let before : Average := ⟨a.average, a.movedAt⟩
  let after := if quote then before
    else average (AdapterRecord.side a quote) r before a.ewmaAlphaBps a.ewmaMaxDevBps slot
  let live := if s.live then 1 else 0
  (if quote then [.quoteLookedAt s.lookedAt, .quoteTime s.time, .quoteConf s.conf, .quotePrice s.price, .quoteId s.id,
    .quoteLive live, .quoteSeen s.seen]
  else [.baseLookedAt s.lookedAt, .baseTime s.time, .baseConf s.conf, .basePrice s.price, .baseId s.id,
    .baseLive live, .baseSeen s.seen]) ++ [.movedAt after.movedAt, .average after.value]

theorem written_is (quote : Bool) (data : ByteArray) (r : Reading) (slot : UInt64) :
    (OldRecord.written quote data r slot).words =
      (Rec.Adapter.set (puts quote (Rec.Adapter.readBytes data) r slot)).words := by
  unfold OldRecord.written puts average
  rw [show OldRecord.sideOf data (OldRecord.sideAt quote) =
    AdapterRecord.side (Rec.Adapter.readBytes data) quote by
      cases quote
      all_goals rfl]
  cases quote
  · simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    cases moves (AdapterRecord.side (Rec.Adapter.readBytes data) false) r
    all_goals rfl
  · rfl

/-! ### The program -/

/-- The old `Recorded`, of the deployed program: a call with these first two bytes, in place of one entry. -/
def RecordedNow (quote : Bool) (format : UInt8) (read : Limits → Query (Fin 2) 2 Reading) : Prop :=
  ∀ (d : Deployment), d.entrypoint = Oracle.Adapter.dispatch →
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (calls : List CpiCall),
    byteArrayRead ix 0 = 2 → byteArrayRead ix 1 = format + (if quote then 4 else 0) →
    EntryStep d c (.ours ms sg ix calls) c' →
    ∃ x r, Saw x c ms sg ix d.progId ∧ OldRecord.Allowed quote format read x ⟨c.slot, c.unixTimestamp⟩ r ∧ calls = [] ∧
      Wrote c c' d.progId [(x.key 0, (OldRecord.written quote (x.acct 0).data r c.slot).words)]

/-- An account that was there before an instruction of ours is there after it. -/
theorem stays_there (all : List TxAccMeta) (specs_ : List SerializedAccSpec) (post : SvmState) (k : Pubkey) :
    ∀ (ms : List TxAccMeta) (specs : List SerializedAccSpec) (idx : Nat) (acc : Pubkey → Option ChainAcct),
      acc k ≠ none → commitIxAcctsGo all specs_ post idx ms specs acc k ≠ none
  | [], _, _, _, there => by unfold commitIxAcctsGo; exact there
  | _ :: _, [], _, _, there => by unfold commitIxAcctsGo; exact there
  | m :: ms, spec :: specs, idx, acc, there => by
    unfold commitIxAcctsGo
    refine stays_there all specs_ post k ms specs (idx + 1) _ ?_
    split
    · dsimp only
      split
      · exact nofun
      · exact there
    · exact there

theorem there_after {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {k : Pubkey} {a : ChainAcct} (found : d.c.accts k = some a) :
    d.committed.accts k = some (d.committed.acctOrEmpty k) := by
  obtain ⟨post, is⟩ := committed_eq ok
  have there : d.committed.accts k ≠ none := by
    rw [is]
    exact stays_there _ _ post k _ _ 0 _ (by rw [found]; exact nofun)
  cases now : d.committed.accts k with
  | none => exact absurd now there
  | some b => simp [Chain.acctOrEmpty, now]

theorem stays_gone {old new : Chain} {k : Pubkey} (gone : (new.acctOrEmpty k).lamports = 0) :
    ((removeEmptied old new).acctOrEmpty k).lamports = 0 := by
  cases get : new.accts k with
  | none => simp [removeEmptied, Chain.acctOrEmpty, get]
  | some b =>
    have zero : b.lamports = 0 := by simpa [Chain.acctOrEmpty, get] using gone
    by_cases same : SameAcct (new.acctOrEmpty k) (old.acctOrEmpty k)
    · have all : (removeEmptied old new).accts k = some b := by simp [removeEmptied, get, same]
      simp [Chain.acctOrEmpty, all, zero]
    · have none_ : (removeEmptied old new).accts k = none := by simp [removeEmptied, get, same, zero]
      simp [Chain.acctOrEmpty, none_]

theorem kinds {quote : Bool} {format : UInt8} (less : format ≤ 3) :
    format + (if quote then 4 else 0) < 8 ∧ decide (4 ≤ format + (if quote then 4 else 0)) = quote ∧
      (if quote then format + (if quote then 4 else 0) - 4 else format + (if quote then 4 else 0)) = format := by
  have := UInt8.le_iff_toNat_le.mp less
  have cases : format = 0 ∨ format = 1 ∨ format = 2 ∨ format = 3 := by
    simp only [← UInt8.toNat_inj, UInt8.reduceToNat] at this ⊢
    omega
  rcases cases with rfl | rfl | rfl | rfl
  all_goals
    cases quote
    all_goals decide

theorem kind_is {d : AdapterRecord.Record} {quote : Bool} {format : UInt8} (less : format ≤ 3)
    (byte : byteArrayRead d.ix 1 = format + (if quote then 4 else 0)) : d.quote = quote ∧ d.format = format := by
  have q : d.quote = quote := by
    change decide (4 ≤ byteArrayRead d.ix 1) = quote
    rw [byte]
    exact (kinds less).2.1
  refine ⟨q, ?_⟩
  unfold AdapterRecord.Record.format
  rw [q]
  change (if quote then byteArrayRead d.ix 1 - 4 else byteArrayRead d.ix 1) = format
  rw [byte]
  exact (kinds less).2.2

theorem not_empty {ix : ByteArray} (two : byteArrayRead ix 0 = 2) : 0 < ix.size := by
  refine Nat.pos_of_ne_zero fun none_ => ?_
  unfold byteArrayRead at two
  rw [dite_eq_right (by omega)] at two
  exact absurd two (by decide)

theorem saw (d : AdapterRecord.Record) : Saw d.inputs d.c d.metas d.sg d.ix d.pid :=
  ⟨(Saw.of_inputs (n := 2) (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid) d.enough).keys,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

/-- The old conditions and the new ones are the same, for a reading of the feed. -/
theorem allowed_old {d : AdapterRecord.Record} (may : d.Allowed) {r : Reading} (reads : d.Reads r) :
    OldRecord.Allowed d.quote d.format (AdapterRecord.reader d.quote d.format) d.inputs
      ⟨d.c.slot, d.c.unixTimestamp⟩ r := by
  obtain ⟨_, _, _, writable, ⟨_, owned, size, marker⟩, flags, feed, _⟩ := may
  refine ⟨writable, owned, ?_, marker, flags, ?_⟩
  · change UInt64.ofNat d.adapter.old.data.size = _
    rw [size]
    rfl
  · unfold AdapterRecord.feedOf at feed
    unfold AdapterRecord.Record.Reads at reads
    revert feed reads
    cases d.quote
    all_goals
      intro reads feed
      exact ⟨congrArg Prod.fst feed, (congrArg (·.2.1) feed).symm, (congrArg (·.2.2) feed).symm, reads⟩

theorem allowed_new {d : AdapterRecord.Record} (long : 2 ≤ d.ix.size) (less : d.kind < 8)
    (apart : d.adapter.key ≠ d.feed.key) (live : d.adapter.old.lamports ≠ 0) {r : Reading}
    (may : OldRecord.Allowed d.quote d.format (AdapterRecord.reader d.quote d.format) d.inputs
      ⟨d.c.slot, d.c.unixTimestamp⟩ r) : d.Allowed := by
  obtain ⟨writable, owned, size, marker, flags, rest⟩ := may
  have fits : d.adapter.old.data.size = Rec.Adapter.size.toNat := by
    have small : d.adapter.old.data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (d.fits.2.1 (d.metas[0]'(Nat.lt_of_lt_of_le (by decide) d.enough))
        (List.getElem_mem _))
    exact (UInt64.toNat_ofNat_of_lt' small).symm.trans (congrArg UInt64.toNat size)
  refine ⟨long, less, apart, writable, ⟨live, owned, fits, marker⟩, flags, ?_⟩
  unfold AdapterRecord.feedOf AdapterRecord.Record.Reads
  revert rest
  cases d.quote
  all_goals
    intro rest
    exact ⟨Prod.ext rest.1 (Prod.ext rest.2.1.symm rest.2.2.1.symm), r, rest.2.2.2⟩

section
variable (page : AdapterRecord.Promises)
include page

theorem recorded {quote : Bool} {format : UInt8} (less : format ≤ 3) :
    RecordedNow quote format (AdapterRecord.reader quote format) := by
  intro dep entry c c' ms sg ix calls two byte step
  obtain ⟨progId, start, offCurve, progPda, user, pda⟩ := dep
  dsimp only at entry
  subst entry
  have made : ∃ a : Attempt Oracle.Adapter.dispatch 2 0, a.c = c ∧ a.pid = progId ∧ a.sg = sg ∧ a.ix = ix ∧
      a.metas = ms ∧ a.ok ∧ a.committed = c' ∧ a.calls = calls :=
    Attempt.ofStepAt (n := 0) step ⟨not_empty two, two⟩ (Nat.zero_le _)
  obtain ⟨a, rfl, rfl, rfl, rfl, rfl, ok, rfl, rfl⟩ := made
  have count := page.1.1 a ok
  let d : AdapterRecord.Record := { a with enough := count }
  have ok : d.ok := ok
  have may := (page.1.2 d).mp ok
  obtain ⟨r, reads, after⟩ := page.2.1 d ok
  obtain ⟨only, data, record_, quiet⟩ := page.2.2.1 d ok
  obtain ⟨q, f⟩ := kind_is (d := d) less byte
  have old := allowed_old may reads
  have size := may.2.2.2.2.1.2.2.1
  -- the adapter holds what the old page wrote
  have bytes : d.adapter.new.data = afterWrites d.adapter.old (OldRecord.written d.quote d.adapter.old.data r d.c.slot).words := by
    rw [written_is, show afterWrites _ _ = _ from DslLifecycle.contract_words_apply_data ..]
    refine all_bytes record_.2.2.1 ((DslLifecycle.applyWordsBytes_size _ _).trans size) ?_ ?_
    · exact record_.2.2.2.trans (Rec.Adapter.set_marker _ _ (Nat.le_of_eq size.symm) may.2.2.2.2.1.2.2.2).symm
    · refine Eq.trans ?_ (Rec.Adapter.readBytes_set _ _ (Nat.le_of_eq size.symm)).symm
      refine Eq.trans after ?_
      unfold puts AdapterRecord.withSide
      change _ = _
      cases d.quote
      all_goals rfl
  have now : d.committed.acctOrEmpty d.adapter.key = d.adapter.new := by
    refine (d.after_acct ok (.inl fun gone => record_.1 ?_)).symm
    change (d.after.acctOrEmpty d.adapter.key).lamports = 0
    rw [d.after_eq ok]
    exact stays_gone gone
  refine ⟨d.inputs, r, saw d, ?_, quiet, ?_⟩
  · rw [← q, ← f]
    exact old
  · rw [← q]
    refine ⟨fun p listed => ?_, fun p listed acct get => ?_, fun k acct get out => ?_, fun k out => ?_, ?_⟩
    · rw [List.mem_singleton.mp listed]
      exact may.2.2.2.2.1.2.1
    · rw [List.mem_singleton.mp listed] at get ⊢
      have held : d.adapter.old = acct := by
        change d.c.acctOrEmpty d.adapter.key = acct
        have get : d.c.accts d.adapter.key = some acct := get
        simp [Chain.acctOrEmpty, get]
      refine (there_after ok get).trans (congrArg some ?_)
      refine Eq.trans now (data.2.1.trans ?_)
      rw [bytes, ← held]
      rfl
    · have kept := only k (fun listed => out (List.mem_singleton.mpr (List.mem_singleton.mp listed)))
      refine (there_after ok get).trans (congrArg some (kept.trans ?_))
      have get : d.c.accts k = some acct := get
      simp [Chain.acctOrEmpty, get]
    · exact only k (fun listed => out (List.mem_singleton.mpr (List.mem_singleton.mp listed)))
    · obtain ⟨post, is⟩ := committed_eq ok
      change d.committed.slot = d.c.slot
      rw [is]
      rfl

theorem works {quote : Bool} {format : UInt8} (less : format ≤ 3) :
    OldRecord.Works quote format (AdapterRecord.reader quote format) := by
  intro dep entry cpi linked returns policy unlinked c ms sg ix signers fits two byte long enough unique allowed
  obtain ⟨progId, start, offCurve, progPda, user, pda⟩ := dep
  dsimp only at *
  subst entry
  let d : AdapterRecord.Record :=
    { c, pid := progId, sg, ix, metas := ms, cpi, linked, returns, enough, fits, opcode := ⟨by omega, two⟩, policy,
      unlinked }
  obtain ⟨live, r, old⟩ := allowed d.inputs (saw d)
  obtain ⟨q, f⟩ := kind_is (d := d) less byte
  have apart : d.adapter.key ≠ d.feed.key := by
    intro same
    have two : (ms.take 2).map TxAccMeta.key = [d.adapter.key, d.feed.key] := by
      refine List.ext_getElem (by simp [Nat.min_eq_left enough]) fun i hi hj => ?_
      simp only [List.getElem_map, List.getElem_take]
      match i, hj with
      | 0, _ => rfl
      | 1, _ => rfl
    rw [two, same] at unique
    exact (List.nodup_cons.mp unique).1 (List.mem_singleton.mpr rfl)
  rw [← q, ← f] at old
  have ok : d.ok := (page.1.2 d).mpr (allowed_new long
    (show byteArrayRead ix 1 < 8 from byte ▸ (kinds less).1) apart live old)
  have quiet := (page.2.2.1 d ok).2.2.2
  obtain ⟨post, run⟩ := ok
  refine ⟨_, .ours policy signers fits unlinked run ?_⟩
  unfold Attempt.calls at quiet
  rwa [run] at quiet

/-- The eight kinds, with the readers that the old page named. -/
theorem all : RecordedNow false FEED_CUSTOM (judged false (seeCustom 1)) ∧
    RecordedNow true FEED_CUSTOM (judged false (seeCustom 1)) ∧
    RecordedNow false FEED_PYTH_V2 (fun lim => pythReading lim false) ∧
    RecordedNow true FEED_PYTH_V2 (fun lim => pythReading lim true) ∧
    RecordedNow false FEED_CHAINLINK (judged false (seeChainlink 1)) ∧
    RecordedNow true FEED_CHAINLINK (judged false (seeChainlink 1)) ∧
    RecordedNow false FEED_SWITCHBOARD (judged false (seeSwitchboard 1)) ∧
    RecordedNow true FEED_SWITCHBOARD (judged false (seeSwitchboard 1)) :=
  ⟨recorded page (by decide), recorded page (by decide), recorded page (by decide), recorded page (by decide),
    recorded page (by decide), recorded page (by decide), recorded page (by decide), recorded page (by decide)⟩

theorem allWork : OldRecord.RecordWorks :=
  ⟨works page (by decide), works page (by decide), works page (by decide), works page (by decide),
    works page (by decide), works page (by decide), works page (by decide), works page (by decide)⟩

theorem example_ : OldRecord.Example := by
  intro quote format less
  obtain ⟨d, kind, ok⟩ := page.2.2.2.2.2.2.2 _ (kinds (quote := quote) less).1
  have quiet := (page.2.2.1 d ok).2.2.2
  obtain ⟨post, run⟩ := ok
  refine ⟨⟨d.pid, Oracle.Adapter.dispatch, fun _ => False, fun _ => False, fun _ => True, fun _ => True⟩,
    d.c, _, d.metas, d.sg, d.ix, rfl, d.opcode.2, kind,
    .ours d.policy (fun _ _ => .inl ⟨trivial, fun f => f⟩) d.fits d.unlinked run ?_⟩
  unfold Attempt.calls at quiet
  rwa [run] at quiet
end
end DeriveRecord

#eval LeanSVM.Verify.Hygiene.auditNamespace "DeriveRecord."
#print axioms DeriveRecord.all
#print axioms DeriveRecord.allWork
#print axioms DeriveRecord.example_
example := DeriveRecord.all Percolator.Oracles.Proofs.AdapterRecordPromises.promises
