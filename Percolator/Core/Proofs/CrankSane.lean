import Percolator.Core.Proofs.InitPortfolio
import Percolator.Core.Proofs.OpOutcomeInstances
import Percolator.Core.Proofs.SaneStep
import Percolator.Core.Proofs.Words

/-! # Ops 4, 5 and 14 keep `Sane` -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CrankSane
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslEvent
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Audit LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslTrailAndMatcher

/-- The account that changes is a market, or nothing that is counted. All the others keep what they had. -/
theorem sane_market {c c' : Chain} {pid dex m : Pubkey} (sane : Sane c pid dex)
    (size : (c.acctOrEmpty m).data.size = Market.size.toNat)
    (size' : (c'.acctOrEmpty m).data.size = Market.size.toNat ∨ (c'.acctOrEmpty m).data.size = 0)
    (others : ∀ k, k ≠ m → c'.acctOrEmpty k = c.acctOrEmpty k ∨
      ((c.acctOrEmpty k).lamports = 0 ∧ (c'.acctOrEmpty k).data.size = 0))
    (fwd : IsMarket c' pid dex m → IsMarket c pid dex m)
    (new : IsMarket c pid dex m → IsMarket c' pid dex m ∧ (c'.acctOrEmpty m).lamports ≠ 0 ∧
      (marketRec c' m).marketId = (marketRec c m).marketId ∧
      (marketRec c' m).rawBasisLong = (marketRec c m).rawBasisLong ∧
      (marketRec c' m).rawBasisShort = (marketRec c m).rawBasisShort ∧
      (marketRec c' m).totalPosPnl = (marketRec c m).totalPosPnl ∧
      (marketRec c' m).activeLegs = (marketRec c m).activeLegs ∧
      ((marketRec c m).status ≠ STATUS_RESOLVED → (marketRec c' m).status ≠ STATUS_RESOLVED) ∧
      Limits (marketRec c' m)) : Sane c' pid dex := by
  obtain ⟨sums, shapes, limits, rich⟩ := sane
  have small : ∀ {c : Chain} {k}, (c.acctOrEmpty k).data.size = Market.size.toNat → ¬ IsPortfolio c pid dex k :=
    fun s h => absurd (s.symm.trans h.2.1) (by decide)
  have empty : ∀ {c : Chain} {k}, (c.acctOrEmpty k).data.size = 0 →
      ¬ IsMarket c pid dex k ∧ ¬ IsPortfolio c pid dex k := fun s =>
    ⟨fun h => absurd (s.symm.trans h.2.1) (by decide), fun h => absurd (s.symm.trans h.2.1) (by decide)⟩
  have notPfl : ¬ IsPortfolio c pid dex m := small size
  have notPfl' : ¬ IsPortfolio c' pid dex m := size'.elim small fun s => (empty s).2
  -- an account other than `m` that is a record before or after is the same record both times
  have kept : ∀ k, k ≠ m → (IsMarket c pid dex k ∨ IsPortfolio c pid dex k) ∨
      (IsMarket c' pid dex k ∨ IsPortfolio c' pid dex k) → c'.acctOrEmpty k = c.acctOrEmpty k := fun k ne h => by
    rcases others k ne with same | ⟨broke, gone⟩
    · exact same
    rcases h with h | h
    · exact absurd broke (rich k h)
    · exact h.elim (fun h => absurd h (empty gone).1) (fun h => absurd h (empty gone).2)
  have records : ∀ k, c'.acctOrEmpty k = c.acctOrEmpty k → marketRec c' k = marketRec c k ∧
      (IsMarket c' pid dex k ↔ IsMarket c pid dex k) ∧ (IsPortfolio c' pid dex k ↔ IsPortfolio c pid dex k) ∧
      positions c' k = positions c k := fun k e => by
    simp only [marketRec, IsMarket, IsPortfolio, portfolioRec, positions, e, and_self]
  have portfolio : ∀ p, IsPortfolio c' pid dex p → IsPortfolio c pid dex p ∧ c'.acctOrEmpty p = c.acctOrEmpty p :=
    fun p h => by
      have ne : p ≠ m := fun e => notPfl' (e ▸ h)
      have same := kept p ne (.inr (.inr h))
      exact ⟨(records p same).2.2.1.mp h, same⟩
  have market : ∀ k, IsMarket c' pid dex k → IsMarket c pid dex k ∧
      (marketRec c' k).marketId = (marketRec c k).marketId ∧
      (marketRec c' k).rawBasisLong = (marketRec c k).rawBasisLong ∧
      (marketRec c' k).rawBasisShort = (marketRec c k).rawBasisShort ∧
      (marketRec c' k).totalPosPnl = (marketRec c k).totalPosPnl ∧
      (marketRec c' k).activeLegs = (marketRec c k).activeLegs ∧ Limits (marketRec c' k) := fun k h => by
    by_cases e : k = m
    · subst e
      have old := fwd h
      obtain ⟨_, _, a, b, c1, d, e1, _, lim⟩ := new old
      exact ⟨old, a, b, c1, d, e1, lim⟩
    have same := kept k e (.inr (.inl h))
    have old := (records k same).2.1.mp h
    rw [(records k same).1]
    exact ⟨old, rfl, rfl, rfl, rfl, rfl, limits k old⟩
  have forward : ∀ k, IsMarket c pid dex k → IsMarket c' pid dex k ∧
      (marketRec c' k).marketId = (marketRec c k).marketId ∧
      ((marketRec c k).status ≠ STATUS_RESOLVED → (marketRec c' k).status ≠ STATUS_RESOLVED) := fun k h => by
    by_cases e : k = m
    · subst e
      obtain ⟨a, _, b, _, _, _, _, s, _⟩ := new h
      exact ⟨a, b, s⟩
    have same := kept k e (.inl (.inl h))
    rw [(records k same).1]
    exact ⟨(records k same).2.1.mpr h, rfl, id⟩
  refine ⟨fun ps once all k hk => ?_, fun p hp => ?_, fun k hk => (market k hk).2.2.2.2.2.2, fun k hk => ?_⟩
  · obtain ⟨old, _, b, c1, d, e1, _⟩ := market k hk
    have held : ∀ f, heldIn c' ps k f = heldIn c ps k f := fun f => by
      unfold heldIn
      refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      rw [(records p (portfolio p (all p hp)).2).2.2.2]
    simp only [held, b, c1, d, e1]
    exact sums ps once (fun p hp => (portfolio p (all p hp)).1) k old
  · obtain ⟨old, same⟩ := portfolio p hp
    obtain ⟨exact_, free, once, each⟩ := shapes p old
    rw [same, (records p same).2.2.2]
    refine ⟨exact_, free, once, fun x hx => ?_⟩
    obtain ⟨a, b, c1, c2, c3, c4⟩ := each x hx
    obtain ⟨a', id_, live⟩ := forward _ a
    exact ⟨a', b.trans id_.symm, c1, c2, c3, fun ne => live (c4 ne)⟩
  · by_cases e : k = m
    · subst e
      rcases hk with h | h
      · exact (new (fwd h)).2.1
      · exact absurd h notPfl'
    have same := kept k e (.inr hk)
    rw [same]
    exact rich k (hk.imp (records k same).2.1.mp (records k same).2.2.1.mp)

/-! ## Reading past a store -/

theorem u32_same (a b : ByteArray) (p : Nat) (h : ∀ j < 4, byteArrayRead a (p + j) = byteArrayRead b (p + j)) :
    byteArrayReadU32 a p = byteArrayReadU32 b p := by
  have h0 : byteArrayRead a p = byteArrayRead b p := h 0 (by decide)
  simp only [byteArrayReadU32, h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem u64_same (a b : ByteArray) (p : Nat) (h : ∀ j < 8, byteArrayRead a (p + j) = byteArrayRead b (p + j)) :
    byteArrayReadU64 a p = byteArrayReadU64 b p := by
  have lo := u32_same a b p fun j hj => h j (by omega)
  have hi := u32_same a b (p + 4) fun j hj => by
    rw [Nat.add_assoc]
    exact h (4 + j) (by omega)
  simp only [byteArrayReadU64, lo, hi]

theorem pubkey_same (a b : ByteArray) (p : Nat) (h : ∀ j < 32, byteArrayRead a (p + j) = byteArrayRead b (p + j)) :
    byteArrayReadPubkey a p = byteArrayReadPubkey b p := by
  have w : ∀ o, o + 8 ≤ 32 → byteArrayReadU64 a (p + o) = byteArrayReadU64 b (p + o) := fun o ho =>
    u64_same a b (p + o) fun j hj => by
      rw [Nat.add_assoc]
      exact h (o + j) (by omega)
  have w0 : byteArrayReadU64 a p = byteArrayReadU64 b p := w 0 (by decide)
  simp only [byteArrayReadPubkey, w0, w 8 (by decide), w 16 (by decide), w 24 (by decide)]

/-- The data of the account that a list of words is stored in. -/
theorem words_data (k : Pubkey) : ∀ (fs : Contract.Words) (db : AccountDb),
    ((Contract.words k fs).apply db k).data =
      fs.foldl (fun d f => patch d f.1.toNat (u64ToLeBytes f.2)) (db k).data := by
  intro fs
  induction fs with
  | nil => exact fun _ => rfl
  | cons f fs ih =>
    intro db
    refine (ih ((Contract.store k f.1.toNat (u64ToLeBytes f.2)).apply db)).trans ?_
    rw [List.foldl_cons]
    refine congrArg (List.foldl _ · fs) ?_
    simp [Contract.apply]

/-! ## Accounts that a passing call does not name in its footprint -/

theorem untouched {n : Nat} {op : UInt8} {roles : Fin n → DupRole} {lenOk : Nat → Prop} {minLen : Nat}
    {model : Query.Inputs (Fin n) → UInt64 → Contract} {slotOf : Chain → UInt64}
    {fp : Query.Inputs (Fin n) → FieldFootprint} (h : CoreOpOutcome op roles model slotOf lenOk minLen fp)
    (t : OpTx n op roles lenOk) (hp : t.Passes) (k : Pubkey) (out : k ∉ (fp t.inputs).keys) :
    (runCore t.c t.pid t.ms t.sg t.ix).acctOrEmpty k = t.c.acctOrEmpty k ∨
      ((t.c.acctOrEmpty k).lamports = 0 ∧ ((runCore t.c t.pid t.ms t.sg t.ix).acctOrEmpty k).data.size = 0) := by
  have post : (runCore t.c t.pid t.ms t.sg t.ix).accts k = _ := congrFun (h.exact_effect t hp) k
  simp only [Contract.commit, apply_untouched (h.2.2.2 _ _) _ out] at post
  unfold Chain.acctOrEmpty
  rw [post]
  cases metaIsWritable t.ms k with
  | false => exact .inl rfl
  | true =>
    cases found : t.c.accts k with
    | none => exact .inl (by simp [Chain.acctOrEmpty, found])
    | some a =>
      simp only [ite_true, Chain.acctOrEmpty, found, beq_iff_eq]
      by_cases zero : a.lamports = 0
      · exact .inr ⟨zero, by rw [ite_eq_left zero]; rfl⟩
      · exact .inl (by rw [ite_eq_right zero])

theorem scalar_bind {α β : Type} {a : Query.Scalar α} {f : α → Query.Scalar β} {r : β}
    (h : (a >>= f).eval = .ok r) : ∃ v, a.eval = .ok v ∧ (f v).eval = .ok r := by
  rw [Query.Scalar.eval_bind] at h
  cases ha : a.eval with
  | error e =>
    rw [ha] at h
    cases h
  | ok v =>
    rw [ha] at h
    exact ⟨v, rfl, h⟩

/-! ## Op 14 -/

/-- Word 0 of a market with the status byte replaced. -/
def windDownWord (w0 : UInt64) : UInt64 :=
  (w0 &&& ~~~((0xFF : UInt64) <<< (Market.statusOff * 8))) |||
    (STATUS_WINDDOWN.toUInt64 <<< (Market.statusOff * 8))

theorem windDownWord_magic (w0 : UInt64) : (windDownWord w0).toUInt32 = w0.toUInt32 := by
  unfold windDownWord
  rw [show ~~~((0xFF : UInt64) <<< (Market.statusOff * 8)) = 0xFFFFFF00FFFFFFFF by decide,
    show STATUS_WINDDOWN.toUInt64 <<< (Market.statusOff * 8) = STATUS_WINDDOWN.toUInt64 <<< 32 by decide,
    UInt64.toUInt32_or, UInt64.toUInt32_and,
    show (0xFFFFFF00FFFFFFFF : UInt64).toUInt32 = -1 by decide,
    show (STATUS_WINDDOWN.toUInt64 <<< 32).toUInt32 = 0 by decide]
  simp

theorem keeps_read {d d' : ByteArray} {p n : Nat}
    (h : ∀ j, p ≤ j → j < p + n → byteArrayRead d' j = byteArrayRead d j) :
    ∀ j < n, byteArrayRead d' (p + j) = byteArrayRead d (p + j) := fun j hj => h _ (by omega) (by omega)

theorem windDownWord_status (w0 : UInt64) : ((windDownWord w0) >>> 32).toUInt8 = STATUS_WINDDOWN := by
  unfold windDownWord
  rw [show ~~~((0xFF : UInt64) <<< (Market.statusOff * 8)) = 0xFFFFFF00FFFFFFFF by decide,
    show STATUS_WINDDOWN.toUInt64 <<< (Market.statusOff * 8) = STATUS_WINDDOWN.toUInt64 <<< 32 by decide,
    UInt64.shiftRight_or, UInt64.shiftRight_and,
    show (0xFFFFFF00FFFFFFFF : UInt64) >>> 32 = 0xFFFFFF00 by decide,
    show (STATUS_WINDDOWN.toUInt64 <<< 32) >>> 32 = STATUS_WINDDOWN.toUInt64 by decide,
    UInt64.toUInt8_or, UInt64.toUInt8_and, show (0xFFFFFF00 : UInt64).toUInt8 = 0 by decide]
  simp [STATUS_WINDDOWN]

theorem windDownWord_high (w0 : UInt64) : (windDownWord w0) >>> 48 = w0 >>> 48 := by
  unfold windDownWord
  rw [show ~~~((0xFF : UInt64) <<< (Market.statusOff * 8)) = 0xFFFFFF00FFFFFFFF by decide,
    show STATUS_WINDDOWN.toUInt64 <<< (Market.statusOff * 8) = STATUS_WINDDOWN.toUInt64 <<< 32 by decide,
    UInt64.shiftRight_or, show (STATUS_WINDDOWN.toUInt64 <<< 32) >>> 48 = 0 by decide]
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have mask : ∀ j < 64, 40 ≤ j → (0xFFFFFF00FFFFFFFF : UInt64).toBitVec.getLsbD j = true := by decide
  by_cases h : 48 + i < 64
  · simp [h]
    intro _
    exact mask (48 + i) h (by omega)
  · simp [h, BitVec.getLsbD_of_ge _ (48 + i) (by omega : 64 ≤ 48 + i)]

theorem windDownWord_top (w0 : UInt64) : (windDownWord w0) >>> 56 = w0 >>> 56 := by
  have h : ∀ w : UInt64, w >>> 56 = (w >>> 48) >>> 8 := fun w => by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp
  rw [h, windDownWord_high, ← h]

theorem byte6 (d : ByteArray) : ((byteArrayReadU64 d 0) >>> 48).toUInt8 = byteArrayRead d 6 := by
  have h := congrArg (·[6]?) (Words.u64_bytes d 0)
  exact Option.some.inj h

theorem byte7 (d : ByteArray) : ((byteArrayReadU64 d 0) >>> 56).toUInt8 = byteArrayRead d 7 := by
  have h := congrArg (·[7]?) (Words.u64_bytes d 0)
  exact Option.some.inj h

open LeanSVM.Verify.Query in
/-- Op 14: the market in the only account starts to wind down. -/
theorem windDown_sane (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (fits : AgaveTxBounds c ms sg ix) (isOp : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown)
    (ok : coreOk c pid ms sg ix = true) (dex : Pubkey) (sane : Sane c pid dex) :
    Sane (runCore c pid ms sg ix) pid dex := by
  have len : 1 ≤ ms.length := Nat.le_of_not_lt fun short =>
    Bool.false_ne_true ((startWindDown_opOutcome.2.2.1 _ _ _ _ _ fits isOp.1 isOp.2 short).1.symm.trans ok)
  have setup : PrefixWithDup 1 (distinct 1) c ms sg ix pid := by
    refine .ofStrict ⟨fits, ?_⟩ len
    cases ms with
    | nil => exact List.nodup_nil
    | cons a rest => simp
  let t : OpTx 1 IxOp.startWindDown (distinct 1) (fun m => 1 ≤ m) :=
    ⟨c, pid, ms, sg, ix, len, setup, isOp.1, isOp.2⟩
  have passes : t.Passes := ok
  obtain ⟨fs, ev, ran⟩ := (Percolator.Verify.WindDown.updateEv_enabled
    startWindDown_safe _ _).mp ((startWindDown_opOutcome.passes_iff t).mp passes)
  obtain ⟨m, at_⟩ : ∃ m, t.inputs.key 0 = m := ⟨_, rfl⟩
  -- what ran
  have facts : (∀ q ∈ startWindDownHandler.specs, q.2.Sat t.inputs q.1) ∧
      (c.acctOrEmpty m).data.size = Market.size.toNat ∧
      fs = [(Market.magicOff, windDownWord (byteArrayReadU64 (c.acctOrEmpty m).data 0))] := by
    rw [UpdateEv.eval_ok_iff] at ran
    obtain ⟨_, a, got, b, computed, words, _⟩ := ran
    obtain ⟨sat, _, read⟩ := (VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ _ _).mp got
    svm_query_ok [startWindDownHandler, Query.pure] at read
    obtain ⟨sz, _, rfl⟩ := read
    have acct : t.inputs.acct 0 = c.acctOrEmpty m := by
      rw [← at_]
      rfl
    have size : (c.acctOrEmpty m).data.size = Market.size.toNat := by
      have small : (c.acctOrEmpty m).data.size < 2 ^ 64 := by
        have mem : ms[0]'(Nat.lt_of_lt_of_le (by decide : 0 < 1) len) ∈ ms := List.getElem_mem _
        have h := fits.2.1 _ mem
        have k : (ms[0]'(Nat.lt_of_lt_of_le (by decide : 0 < 1) len)).key = m := at_
        rw [k] at h
        omega
      change UInt64.ofNat (c.acctOrEmpty (t.inputs.key 0)).data.size = Market.size at sz
      rw [at_] at sz
      have h := congrArg UInt64.toNat sz
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at h
      exact h
    refine ⟨sat, size, ?_⟩
    change (Query.Scalar.eval _) = .ok b at computed
    have value : b = windDownWord (byteArrayReadU64 (c.acctOrEmpty m).data 0) := by
      dsimp only [VerifiedHandlerEv.toUpdateEv, startWindDownHandler] at computed
      obtain ⟨_, _, computed⟩ := scalar_bind computed
      rw [← at_]
      exact (Except.ok.inj computed).symm
    rw [← words, value]
    rfl
  obtain ⟨sat, size, rfl⟩ := facts
  have spec := sat (0, marketSpec) (by simp [startWindDownHandler])
  have writable : metaIsWritable ms m = true := at_ ▸ spec.writable rfl
  have magic : byteArrayReadU32 (c.acctOrEmpty m).data Market.magicOff.toNat = MAGIC_MARKET :=
    at_ ▸ spec.tag Market.magicOff MAGIC_MARKET rfl
  -- what was written
  have post : (runCore c pid ms sg ix).accts m =
      (Contract.words m [(Market.magicOff, windDownWord (byteArrayReadU64 (c.acctOrEmpty m).data 0))]).commit
        ⟨pid, ms, sg⟩ c m := by
    have h := congrFun (startWindDown_opOutcome.exact_effect t passes) m
    change (runCore c pid ms sg ix).accts m = (Query.Update.contract (t.inputs.key 0)
      (match startWindDownHandler.toUpdateEv.eval t.inputs c.slot with
        | .error e => .error e | .ok (fs, _) => .ok fs)).commit ⟨pid, ms, sg⟩ c m at h
    rw [show startWindDownHandler.toUpdateEv.eval t.inputs c.slot = _ from ran, at_] at h
    exact h
  have others : ∀ k, k ≠ m → (runCore c pid ms sg ix).acctOrEmpty k = c.acctOrEmpty k ∨
      ((c.acctOrEmpty k).lamports = 0 ∧ ((runCore c pid ms sg ix).acctOrEmpty k).data.size = 0) := fun k ne =>
    untouched startWindDown_opOutcome t passes k (by
      simp only [targetFootprint, List.mem_singleton]
      intro e
      exact ne (e.trans at_))
  obtain ⟨data, kept⟩ : ∃ data, data = patch (c.acctOrEmpty m).data 0
      (u64ToLeBytes (windDownWord (byteArrayReadU64 (c.acctOrEmpty m).data 0))) := ⟨_, rfl⟩
  have result : (runCore c pid ms sg ix).accts m =
      if (c.acctOrEmpty m).lamports = 0 then none else some { c.acctOrEmpty m with data := data } := by
    have whole : ((Contract.words m [(Market.magicOff,
        windDownWord (byteArrayReadU64 (c.acctOrEmpty m).data 0))]).apply c.acctOrEmpty m) =
        { c.acctOrEmpty m with data := data } := by
      rw [kept]
      simp only [Contract.words, Contract.apply, ite_true]
      rfl
    rw [post]
    simp only [Contract.commit, writable, ite_true, whole, beq_iff_eq]
  have present : (c.acctOrEmpty m).lamports ≠ 0 →
      (runCore c pid ms sg ix).acctOrEmpty m = { c.acctOrEmpty m with data := data } := fun live =>
    InitPortfolio.lookup_some (result.trans (ite_eq_right live))
  have absent : (c.acctOrEmpty m).lamports = 0 → ((runCore c pid ms sg ix).acctOrEmpty m).data.size = 0 :=
    fun zero => by
      have none_ : (runCore c pid ms sg ix).accts m = none := result.trans (ite_eq_left zero)
      unfold Chain.acctOrEmpty
      rw [none_]
      rfl
  have size2 : data.size = Market.size.toNat := by
    rw [kept, patch_size]
    exact size
  have same : ∀ j, 8 ≤ j → byteArrayRead data j = byteArrayRead (c.acctOrEmpty m).data j := fun j hj => by
    rw [kept]
    by_cases inside : j < (c.acctOrEmpty m).data.size
    · rw [patch_byte inside, ite_eq_left (Nat.zero_le _), List.getElem?_eq_none (by
        change 8 ≤ j - 0
        omega)]
      unfold byteArrayRead
      rw [dite_eq_left inside]
      rfl
    · unfold byteArrayRead
      rw [dite_eq_right (by rw [patch_size]; exact inside), dite_eq_right inside]
  have magic' : byteArrayReadU32 data 0 = byteArrayReadU32 (c.acctOrEmpty m).data 0 := by
    have fit : 0 + 8 ≤ (c.acctOrEmpty m).data.size := by
      rw [size]
      decide
    have whole : byteArrayReadU64 data 0 = windDownWord (byteArrayReadU64 (c.acctOrEmpty m).data 0) := by
      rw [kept]
      exact Contract.byteArrayReadU64_patch_u64 fit
    have low : ∀ d : ByteArray, (byteArrayReadU64 d 0).toUInt32 = byteArrayReadU32 d 0 := fun d => by
      unfold byteArrayReadU64
      apply UInt32.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi]
    rw [← low, ← low, whole, windDownWord_magic]
  have status : byteArrayRead data 4 = STATUS_WINDDOWN := by
    have inside : 4 < (c.acctOrEmpty m).data.size := by
      rw [size]
      decide
    rw [kept, patch_byte inside, ite_eq_left (Nat.zero_le _)]
    exact windDownWord_status _
  refine sane_market (m := m) sane size ?_ others ?_ ?_
  · by_cases zero : (c.acctOrEmpty m).lamports = 0
    · exact .inr (absent zero)
    · rw [present zero]
      exact .inl size2
  · intro h
    have live : (c.acctOrEmpty m).lamports ≠ 0 := fun zero =>
      absurd ((absent zero).symm.trans h.2.1) (by decide)
    unfold IsMarket marketRec at h ⊢
    rw [present live] at h
    refine ⟨h.1, size, magic, ?_⟩
    have d : byteArrayReadPubkey data Market.dexOff.toNat =
        byteArrayReadPubkey (c.acctOrEmpty m).data Market.dexOff.toNat :=
      pubkey_same _ _ _ (keeps_read fun j lo _ => same j (by
        have : Market.dexOff.toNat = 16 := by decide
        omega))
    exact d.symm.trans h.2.2.2
  · intro h
    have live : (c.acctOrEmpty m).lamports ≠ 0 := sane.2.2.2 m (.inl h)
    have now : (runCore c pid ms sg ix).acctOrEmpty m = { c.acctOrEmpty m with data := data } := present live
    have w : ∀ p, 8 ≤ p → byteArrayReadU64 data p = byteArrayReadU64 (c.acctOrEmpty m).data p := fun p hp =>
      u64_same _ _ _ (keeps_read fun j lo _ => same j (by omega))
    have d : byteArrayReadPubkey data 16 = byteArrayReadPubkey (c.acctOrEmpty m).data 16 :=
      pubkey_same _ _ _ (keeps_read fun j lo _ => same j (by omega))
    have old := sane.2.2.1 m h
    have stat : (marketRec (runCore c pid ms sg ix) m).status = STATUS_WINDDOWN := by
      unfold marketRec
      rw [now]
      exact status
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
    · unfold IsMarket marketRec
      rw [now]
      exact ⟨h.1, size2, magic'.trans h.2.2.1, d.trans h.2.2.2⟩
    · rw [now]
      exact live
    all_goals try
      (unfold marketRec
       rw [now]
       exact w _ (by decide))
    · rw [stat]
      decide
    · have high : ∀ j, j = 6 ∨ j = 7 → byteArrayRead data j = byteArrayRead (c.acctOrEmpty m).data j := by
        intro j hj
        have inside : j < (c.acctOrEmpty m).data.size := by
          rw [size]
          show j < 464
          omega
        have kept_ : (windDownWord (byteArrayReadU64 (c.acctOrEmpty m).data 0)) >>> 48 =
            (byteArrayReadU64 (c.acctOrEmpty m).data 0) >>> 48 := windDownWord_high _
        have kept' : (windDownWord (byteArrayReadU64 (c.acctOrEmpty m).data 0)) >>> 56 =
            (byteArrayReadU64 (c.acctOrEmpty m).data 0) >>> 56 := windDownWord_top _
        rw [kept, patch_byte inside, ite_eq_left (Nat.zero_le _)]
        rcases hj with rfl | rfl
        · change ((windDownWord (byteArrayReadU64 (c.acctOrEmpty m).data 0)) >>> 48).toUInt8 = _
          rw [kept_]
          exact byte6 _
        · change ((windDownWord (byteArrayReadU64 (c.acctOrEmpty m).data 0)) >>> 56).toUInt8 = _
          rw [kept']
          exact byte7 _
      have cap : byteArrayReadU16 data 6 = byteArrayReadU16 (c.acctOrEmpty m).data 6 := by
        unfold byteArrayReadU16
        rw [high 6 (.inl rfl), high (6 + 1) (.inr rfl)]
      have cap' : byteArrayReadU16 data Market.maxFrontBpsOff.toNat =
          byteArrayReadU16 (c.acctOrEmpty m).data Market.maxFrontBpsOff.toNat := cap
      unfold Limits at old ⊢
      rw [stat]
      unfold marketRec at old ⊢
      rw [now]
      unfold Market.readBytes at old ⊢
      dsimp only at old ⊢
      simp (disch := decide) only [w, cap']
      exact ⟨fun h => absurd h (by decide), old.2⟩

end Percolator.Core.Proofs.CrankSane
