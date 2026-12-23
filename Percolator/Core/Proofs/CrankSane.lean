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

theorem scalar_require {p : Bool} {e : UInt64} {u : Unit} (h : (Query.Scalar.require p e).eval = .ok u) :
    p = true := by
  change (if p = true then Except.ok () else Except.error e) = Except.ok u at h
  cases hp : p with
  | false => simp [hp] at h
  | true => rfl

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
  · simp [BitVec.getLsbD_of_ge _ (48 + i) (by omega : 64 ≤ 48 + i)]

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

/-! ## Op 4 -/

/-- A byte outside every stored word keeps its value. -/
theorem stores_byte : ∀ (fs : Contract.Words) (d : ByteArray) (j : Nat),
    (∀ f ∈ fs, j < f.1.toNat ∨ f.1.toNat + 8 ≤ j) →
    byteArrayRead (fs.foldl (fun d f => patch d f.1.toNat (u64ToLeBytes f.2)) d) j = byteArrayRead d j := by
  intro fs
  induction fs with
  | nil => exact fun _ _ _ => rfl
  | cons f fs ih =>
    intro d j out
    rw [List.foldl_cons, ih _ j fun g hg => out g (List.mem_cons_of_mem _ hg)]
    have here := out f List.mem_cons_self
    by_cases inside : j < d.size
    · rw [patch_byte inside]
      split
      · rename_i le
        rw [List.getElem?_eq_none (by
          change 8 ≤ j - f.1.toNat
          omega)]
        unfold byteArrayRead
        rw [dite_eq_left inside]
        rfl
      · unfold byteArrayRead
        rw [dite_eq_left inside]
    · unfold byteArrayRead
      rw [dite_eq_right (by rw [patch_size]; exact inside), dite_eq_right inside]

/-- The premium stays within 100 percent of its neutral value. -/
theorem premium_in (empty : Bool) (cfg dt stored : UInt64)
    (old : PREM_ZERO.toNat ≤ stored.toNat + 10 ^ 6 ∧ stored.toNat ≤ PREM_ZERO.toNat + 10 ^ 6) :
    PREM_ZERO.toNat ≤ (oraclePremiumPure empty cfg dt stored).toNat + 10 ^ 6 ∧
      (oraclePremiumPure empty cfg dt stored).toNat ≤ PREM_ZERO.toNat + 10 ^ 6 := by
  have neutral : PREM_ZERO.toNat ≤ PREM_ZERO.toNat + 10 ^ 6 ∧ PREM_ZERO.toNat ≤ PREM_ZERO.toNat + 10 ^ 6 :=
    ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  unfold oraclePremiumPure
  dsimp only
  generalize hs : (cfg >>> 48) &&& 0xFFFF = slots
  have small : slots.toNat ≤ 65535 := by
    rw [← hs, UInt64.toNat_and]
    exact Nat.and_le_right
  split
  · exact neutral
  split
  · exact old
  split
  · exact neutral
  rename_i _ open_ mid
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at open_ mid
  have lt : dt.toNat < slots.toNat := by
    have h := mid.1
    rw [ge_iff_le, UInt64.le_iff_toNat_le] at h
    omega
  have left : (slots - dt).toNat = slots.toNat - dt.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt lt))
  have pos : 0 < slots.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) lt
  -- the part of a distance that is left
  have part : ∀ x : UInt64, x.toNat ≤ 10 ^ 6 → (x * (slots - dt) / slots).toNat ≤ x.toNat := fun x hx => by
    have room : x.toNat * (slots.toNat - dt.toNat) < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul hx (Nat.le_trans (Nat.sub_le _ _) small)) (by decide)
    rw [UInt64.toNat_div, UInt64.toNat_mul, left, Nat.mod_eq_of_lt room]
    exact Nat.div_le_of_le_mul (by
      rw [Nat.mul_comm slots.toNat]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have zero : PREM_ZERO.toNat = 2 ^ 62 := by decide
  split
  · rename_i above
    rw [ge_iff_le, UInt64.le_iff_toNat_le] at above
    have d : (stored - PREM_ZERO).toNat = stored.toNat - PREM_ZERO.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr above)
    have h := part (stored - PREM_ZERO) (by omega)
    have add : (PREM_ZERO + (stored - PREM_ZERO) * (slots - dt) / slots).toNat =
        PREM_ZERO.toNat + ((stored - PREM_ZERO) * (slots - dt) / slots).toNat := by
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  · rename_i below
    rw [ge_iff_le, UInt64.le_iff_toNat_le] at below
    have d : (PREM_ZERO - stored).toNat = PREM_ZERO.toNat - stored.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    have h := part (PREM_ZERO - stored) (by omega)
    have sub : (PREM_ZERO - (PREM_ZERO - stored) * (slots - dt) / slots).toNat =
        PREM_ZERO.toNat - ((PREM_ZERO - stored) * (slots - dt) / slots).toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    omega

theorem notional_ok (most price : UInt64) {e : UInt64} {u : Unit}
    (h : (DslBranch.condScalar (decide (most > 0))
      (DslArith.mulDivCeil most price POS_SCALE >>= fun q => Query.Scalar.require (decide (q ≤ MAX_MKT_NOTIONAL)) e)
      (Query.Scalar.pure ())).eval = .ok u) :
    most.toNat * price.toNat ≤ MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat := by
  rcases Nat.eq_zero_or_pos most.toNat with none_ | some_
  · rw [none_, Nat.zero_mul]
    exact Nat.zero_le _
  have z : most > 0 := UInt64.lt_iff_toNat_lt.mpr some_
  rw [show decide (most > 0) = true from decide_eq_true z] at h
  change (DslArith.mulDivCeil most price POS_SCALE >>=
    fun q => Query.Scalar.require (decide (q ≤ MAX_MKT_NOTIONAL)) e).eval = .ok u at h
  obtain ⟨q, ceil, le⟩ := scalar_bind h
  have le := of_decide_eq_true (scalar_require le)
  change (if POS_SCALE ≠ 0 ∧ (most.toNat * price.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64 then
    Except.ok (UInt64.ofNat ((most.toNat * price.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat))
    else Except.error Err.arithmeticOverflow) = Except.ok q at ceil
  split at ceil
  · rename_i fit
    have value : q.toNat = (most.toNat * price.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat := by
      rw [← Except.ok.inj ceil, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit.2]
    rw [UInt64.le_iff_toNat_le, value] at le
    have scale : POS_SCALE.toNat = 1000000 := by decide
    rw [scale] at le ⊢
    omega
  · cases ceil

open LeanSVM.Verify.Query in
/-- Op 4: the signer of the price sets it. -/
theorem oracle_sane (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (fits : AgaveTxBounds c ms sg ix) (isOp : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.updateOracle)
    (ok : coreOk c pid ms sg ix = true) (dex : Pubkey) (sane : Sane c pid dex) :
    Sane (runCore c pid ms sg ix) pid dex := by
  have len : 2 ≤ ms.length := Nat.le_of_not_lt fun short =>
    Bool.false_ne_true ((updateOracle_opOutcome.2.2.1 _ _ _ _ _ fits isOp.1 isOp.2 short).1.symm.trans ok)
  have apart : ¬ DupViolates (distinct 2) ms := fun h =>
    Bool.false_ne_true ((updateOracle_opOutcome.2.1 _ _ _ _ _ fits isOp.1 isOp.2 len h).1.symm.trans ok)
  have setup : PrefixWithDup 2 (distinct 2) c ms sg ix pid :=
    .ofStrict ⟨fits, Classical.byContradiction fun h => apart (dupViolates_iff_aliased_distinct.mpr ⟨len, h⟩)⟩ len
  let t : OpTx 2 IxOp.updateOracle (distinct 2) (fun m => 2 ≤ m) :=
    ⟨c, pid, ms, sg, ix, len, setup, isOp.1, isOp.2⟩
  have passes : t.Passes := ok
  obtain ⟨fs, ev, ran⟩ := (Percolator.Verify.WindDown.updateEv_enabled
    Percolator.Verify.AbstractSimpleSpecs.updateOracle_safe _ _).mp ((updateOracle_opOutcome.passes_iff t).mp passes)
  obtain ⟨m, at_⟩ : ∃ m, t.inputs.key 0 = m := ⟨_, rfl⟩
  obtain ⟨old, held⟩ : ∃ old, old = (c.acctOrEmpty m).data := ⟨_, rfl⟩
  -- what ran
  have facts : (∀ q ∈ updateOracleHandler.specs, q.2.Sat t.inputs q.1) ∧ old.size = Market.size.toNat ∧
      ∃ kL kS price, fs = (Writes.nil |>.put Market.kLongOff kL |>.put Market.kShortOff kS
          |>.put Market.premiumEwmaOff (oraclePremiumPure
              (byteArrayReadU64 old Market.oiLongOff.toNat == 0 &&
                byteArrayReadU64 old Market.oiShortOff.toNat == 0 &&
                byteArrayReadU64 old Market.rawBasisLongOff.toNat == 0 &&
                byteArrayReadU64 old Market.rawBasisShortOff.toNat == 0)
              (byteArrayReadU64 old Market.fundingCfgOff.toNat)
              (c.slot - byteArrayReadU64 old Market.lastOracleSlotOff.toNat)
              (byteArrayReadU64 old Market.premiumEwmaOff.toNat))
          |>.put Market.markPriceOff price |>.put Market.lastOracleSlotOff c.slot).words ∧
        0 < price ∧ price ≤ MAX_PRICE ∧
        (max (byteArrayReadU64 old Market.oiLongOff.toNat).toNat
          (byteArrayReadU64 old Market.oiShortOff.toNat).toNat) * price.toNat ≤
            MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat := by
    rw [UpdateEv.eval_ok_iff] at ran
    obtain ⟨_, a, got, b, computed, words, _⟩ := ran
    obtain ⟨sat, _, read⟩ := (VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ _ _).mp got
    svm_query_ok [updateOracleHandler, Query.pure] at read
    obtain ⟨sz, _, _, rfl⟩ := read
    have acct : t.inputs.acct 0 = c.acctOrEmpty m := by
      rw [← at_]
      rfl
    have size : old.size = Market.size.toNat := by
      have small : (c.acctOrEmpty m).data.size < 2 ^ 64 := by
        have mem : ms[0]'(Nat.lt_of_lt_of_le (by decide : 0 < 2) len) ∈ ms := List.getElem_mem _
        have h := fits.2.1 _ mem
        have k : (ms[0]'(Nat.lt_of_lt_of_le (by decide : 0 < 2) len)).key = m := at_
        rw [k] at h
        omega
      change UInt64.ofNat (c.acctOrEmpty (t.inputs.key 0)).data.size = Market.size at sz
      rw [at_] at sz
      have h := congrArg UInt64.toNat sz
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at h
      rw [held]
      exact h
    refine ⟨sat, size, ?_⟩
    dsimp only [VerifiedHandlerEv.toUpdateEv, updateOracleHandler, oracleCompute] at computed words
    have acct' : (Query.inputs t.c t.ms t.sg t.ix t.pid (resolvedSlotIdx (distinct 2) t.ms t.setup.lenLe)).acct 0 =
        c.acctOrEmpty m := acct
    rw [acct', ← held] at computed
    obtain ⟨_, _, computed⟩ := scalar_bind computed
    obtain ⟨_, price, computed⟩ := scalar_bind computed
    obtain ⟨_, _, computed⟩ := scalar_bind computed
    obtain ⟨_, notional, computed⟩ := scalar_bind computed
    obtain ⟨dK, _, computed⟩ := scalar_bind computed
    obtain ⟨g, _, computed⟩ := scalar_bind computed
    obtain ⟨l, _, computed⟩ := scalar_bind computed
    obtain ⟨kL, _, computed⟩ := scalar_bind computed
    obtain ⟨kS, _, computed⟩ := scalar_bind computed
    cases computed
    have p := scalar_require price
    simp only [Bool.and_eq_true, decide_eq_true_eq] at p
    refine ⟨kL, kS, _, words.symm, p.1, p.2, ?_⟩
    have h := notional_ok _ _ notional
    have pick : ∀ x y : UInt64, (if x > y then x else y).toNat = max x.toNat y.toNat := fun x y => by
      split
      · rename_i gt
        rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at gt
        omega
      · rename_i le
        rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at le
        omega
    rw [pick] at h
    exact h
  obtain ⟨sat, size, kL, kS, price, rfl, pos, cap, notional⟩ := facts
  have spec := sat (0, marketSpec) (by simp [updateOracleHandler])
  have writable : metaIsWritable ms m = true := at_ ▸ spec.writable rfl
  have magic : byteArrayReadU32 old Market.magicOff.toNat = MAGIC_MARKET := by
    rw [held]
    exact at_ ▸ spec.tag Market.magicOff MAGIC_MARKET rfl
  obtain ⟨premium, premium_⟩ : ∃ premium, premium = oraclePremiumPure
      (byteArrayReadU64 old Market.oiLongOff.toNat == 0 && byteArrayReadU64 old Market.oiShortOff.toNat == 0 &&
        byteArrayReadU64 old Market.rawBasisLongOff.toNat == 0 &&
        byteArrayReadU64 old Market.rawBasisShortOff.toNat == 0)
      (byteArrayReadU64 old Market.fundingCfgOff.toNat) (c.slot - byteArrayReadU64 old Market.lastOracleSlotOff.toNat)
      (byteArrayReadU64 old Market.premiumEwmaOff.toNat) := ⟨_, rfl⟩
  rw [← premium_] at ran
  obtain ⟨ws, ws_⟩ : ∃ ws, ws = (Writes.nil |>.put Market.kLongOff kL |>.put Market.kShortOff kS
      |>.put Market.premiumEwmaOff premium |>.put Market.markPriceOff price
      |>.put Market.lastOracleSlotOff c.slot).words := ⟨_, rfl⟩
  rw [← ws_] at ran
  have post : (runCore c pid ms sg ix).accts m = (Contract.words m ws).commit ⟨pid, ms, sg⟩ c m := by
    have h := congrFun (updateOracle_opOutcome.exact_effect t passes) m
    change (runCore c pid ms sg ix).accts m = (Query.Update.contract (t.inputs.key 0)
      (match updateOracleHandler.toUpdateEv.eval t.inputs c.slot with
        | .error e => .error e | .ok (fs, _) => .ok fs)).commit ⟨pid, ms, sg⟩ c m at h
    rw [show updateOracleHandler.toUpdateEv.eval t.inputs c.slot = _ from ran, at_] at h
    exact h
  have others : ∀ k, k ≠ m → (runCore c pid ms sg ix).acctOrEmpty k = c.acctOrEmpty k ∨
      ((c.acctOrEmpty k).lamports = 0 ∧ ((runCore c pid ms sg ix).acctOrEmpty k).data.size = 0) := fun k ne =>
    untouched updateOracle_opOutcome t passes k (by
      simp only [targetFootprint, List.mem_singleton]
      intro e
      exact ne (e.trans at_))
  obtain ⟨data, kept⟩ : ∃ data, data = ws.foldl (fun d f => patch d f.1.toNat (u64ToLeBytes f.2)) old := ⟨_, rfl⟩
  have result : (runCore c pid ms sg ix).accts m =
      if (c.acctOrEmpty m).lamports = 0 then none else some { c.acctOrEmpty m with data := data } := by
    have whole : (Contract.words m ws).apply c.acctOrEmpty m = { c.acctOrEmpty m with data := data } := by
      have d : ((Contract.words m ws).apply c.acctOrEmpty m).data = data := by
        rw [words_data, kept, held]
      have rest : ∀ (fs : Contract.Words) (db : AccountDb),
          (Contract.words m fs).apply db m = { db m with data := ((Contract.words m fs).apply db m).data } := by
        intro fs
        induction fs with
        | nil => exact fun _ => rfl
        | cons f fs ih =>
          intro db
          refine (ih ((Contract.store m f.1.toNat (u64ToLeBytes f.2)).apply db)).trans ?_
          have one : (Contract.store m f.1.toNat (u64ToLeBytes f.2)).apply db m =
              { db m with data := patch (db m).data f.1.toNat (u64ToLeBytes f.2) } := by
            simp [Contract.apply]
          rw [one]
          rfl
      rw [rest, d]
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
    have keeps : ∀ (fs : Contract.Words) (d : ByteArray),
        (fs.foldl (fun d f => patch d f.1.toNat (u64ToLeBytes f.2)) d).size = d.size := by
      intro fs
      induction fs with
      | nil => exact fun _ => rfl
      | cons f fs ih =>
        intro d
        rw [List.foldl_cons, ih, patch_size]
    rw [kept, keeps]
    exact size
  -- the bytes outside the five words
  have same : ∀ j, (j < 80 ∨ 96 ≤ j) → (j < 256 ∨ 272 ≤ j) → (j < 352 ∨ 360 ≤ j) →
      byteArrayRead data j = byteArrayRead old j := fun j a b d => by
    rw [kept]
    refine stores_byte ws old j fun f hf => ?_
    rw [ws_] at hf
    change f ∈ [(Market.lastOracleSlotOff, c.slot), (Market.markPriceOff, price), (Market.premiumEwmaOff, premium),
      (Market.kShortOff, kS), (Market.kLongOff, kL)] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [show Market.lastOracleSlotOff.toNat = 88 by decide, show Market.markPriceOff.toNat = 80 by decide,
        show Market.premiumEwmaOff.toNat = 352 by decide, show Market.kShortOff.toNat = 264 by decide,
        show Market.kLongOff.toNat = 256 by decide]
      omega
  have written : byteArrayReadU64 data 80 = price ∧ byteArrayReadU64 data 352 = premium := by
    rw [kept, ws_]
    change byteArrayReadU64 (List.foldl _ old [(Market.lastOracleSlotOff, c.slot), (Market.markPriceOff, price),
      (Market.premiumEwmaOff, premium), (Market.kShortOff, kS), (Market.kLongOff, kL)]) 80 = price ∧
      byteArrayReadU64 (List.foldl _ old [(Market.lastOracleSlotOff, c.slot), (Market.markPriceOff, price),
      (Market.premiumEwmaOff, premium), (Market.kShortOff, kS), (Market.kLongOff, kL)]) 352 = premium
    simp only [List.foldl_cons, List.foldl_nil, show Market.lastOracleSlotOff.toNat = 88 by decide,
      show Market.markPriceOff.toNat = 80 by decide, show Market.premiumEwmaOff.toNat = 352 by decide,
      show Market.kShortOff.toNat = 264 by decide, show Market.kLongOff.toNat = 256 by decide]
    have s : old.size = 464 := size
    constructor
    all_goals
      simp (disch := first | omega | (simp only [patch_size, s]; omega)) only
        [HandlerCpiWriteback.byteArrayReadU64_patch_disjoint, Contract.byteArrayReadU64_patch_u64]
  have w : ∀ p, (p + 8 ≤ 80 ∨ 96 ≤ p) → (p + 8 ≤ 256 ∨ 272 ≤ p) → (p + 8 ≤ 352 ∨ 360 ≤ p) →
      byteArrayReadU64 data p = byteArrayReadU64 old p := fun p a b d =>
    u64_same _ _ _ fun j hj => same _ (by omega) (by omega) (by omega)
  have d16 : byteArrayReadPubkey data 16 = byteArrayReadPubkey old 16 :=
    pubkey_same _ _ _ fun j hj => same _ (by omega) (by omega) (by omega)
  have magic' : byteArrayReadU32 data 0 = byteArrayReadU32 old 0 :=
    u32_same _ _ _ fun j hj => same _ (by omega) (by omega) (by omega)
  have status : byteArrayRead data 4 = byteArrayRead old 4 := same 4 (by omega) (by omega) (by omega)
  have cap16 : byteArrayReadU16 data 6 = byteArrayReadU16 old 6 := by
    unfold byteArrayReadU16
    rw [same 6 (by omega) (by omega) (by omega), same (6 + 1) (by omega) (by omega) (by omega)]
  have now : (c.acctOrEmpty m).lamports ≠ 0 → marketRec (runCore c pid ms sg ix) m = Market.readBytes data :=
    fun live => by
      unfold marketRec
      rw [present live]
  have was : marketRec c m = Market.readBytes old := by
    rw [held]
    rfl
  refine sane_market (m := m) sane (held ▸ size) ?_ others ?_ ?_
  · by_cases zero : (c.acctOrEmpty m).lamports = 0
    · exact .inr (absent zero)
    · rw [present zero]
      exact .inl size2
  · intro h
    have live : (c.acctOrEmpty m).lamports ≠ 0 := fun zero =>
      absurd ((absent zero).symm.trans h.2.1) (by decide)
    have r := now live
    refine ⟨?_, held ▸ size, ?_, ?_⟩
    · have o := h.1
      rw [present live] at o
      exact o
    · rw [was]
      exact held ▸ magic
    · rw [was]
      have o := h.2.2.2
      rw [r] at o
      exact d16.symm.trans o
  · intro h
    have live : (c.acctOrEmpty m).lamports ≠ 0 := sane.2.2.2 m (.inl h)
    have r := now live
    have lim := sane.2.2.1 m h
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [present live]
      exact h.1
    · rw [present live]
      exact size2
    · rw [r]
      have o := h.2.2.1
      rw [was] at o
      exact magic'.trans o
    · rw [r]
      have o := h.2.2.2
      rw [was] at o
      exact d16.trans o
    · rw [present live]
      exact live
    · rw [r, was]
      exact w 8 (by omega) (by omega) (by omega)
    · rw [r, was]
      exact w 224 (by omega) (by omega) (by omega)
    · rw [r, was]
      exact w 232 (by omega) (by omega) (by omega)
    · rw [r, was]
      exact w 192 (by omega) (by omega) (by omega)
    · rw [r, was]
      exact w 288 (by omega) (by omega) (by omega)
    · rw [r, was]
      intro old_ now_
      exact old_ (status.symm.trans now_)
    · rw [r]
      rw [was] at lim
      unfold Limits at lim ⊢
      obtain ⟨l1, l2, l3, l4, l5, l6, l7, -, l9, l10, l11, l12, l13, l14, -, l17, l18, -⟩ := lim
      unfold Market.readBytes at l1 l2 l3 l4 l5 l6 l7 l9 l10 l11 l12 l13 l14 l17 l18 ⊢
      dsimp only at l1 l2 l3 l4 l5 l6 l7 l9 l10 l11 l12 l13 l14 l17 l18 ⊢
      have q : ∀ x : UInt64, x.toNat = 208 ∨ x.toNat = 216 ∨ x.toNat = 224 ∨ x.toNat = 232 ∨ x.toNat = 136 ∨
          x.toNat = 128 ∨ x.toNat = 152 ∨ x.toNat = 296 ∨ x.toNat = 160 →
          byteArrayReadU64 data x.toNat = byteArrayReadU64 old x.toNat := fun x hx =>
        w _ (by omega) (by omega) (by omega)
      have cap' : byteArrayReadU16 data Market.maxFrontBpsOff.toNat =
          byteArrayReadU16 old Market.maxFrontBpsOff.toNat := cap16
      have mk : byteArrayReadU64 data Market.markPriceOff.toNat = price := written.1
      have pm : byteArrayReadU64 data Market.premiumEwmaOff.toNat = premium := written.2
      have range := premium_in
        (byteArrayReadU64 old Market.oiLongOff.toNat == 0 && byteArrayReadU64 old Market.oiShortOff.toNat == 0 &&
          byteArrayReadU64 old Market.rawBasisLongOff.toNat == 0 &&
          byteArrayReadU64 old Market.rawBasisShortOff.toNat == 0)
        (byteArrayReadU64 old Market.fundingCfgOff.toNat) (c.slot - byteArrayReadU64 old Market.lastOracleSlotOff.toNat)
        (byteArrayReadU64 old Market.premiumEwmaOff.toNat) ⟨l17, l18⟩
      rw [← premium_] at range
      have st : byteArrayRead data Market.statusOff.toNat = byteArrayRead old Market.statusOff.toNat := status
      rw [mk, pm, cap', st, q Market.oiLongOff (by decide), q Market.oiShortOff (by decide),
        q Market.rawBasisLongOff (by decide), q Market.rawBasisShortOff (by decide), q Market.mmBpsOff (by decide),
        q Market.imBpsOff (by decide), q Market.tradeFeeBpsOff (by decide), q Market.minMmOff (by decide),
        q Market.maxMoveBpsOff (by decide)]
      exact ⟨l1, l2, l3, l4, l5, l6, l7, notional, l9, l10, l11, l12, l13, l14, cap, range.1, range.2,
        fun z => absurd (z ▸ pos) (by decide)⟩

/-! ## Op 5 -/

/-- A portfolio without positions adds nothing to a sum. -/
theorem held_without {c c' : Chain} (ps : List Pubkey) (k : Pubkey) (f : Percolator.Leg → Nat) (p : Pubkey)
    (empty : positions c' p = []) (same : ∀ q ∈ ps, q ≠ p → positions c' q = positions c q) :
    heldIn c' ps k f = heldIn c (ps.filter (· ≠ p)) k f := by
  have gone : ∀ xs : List Pubkey, (∀ q ∈ xs, q ≠ p → positions c' q = positions c q) →
      (xs.map fun q => (((positions c' q).filter (·.market = k)).map f).sum).sum =
        ((xs.filter (· ≠ p)).map fun q => (((positions c q).filter (·.market = k)).map f).sum).sum := by
    intro xs
    induction xs with
    | nil => exact fun _ => by simp only [List.map_nil, List.filter_nil]
    | cons q xs ih =>
      intro same
      have rest := ih fun r hr => same r (List.mem_cons_of_mem _ hr)
      by_cases e : q = p
      · rw [List.filter_cons_of_neg (by simpa using e), List.map_cons, List.sum_cons, rest, e, empty]
        simp only [List.filter_nil, List.map_nil, List.sum_nil, Nat.zero_add]
      · rw [List.filter_cons_of_pos (by simpa using e), List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
          rest, same q List.mem_cons_self e]
  exact gone ps same

/-- Op 5: an unused account becomes an empty portfolio. -/
theorem init_sane (d : InitPortfolio.Call) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex) :
    Sane d.after d.pid dex := by
  have funded := InitPortfolio.funded_of_ok d ok
  obtain ⟨owner, size, header⟩ := InitPortfolio.effect d ok funded
  have zero := InitPortfolio.zero_bytes d ok funded
  obtain ⟨others, sol⟩ := InitPortfolio.nothingElseChanges d ok
  have unused : (portfolioRec d.c d.pfl.key).magic = 0 := InitPortfolio.neverOverwrites d ok
  obtain ⟨sums, shapes, limits, rich⟩ := sane
  generalize d.after = after at owner size header zero others sol ⊢
  -- the account was no record before
  have notPfl : ¬ IsPortfolio d.c d.pid dex d.pfl.key := fun h => by
    rw [h.2.2.1] at unused
    exact absurd unused (by decide)
  have notMkt : ¬ IsMarket d.c d.pid dex d.pfl.key := fun h => by
    have m : (marketRec d.c d.pfl.key).magic = 0 := unused
    rw [h.2.2.1] at m
    exact absurd m (by decide)
  have notMkt' : ¬ IsMarket after d.pid dex d.pfl.key := fun h =>
    absurd (size.symm.trans h.2.1) (by decide)
  -- the data of the new portfolio
  have clear : ∀ b, 88 ≤ b → byteArrayRead (after.acctOrEmpty d.pfl.key).data b =
      byteArrayRead ByteArray.empty b := fun b hb => by
    have r : byteArrayRead ByteArray.empty b = 0 := by
      unfold byteArrayRead
      exact dite_eq_right (Nat.not_lt_zero _)
    rw [r]
    by_cases inside : b < 976
    · exact zero b inside (.inr hb)
    · unfold byteArrayRead
      exact dite_eq_right (size.symm ▸ inside)
  have legs : ∀ j < 8, legAt (after.acctOrEmpty d.pfl.key).data j = Positions.noPosition := fun j _ => by
    have w : ∀ o, 88 ≤ o → byteArrayReadU64 (after.acctOrEmpty d.pfl.key).data o =
        byteArrayReadU64 ByteArray.empty o := fun o ho => u64_same _ _ _ fun i _ => clear _ (by omega)
    have k : ∀ o, 88 ≤ o → byteArrayReadPubkey (after.acctOrEmpty d.pfl.key).data o =
        byteArrayReadPubkey ByteArray.empty o := fun o ho => pubkey_same _ _ _ fun i _ => clear _ (by omega)
    have empty : legAt ByteArray.empty j = Positions.noPosition := by
      have r : ∀ i, byteArrayRead ByteArray.empty i = 0 := fun i => by
        unfold byteArrayRead
        exact dite_eq_right (Nat.not_lt_zero _)
      rw [Words.legAt_eq]
      simp only [Words.legFrom, byteArrayReadPubkey, byteArrayReadU64, byteArrayReadU32, r]
      rfl
    rw [← empty, Words.legAt_eq, Words.legAt_eq]
    simp (disch := omega) only [Words.legFrom, clear, w, k]
  have none_ : positions after d.pfl.key = [] := by
    unfold positions
    refine List.filter_eq_nil_iff.mpr fun l hl => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    rw [legs j (List.mem_range.mp hj)]
    decide
  -- every other account is as before, or was nothing and is gone
  have kept : ∀ k, k ≠ d.pfl.key → (IsMarket d.c d.pid dex k ∨ IsPortfolio d.c d.pid dex k) ∨
      (IsMarket after d.pid dex k ∨ IsPortfolio after d.pid dex k) →
      after.acctOrEmpty k = d.c.acctOrEmpty k := fun k ne h => by
    rcases others k ne with same | ⟨gone, broke⟩
    · unfold Chain.acctOrEmpty
      rw [same]
    have empty : (after.acctOrEmpty k).data.size = 0 := by
      unfold Chain.acctOrEmpty
      rw [gone]
      rfl
    rcases h with h | h
    · exact absurd broke (rich k h)
    · exact h.elim (fun h => absurd (empty.symm.trans h.2.1) (by decide))
        (fun h => absurd (empty.symm.trans h.2.1) (by decide))
  have records : ∀ k, after.acctOrEmpty k = d.c.acctOrEmpty k → marketRec after k = marketRec d.c k ∧
      (IsMarket after d.pid dex k ↔ IsMarket d.c d.pid dex k) ∧
      (IsPortfolio after d.pid dex k ↔ IsPortfolio d.c d.pid dex k) ∧ positions after k = positions d.c k :=
    fun k e => by simp only [marketRec, IsMarket, IsPortfolio, portfolioRec, positions, e, and_self]
  have market : ∀ k, IsMarket after d.pid dex k → IsMarket d.c d.pid dex k ∧
      marketRec after k = marketRec d.c k := fun k h => by
    have ne : k ≠ d.pfl.key := fun e => notMkt' (e ▸ h)
    have same := kept k ne (.inr (.inl h))
    exact ⟨(records k same).2.1.mp h, (records k same).1⟩
  have forward : ∀ k, IsMarket d.c d.pid dex k → IsMarket after d.pid dex k ∧
      marketRec after k = marketRec d.c k := fun k h => by
    have ne : k ≠ d.pfl.key := fun e => notMkt (e ▸ h)
    have same := kept k ne (.inl (.inl h))
    exact ⟨(records k same).2.1.mpr h, (records k same).1⟩
  have portfolio : ∀ p, p ≠ d.pfl.key → IsPortfolio after d.pid dex p →
      IsPortfolio d.c d.pid dex p ∧ after.acctOrEmpty p = d.c.acctOrEmpty p := fun p ne h => by
    have same := kept p ne (.inr (.inr h))
    exact ⟨(records p same).2.2.1.mp h, same⟩
  refine ⟨fun ps once all k hk => ?_, fun p hp => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨old, same⟩ := market k hk
    have held : ∀ f, heldIn after ps k f = heldIn d.c (ps.filter (· ≠ d.pfl.key)) k f := fun f => by
      refine held_without ps k f d.pfl.key none_ fun q hq e => ?_
      exact (records q (portfolio q e (all q hq)).2).2.2.2
    simp only [held, same]
    refine sums _ (once.filter _) (fun p hp => ?_) k old
    obtain ⟨mem, ne⟩ := List.mem_filter.mp hp
    exact (portfolio p (of_decide_eq_true ne) (all p mem)).1
  · by_cases e : p = d.pfl.key
    · subst e
      have h : PortfolioHeader.readBytes (after.acctOrEmpty d.pfl.key).data =
          { Percolator.Verify.AbstractSimpleSpecs.zeroHeader with
            magic := MAGIC_PORTFOLIO, dex := d.dex.key, owner := d.owner.key } := header
      have sum0 : ∀ g : Percolator.Leg → UInt64, sumActiveLegField g (after.acctOrEmpty d.pfl.key).data = 0 :=
        fun g => by
          rw [SaneStep.header_sum]
          have z : ∀ j ∈ List.range 8, SaneStep.active (after.acctOrEmpty d.pfl.key).data g j = 0 :=
            fun j hj => by
              unfold SaneStep.active
              rw [legs j (List.mem_range.mp hj)]
              rfl
          rw [List.map_congr_left z]
          rfl
      refine ⟨⟨?_, ?_, ?_, fun j hj => ?_⟩, fun j hj _ => legs j hj, by rw [none_]; exact List.nodup_nil,
        fun x hx => ?_⟩
      · rw [h, sum0]
        rfl
      · rw [h, sum0]
        rfl
      · rw [h, sum0]
        rfl
      · rw [legs j hj]
        exact fun _ => ⟨rfl, rfl, rfl⟩
      · rw [none_] at hx
        exact absurd hx List.not_mem_nil
    · obtain ⟨old, same⟩ := portfolio p e hp
      obtain ⟨exact_, free, once, each⟩ := shapes p old
      rw [same, (records p same).2.2.2]
      refine ⟨exact_, free, once, fun x hx => ?_⟩
      obtain ⟨a, rest⟩ := each x hx
      obtain ⟨a', m⟩ := forward _ a
      rw [m]
      exact ⟨a', rest⟩
  · obtain ⟨old, same⟩ := market k hk
    rw [same]
    exact limits k old
  · by_cases e : k = d.pfl.key
    · subst e
      rw [sol]
      exact funded
    · have same := kept k e (.inr hk)
      rw [same]
      exact rich k (hk.imp (records k same).2.1.mp (records k same).2.2.1.mp)

end Percolator.Core.Proofs.CrankSane
