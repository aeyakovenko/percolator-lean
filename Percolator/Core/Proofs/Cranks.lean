import LeanSVM.Verify.HandlerMeets
import Percolator.Core.Audit.Cranks
import Percolator.Core.Proofs.Resolve

/-! # Proofs of `Percolator.Core.Audit.Cranks`: Op 14 -/
set_option autoImplicit false

namespace Percolator.Core.Audit.Cranks
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Impl
open Percolator.Core.Impl.StartWindDown

/-! ## A step that changes one market and nothing that is counted -/

/-- The account that changes is a market, or nothing that is counted. All the others keep what they had. -/
theorem sane_market {c c' : Chain} {pid dex m : Pubkey} (sane : Sane c pid dex)
    (size : (c.acctOrEmpty m).data.size = Rec.Market.size.toNat)
    (size' : (c'.acctOrEmpty m).data.size = Rec.Market.size.toNat ∨ (c'.acctOrEmpty m).data.size = 0)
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
  have small : ∀ {c : Chain} {k}, (c.acctOrEmpty k).data.size = Rec.Market.size.toNat → ¬ IsPortfolio c pid dex k :=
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

theorem marketRec_eq (c : Chain) (k : Pubkey) : marketRec c k =
    Rec.Market.toLayout (byteArrayReadU32 (c.acctOrEmpty k).data 0) (Rec.Market.readBytes (c.acctOrEmpty k).data) :=
  Rec.Market.layout_readBytes _

/-! ## Op 14 -/

theorem windDownEntry_eq : windDownEntry =
    exactly Impl.StartWindDown.Down.count (Handler.entry windDown LeanSVM.getClockSlot 1) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 1 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem routes_windDown : Attempt.Routes windDownEntry IxOp.startWindDown
    (exactly Impl.StartWindDown.Down.count (Handler.entry windDown LeanSVM.getClockSlot 1) Err.invalidArgument) :=
  fun _ _ _ _ _ st _ _ _ _ => congrFun (congrFun windDownEntry_eq ACC_MEM_LO) st

theorem windDown_safe (now : UInt64) : (windDown now).toUpdateN.Safe := by
  refine (windDown now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => Rec.Market.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  exact Rec.Market.set_fits _ _ (by decide)

theorem windDown_bounded (now : UInt64) : (windDown now).toUpdateN.Bounded := by
  refine (windDown now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [windDown, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨trivial, show 0 + 4 ≤ Rec.Market.size.toNat by decide⟩
  · have held : UInt64.ofNat (x.acct Impl.StartWindDown.Down.mkt).data.size = Rec.Market.size :=
      (sat _ (List.Mem.head _)).exactSize _ rfl
    simp only [windDown]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals
      show (_ : Nat) ≤ (UInt64.ofNat (x.acct Impl.StartWindDown.Down.mkt).data.size).toNat
      rw [held]
      decide

/-- What Op 14 reads. -/
def seen (d : WindDown) : Impl.StartWindDown.Seen :=
  ⟨d.mkt.before.reserved, (byteArrayReadU64 d.mkt.old.data 0 >>> 48).toUInt16, d.mkt.before.lastOracleSlot,
    d.mkt.before.maxStaleness⟩

private theorem windDown_reads (d : WindDown) (v : Impl.StartWindDown.Seen)
    (read : (windDown d.c.slot).read.eval d.inputs = .ok v) :
    (UInt64.ofNat d.ix.size = 1 ∧ d.mkt.before.status = STATUS_ACTIVE) ∧ v = seen d := by
  simp only [windDown] at read
  reads_ok [Rec.Market.q.status, Rec.Market.q.reserved, Rec.Market.q.lastOracleSlot, Rec.Market.q.maxStaleness,
    word] at read
  obtain ⟨len, status, _, _, value⟩ := read
  exact ⟨⟨len, status⟩, value.symm⟩

private theorem windDown_reads_ok (d : WindDown) (len : UInt64.ofNat d.ix.size = 1)
    (status : d.mkt.before.status = STATUS_ACTIVE) : (windDown d.c.slot).read.eval d.inputs = .ok (seen d) := by
  simp only [windDown]
  reads_ok [Rec.Market.q.status, Rec.Market.q.reserved, Rec.Market.q.lastOracleSlot, Rec.Market.q.maxStaleness,
    word]
  exact ⟨len, status, default, default, rfl⟩

/-- The handler's age, which cannot wrap, is the sum of the text. -/
theorem stale_iff (last age slot : UInt64) :
    (last ≤ slot ∧ age < slot - last) ↔ last.toNat + age.toNat < slot.toNat := by
  constructor
  · rintro ⟨le, lt⟩
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ le] at lt
    rw [UInt64.le_iff_toNat_le] at le
    omega
  · intro h
    have le : last ≤ slot := UInt64.le_iff_toNat_le.mpr (by omega)
    refine ⟨le, ?_⟩
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ le]
    omega

private theorem windDown_compute (d : WindDown) (u : Unit) :
    ((windDown d.c.slot).compute (seen d) d.c.slot).eval = .ok u ↔
      d.mkt.before.lastOracleSlot.toNat + d.mkt.before.maxStaleness.toNat < d.c.slot.toNat := by
  rw [← stale_iff]
  show (Scalar.require _ _).eval = .ok u ↔ _
  simp only [seen, Scalar.eval_ok_require, Bool.and_eq_true]
  exact and_congr decide_eq_true_iff decide_eq_true_iff

private theorem windDown_meets_iff (d : WindDown) : d.Meets (windDown d.c.slot) ↔
    d.metas.length = 1 ∧ d.Distinct ∧ (d.mkt.writable ∧ MarketAt d.mkt.old d.pid) ∧
    UInt64.ofNat d.ix.size = 1 ∧ d.mkt.before.status = STATUS_ACTIVE ∧
    d.mkt.before.lastOracleSlot.toNat + d.mkt.before.maxStaleness.toNat < d.c.slot.toNat := by
  have specs : (∀ p ∈ (windDown d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      d.mkt.writable ∧ MarketAt d.mkt.old d.pid := by
    spec_facts [windDown, Rec.Market.account, Rec.Market.accountOf]
    exact Iff.rfl
  constructor
  · rintro ⟨count, distinct, sat, v, w, read, done⟩
    obtain ⟨⟨len, status⟩, value⟩ := windDown_reads d v read
    rw [value] at done
    exact ⟨count, distinct, specs.mp sat, len, status, (windDown_compute d w).mp done⟩
  · rintro ⟨count, distinct, sat, len, status, stale⟩
    exact ⟨count, distinct, specs.mpr sat, _, (), windDown_reads_ok d len status,
      (windDown_compute d ()).mpr stale⟩

theorem windDown_met (d : WindDown) (ok : d.ok) : d.Meets (windDown d.c.slot) :=
  d.met_routed windDown routes_windDown (windDown_safe _) (windDown_bounded _) ok

theorem windDown_works : WindDown.Works := by
  intro d
  constructor
  · intro ok
    obtain ⟨count, _, ⟨writable, record⟩, len, status, stale⟩ := (windDown_meets_iff d).mp (windDown_met d ok)
    exact ⟨count, (d.ix_size_iff 1 (by decide)).mp len, writable, record, status, stale⟩
  · intro ⟨count, one, writable, record, status, stale⟩
    have distinct : d.Distinct := by
      refine d.distinct_of_apart count (fun i j ne => ?_)
      exact absurd (Subsingleton.elim (α := Fin 1) i j) ne
    refine d.meets_routed windDown routes_windDown (windDown_safe _) (windDown_bounded _) (fun _ _ _ => rfl)
      (fun p listed => (List.not_mem_nil listed).elim) (show UInt64.toNat 1 ≤ d.ix.size by rw [one]; decide) ?_
    exact (windDown_meets_iff d).mpr ⟨count, distinct, ⟨writable, record⟩,
      (d.ix_size_iff 1 (by decide)).mpr one, status, stale⟩

theorem windDown_effect : WindDown.Effect := by
  intro d ok
  have met := windDown_met d ok
  obtain ⟨_, _, ⟨_, record⟩, _, _, _⟩ := (windDown_meets_iff d).mp met
  have ran := d.ran_routed routes_windDown ok
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 1 < 2 ^ 64 by decide)
  obtain ⟨count, v, w, saw, _, read, _, _, _, wrote⟩ := Handler.ran_quiet windDown (windDown_safe _)
    (windDown_bounded _) (fun _ _ _ _ => rfl) d.fits ran (show 1 < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have target : d.key Impl.StartWindDown.Down.mkt =
      (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 1 count) 1).key Impl.StartWindDown.Down.mkt := key _
  have value : v = seen d := (windDown_reads d v read).2
  subst value
  obtain ⟨live, owned, size, marker⟩ := record
  have big : Rec.Market.size.toNat ≤ d.mkt.old.data.size := Nat.le_of_eq size.symm
  have listed : (d.key Impl.StartWindDown.Down.mkt,
      (Rec.Market.set [.header STATUS_WINDDOWN (seen d).reserved (seen d).maxFrontBps]).words) ∈
      List.ofFn (fun i : Fin 1 =>
        ((trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 1 count) 1).key
          ((windDown d.c.slot).targets i), ((windDown d.c.slot).fields i (seen d) d.c.slot w).words)) := by
    rw [target]
    exact List.mem_cons_self
  have data := d.newData ok wrote listed (List.not_mem_nil) live Rec.Market.readBytes
  have newData := (congrArg ChainAcct.data data).trans (TypedRecord.afterWrites_eq _ _)
  have after : d.mkt.after = { d.mkt.before with status := STATUS_WINDDOWN } := by
    change Rec.Market.readBytes d.mkt.new.data = _
    rw [show d.mkt.new.data = _ from newData, Rec.Market.readBytes_set d.mkt.old.data _ big,
      show (seen d).maxFrontBps = d.mkt.before.maxFrontBps from Resolve.top16 d.mkt.old.data]
    rfl
  refine ⟨after, d.onlyData ok wrote listed (List.not_mem_nil) live Rec.Market.readBytes, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · change d.mkt.new.lamports ≠ 0
    rw [data]
    exact live
  · rw [data]
    exact owned
  · rw [show d.mkt.new.data = _ from newData, DslLifecycle.applyWordsBytes_size]
    exact size
  · rw [show d.mkt.new.data = _ from newData]
    exact Rec.Market.set_marker _ _ big marker
  · refine d.onlyChanges wrote (fun p member => ?_) (fun k member => (List.not_mem_nil member).elim)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    change _ ∈ [d.key Impl.StartWindDown.Down.mkt]
    rw [target]
    exact List.mem_singleton.mpr rfl

theorem windDown_money (d : WindDown) (ok : d.ok) (dex vault : Pubkey) :
    Balanced d.pid dex vault [d.mkt.key] d.c d.after := by
  obtain ⟨after, _, record, only⟩ := windDown_effect d ok
  obtain ⟨_, _, ⟨_, old⟩, _, _, _⟩ := (windDown_meets_iff d).mp (windDown_met d ok)
  have changed : Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data =
      { d.mkt.before with status := STATUS_WINDDOWN } := after
  obtain ⟨_, owned, size, marker⟩ := record
  obtain ⟨_, oldOwned, oldSize, oldMarker⟩ := old
  refine Resolve.balanced_market d only ok (owned.trans oldOwned.symm) (size.trans oldSize.symm)
    ⟨oldOwned, oldSize, oldMarker⟩ marker ?_ ?_ ?_ dex vault
  · have same := congrArg Rec.Market.dex changed
    exact same
  · have key := congrArg Rec.Market.oracleAuth changed
    exact congrArg Pubkey.w2 key
  · simp only [changed]
    rfl

theorem windDown_sane : WindDown.KeepsSane := by
  intro d ok dex sane
  obtain ⟨_, _, ⟨_, record⟩, _, _, _⟩ := (windDown_meets_iff d).mp (windDown_met d ok)
  obtain ⟨after, _, record', only⟩ := windDown_effect d ok
  have size : (d.c.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := record.2.2.1
  have size' : (d.after.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := record'.2.2.1
  have now : Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data =
      { d.mkt.before with status := STATUS_WINDDOWN } := after
  have marker : byteArrayReadU32 (d.after.acctOrEmpty d.mkt.key).data 0 =
      byteArrayReadU32 (d.c.acctOrEmpty d.mkt.key).data 0 := record'.2.2.2.trans record.2.2.2.symm
  have owner : (d.after.acctOrEmpty d.mkt.key).owner = (d.c.acctOrEmpty d.mkt.key).owner :=
    record'.2.1.trans record.2.1.symm
  have new : marketRec d.after d.mkt.key = { marketRec d.c d.mkt.key with status := STATUS_WINDDOWN } := by
    rw [marketRec_eq, marketRec_eq, now, marker]
    rfl
  have same : IsMarket d.after d.pid dex d.mkt.key ↔ IsMarket d.c d.pid dex d.mkt.key := by
    unfold IsMarket
    rw [new, owner, size', size]
  refine sane_market (m := d.mkt.key) sane size (.inl size')
    (fun k ne => .inl (d.after_of_onlyChanges ok only (by simpa using ne))) same.mp (fun h => ?_)
  have limits := sane.2.2.1 _ h
  refine ⟨same.mpr h, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  · exact record'.1
  all_goals rw [new]
  · show STATUS_WINDDOWN ≠ STATUS_RESOLVED
    decide
  · obtain ⟨_, rest⟩ := limits
    exact ⟨fun winding => absurd winding (show STATUS_WINDDOWN ≠ STATUS_ACTIVE by decide), rest⟩

/-! ### An accepted call -/

def key (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩

/-- An active market that never got a price and allows no age. -/
def staleMarket : ChainAcct :=
  ⟨key 11, key 1, 7, ⟨⟨(List.range Rec.Market.size.toNat).map fun i =>
    ([(0, 0x4D), (1, 0x4B), (2, 0x54), (3, 0x50), (4, STATUS_ACTIVE)].lookup i).getD 0⟩⟩, false⟩

def windDownCall : WindDown where
  c :=
    { slot := 77
      accts := fun k => [staleMarket].find? (·.key == k)
      keysConsistent := fun k a found => beq_iff_eq.mp (by have := List.find?_some found; exact this) }
  pid := key 1
  sg := []
  ix := ByteArray.mk #[IxOp.startWindDown]
  metas := [{ key := key 11, isWritable := true }]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := by
    unfold AgaveTxBounds
    decide +kernel
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem windDown_example : WindDown.Example := by
  refine ⟨windDownCall, (windDown_works _).mpr ?_⟩
  unfold WindDown.Allowed MarketAt IsRecord
  repeat' apply And.intro
  all_goals first
    | decide +kernel
    | exact rfl
    | exact List.mem_cons_self

end Percolator.Core.Audit.Cranks
