import LeanSVM.Verify.HandlerMeets
import Percolator.Core.Audit.CreateMarket
import Percolator.Core.Proofs.Records
import Percolator.Core.Proofs.Program

/-! The promises of Core Op 2. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CreateMarket
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Audit.CreateMarket Percolator.Core.Impl.CreateMarket
open Percolator.Core.Audit (divUp)

/-! ### Numbers -/

theorem up_eq (a : Nat) : divUp a 10000 = (a + 9999) / 10000 := by
  unfold divUp
  split
  · omega
  · rfl

/-- Every step is at least 0.01%, so the margin is at least 0.06% above the fee. -/
theorem gap {t : Terms} (s : Sound t) : t.liqFeeBps.toNat + 6 ≤ t.mmBps.toNat := by
  obtain ⟨a, -, -, c, -⟩ := s
  rw [UInt64.le_iff_toNat_le] at c
  change 1 ≤ _ at c
  have q : 1 ≤ divUp (12 * t.maxMoveBps.toNat ^ 2) 10000 := by
    have : 1 ≤ t.maxMoveBps.toNat ^ 2 := Nat.one_le_pow _ _ c
    simp only [up_eq]
    omega
  dsimp only [Audit.CoversFiveMoves] at a
  omega
theorem rule {t : Terms} (s : Sound t) :
    t.maxMoveBps.toNat ≤ 1500 ∧ Audit.CoversFiveMoves t.maxMoveBps.toNat t.liqFeeBps.toNat t.mmBps.toNat :=
  ⟨UInt64.le_iff_toNat_le.mp s.2.2.2.2.1, s.1⟩

/-! ### One move and a new position -/

private theorem up_bounds (a : Nat) {d : Nat} (positive : 0 < d) :
    a ≤ d * Audit.divUp a d ∧ d * Audit.divUp a d < a + d := by
  unfold Audit.divUp
  by_cases zero : a = 0 ∨ d = 0
  · rcases zero with z | z
    · simp [z, positive]
    · omega
  rw [ite_eq_right zero]
  have := Nat.div_add_mod (a + d - 1) d
  have := Nat.mod_lt (a + d - 1) positive
  omega

private theorem up_mono {a b d : Nat} (positive : 0 < d) (h : a ≤ b) : Audit.divUp a d ≤ Audit.divUp b d := by
  refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := d) ?_)
  have := (up_bounds a positive).2
  have := (up_bounds b positive).1
  rw [Nat.mul_succ]
  omega

/-- The maintenance margin of the old value and the loss together, at both prices, are at most the initial margin and
    2, if the rates keep the rule of `Sound`. -/
theorem one_move {size price next mm im move : Nat} (rate : mm ≤ 10000)
    (rule : mm + move + Audit.divUp (mm * move) 10000 ≤ im)
    (near : (next - price) + (price - next) ≤ price * move / 10000) :
    let value := Audit.divUp (size * price) 1000000
    let loss := Audit.divUp (size * ((next - price) + (price - next))) 1000000
    Audit.divUp (size * next) 1000000 ≤ value + loss ∧
      Audit.divUp ((value + loss) * mm) 10000 + loss ≤ Audit.divUp (value * im) 10000 + 2 := by
  intro value' loss'
  dsimp only [value', loss']
  generalize hc : (next - price) + (price - next) = change at near ⊢
  have million : 0 < 1000000 := by decide
  have bps : 0 < 10000 := by decide
  have value := up_bounds (size * price) million
  generalize Audit.divUp (size * price) 1000000 = v at value ⊢
  have loss := up_bounds (size * change) million
  generalize Audit.divUp (size * change) 1000000 = l at loss ⊢
  -- the new value is at most the old one and the loss
  have newer : Audit.divUp (size * next) 1000000 ≤ v + l := by
    have := Nat.mul_le_mul_left size (show next ≤ price + change by omega)
    rw [Nat.mul_add] at this
    refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := 1000000) ?_)
    have := (up_bounds (size * next) million).2
    omega
  refine ⟨newer, ?_⟩
  -- the loss is at most the largest move of the old value
  have moved : 10000 * l ≤ v * move + 9999 := by
    have h1 : 10000 * change ≤ price * move := by
      have := Nat.div_mul_le_self (price * move) 10000
      omega
    have h2 : 10000 * (size * change) ≤ size * price * move := by
      rw [Nat.mul_left_comm, Nat.mul_assoc]
      exact Nat.mul_le_mul_left size h1
    have h3 : size * price * move ≤ 1000000 * (v * move) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right move value.1
    omega
  have atNew := up_bounds ((v + l) * mm) bps
  have atOld := up_bounds (v * im) bps
  have cross := up_bounds (mm * move) bps
  generalize Audit.divUp ((v + l) * mm) 10000 = a at atNew ⊢
  generalize Audit.divUp (v * im) 10000 = b at atOld ⊢
  generalize Audit.divUp (mm * move) 10000 = c at cross rule
  refine Nat.le_of_not_lt fun above => ?_
  have rooms := Nat.mul_le_mul_left v rule
  rw [Nat.mul_add, Nat.mul_add] at rooms
  rw [Nat.add_mul] at atNew
  have k1 : 10000 * (l * mm) ≤ v * move * mm + 9999 * mm := by
    rw [← Nat.mul_assoc, ← Nat.add_mul]
    exact Nat.mul_le_mul_right mm moved
  have k2 : v * (mm * move) ≤ 10000 * (v * c) := by
    rw [Nat.mul_left_comm 10000]
    exact Nat.mul_le_mul_left v cross.1
  have k3 : v * move * mm = v * (mm * move) := by rw [Nat.mul_assoc, Nat.mul_comm move]
  omega

/-! ### The handler is safe, and its checks read inside the accounts -/

theorem safe (now : UInt64) : (create now).toUpdateN.Safe := by
  refine (create now).toVerifiedHandlerN.safe
    (tSpecs := fun i => if i = 0 then Rec.Dex.account { writable := true } else unused)
    (fun i j ne => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun _ _ _ _ _ _ _ _ _ i => ?_)
  · match i, j, ne with
    | 0, 1, _ => exact .inl (List.Mem.head _)
    | 1, 0, _ => exact .inr (List.Mem.head _)
    | 0, 0, ne => exact absurd rfl ne
    | 1, 1, ne => exact absurd rfl ne
  · match i with
    | 0 => exact List.Mem.head _
    | 1 => exact List.Mem.tail _ (List.Mem.head _)
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => exact Rec.Dex.set_fits _ _ (by decide)
    | 1 => exact Rec.Market.set_fits _ _ (by decide)

theorem bounded (now : UInt64) : (create now).toUpdateN.Bounded := by
  refine (create now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [create, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 80 by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ Rec.Market.size.toNat by decide⟩
  · have size : UInt64.ofNat (x.acct Create.dex).data.size = Rec.Dex.size :=
      (sat _ (List.Mem.head _)).exactSize _ rfl
    simp only [create]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals
      show (_ : Nat) ≤ (UInt64.ofNat (x.acct Create.dex).data.size).toNat
      rw [size]
      decide

theorem entryIs : createEntry =
    exactly Create.count (Handler.entry create LeanSVM.getClockSlot PErr.aliasedAccounts) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 4 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem routes : Attempt.Routes Percolator.Core.program IxOp.createMarket
    (exactly Create.count (Handler.entry create LeanSVM.getClockSlot PErr.aliasedAccounts) Err.invalidArgument) :=
  entryIs ▸ Percolator.Core.routes (by simp [Percolator.Core.rows])

/-! ### The rules -/

theorem bpsUp_toNat {x : UInt64} (small : x.toNat < 2 ^ 63) : (bpsUp x).toNat = divUp x.toNat 10000 := by
  unfold bpsUp
  rw [up_eq, UInt64.toNat_div, UInt64.toNat_add]
  change (x.toNat + 9999) % 2 ^ 64 / 10000 = _
  rw [Nat.mod_eq_of_lt (by omega)]

theorem fiveSteps_toNat {x : UInt64} (small : x.toNat ≤ 1500) :
    (fiveSteps x).toNat = 5 * x.toNat + divUp (12 * x.toNat ^ 2) 10000 ∧ (fiveSteps x).toNat ≤ 10200 := by
  have sq : x.toNat * x.toNat ≤ 1500 * 1500 := Nat.mul_le_mul small small
  have square : (12 * (x * x)).toNat = 12 * x.toNat ^ 2 := by
    rw [UInt64.toNat_mul, UInt64.toNat_mul, Nat.pow_two]
    change 12 * (x.toNat * x.toNat % 2 ^ 64) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (a := x.toNat * x.toNat) (by omega), Nat.mod_eq_of_lt (by omega)]
  have up := bpsUp_toNat (x := 12 * (x * x)) (by
    rw [square, Nat.pow_two]
    omega)
  rw [square] at up
  have most : divUp (12 * x.toNat ^ 2) 10000 ≤ 2700 := by
    simp only [up_eq]
    rw [Nat.pow_two]
    omega
  have five : (5 * x).toNat = 5 * x.toNat := by
    rw [UInt64.toNat_mul]
    change 5 * x.toNat % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have all : (fiveSteps x).toNat = 5 * x.toNat + divUp (12 * x.toNat ^ 2) 10000 := by
    unfold fiveSteps
    rw [UInt64.toNat_add, five, up, Nat.mod_eq_of_lt (by omega)]
  exact ⟨all, by omega⟩

theorem isKey_iff (k : Pubkey) : isKey k = true ↔ k ≠ Pubkey.zero := by
  unfold isKey
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]

/-- The last term of the rule for a new position. -/
theorem growth {mm move : UInt64} (a : mm.toNat ≤ 10000) (b : move.toNat ≤ 1500) :
    (bpsUp (mm * move)).toNat = divUp (mm.toNat * move.toNat) 10000 ∧ divUp (mm.toNat * move.toNat) 10000 ≤ 1500 := by
  have product : mm.toNat * move.toNat ≤ 10000 * 1500 := Nat.mul_le_mul a b
  have times : (mm * move).toNat = mm.toNat * move.toNat := by
    rw [UInt64.toNat_mul]
    exact Nat.mod_eq_of_lt (by omega)
  have up := bpsUp_toNat (x := mm * move) (by omega)
  rw [times] at up
  refine ⟨up, ?_⟩
  simp only [up_eq]
  omega

/-- The calculation of the handler is the list in the text. -/
theorem sound_iff (t : Terms) (u : Unit) : (sound t).eval = .ok u ↔ Sound t := by
  unfold sound
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_require, exists_const, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq, isKey_iff]
  have b : BPS_DEN = 10000 := rfl
  rw [b]
  constructor
  · rintro ⟨⟨⟨im, mm⟩, fee⟩, ⟨lo, hi⟩, five, one, stale, least, oi, ⟨⟨tradeFee, front⟩, stays⟩, fund, who, rent⟩
    rw [UInt64.le_iff_toNat_le] at mm fee five one
    have im' := UInt64.le_iff_toNat_le.mp im
    have hi' := UInt64.le_iff_toNat_le.mp hi
    change _ ≤ 10000 at im'
    change _ ≤ 1500 at hi'
    obtain ⟨same, small⟩ := fiveSteps_toNat hi'
    have product : t.liqFeeBps.toNat * (fiveSteps t.maxMoveBps).toNat ≤ 10000 * 10200 :=
      Nat.mul_le_mul (by omega) small
    have times : (t.liqFeeBps * fiveSteps t.maxMoveBps).toNat = t.liqFeeBps.toNat * (fiveSteps t.maxMoveBps).toNat := by
      rw [UInt64.toNat_mul]
      exact Nat.mod_eq_of_lt (by omega)
    have up := bpsUp_toNat (x := t.liqFeeBps * fiveSteps t.maxMoveBps) (by omega)
    have least' : divUp (t.liqFeeBps.toNat * (fiveSteps t.maxMoveBps).toNat) 10000 ≤ 10200 := by
      simp only [up_eq]
      omega
    rw [times] at up
    refine ⟨?_, ?_, im, lo, hi, stale.1, stale.2, least.1, least.2, oi.1, oi.2, tradeFee, front, stays, fund,
      who.elim .inr (fun h => .inl h.1), who.elim .inr (fun h => .inl h.2), rent⟩
    · dsimp only [Audit.CoversFiveMoves]
      rw [← same]
      rw [UInt64.toNat_add, UInt64.toNat_add, up, Nat.mod_eq_of_lt (a := (fiveSteps _).toNat + _) (by omega),
        Nat.mod_eq_of_lt (by omega)] at five
      exact five
    · obtain ⟨up', less⟩ := growth (move := t.maxMoveBps) (Nat.le_trans mm im') hi'
      rw [UInt64.toNat_add, UInt64.toNat_add, up', Nat.mod_eq_of_lt (a := t.mmBps.toNat + _) (by omega),
        Nat.mod_eq_of_lt (by omega)] at one
      exact one
  · rintro ⟨five, one, im, lo, hi, s1, s2, m1, m2, o1, o2, tradeFee, front, stays, fund, r1, r2, rent⟩
    have im' := UInt64.le_iff_toNat_le.mp im
    have hi' := UInt64.le_iff_toNat_le.mp hi
    change _ ≤ 10000 at im'
    change _ ≤ 1500 at hi'
    obtain ⟨same, small⟩ := fiveSteps_toNat hi'
    dsimp only [Audit.CoversFiveMoves] at five
    rw [← same] at five
    have product : t.liqFeeBps.toNat * (fiveSteps t.maxMoveBps).toNat ≤ 10000 * 10200 :=
      Nat.mul_le_mul (by omega) small
    have times : (t.liqFeeBps * fiveSteps t.maxMoveBps).toNat = t.liqFeeBps.toNat * (fiveSteps t.maxMoveBps).toNat := by
      rw [UInt64.toNat_mul]
      exact Nat.mod_eq_of_lt (by omega)
    have up := bpsUp_toNat (x := t.liqFeeBps * fiveSteps t.maxMoveBps) (by omega)
    rw [times] at up
    refine ⟨⟨⟨im, ?_⟩, ?_⟩, ⟨lo, hi⟩, ?_, ?_, ⟨s1, s2⟩, ⟨m1, m2⟩, ⟨o1, o2⟩, ⟨⟨tradeFee, front⟩, stays⟩, fund, ?_,
      rent⟩
    · exact UInt64.le_iff_toNat_le.mpr (by omega)
    · exact UInt64.le_iff_toNat_le.mpr (by omega)
    · rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_add, up,
        Nat.mod_eq_of_lt (a := (fiveSteps _).toNat + _) (by omega), Nat.mod_eq_of_lt (by omega)]
      exact five
    · obtain ⟨up', less⟩ := growth (mm := t.mmBps) (move := t.maxMoveBps) (by omega) hi'
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_add, up',
        Nat.mod_eq_of_lt (a := t.mmBps.toNat + _) (by omega), Nat.mod_eq_of_lt (by omega)]
      exact one
    · exact r1.elim (fun free => r2.elim (fun key => .inr ⟨free, key⟩) .inl) .inl

/-! ### When it works -/

/-- What the handler reads of a call. -/
def seen (d : Call) : Seen := ⟨d.terms, d.dex.before.nextMarketId, d.dex.key, d.oracle.key, d.market.key⟩

theorem argPubkey_eval {ι : Type} {l : Nat} (x : Query.Inputs ι) (o : UInt64) (a : o.toNat + 32 ≤ l)
    (b : l ≤ 10240) : (DslPubkeyQuery.argPubkey (ι := ι) o a b).eval x = .ok (byteArrayReadPubkey x.ix o.toNat) := by
  exact rfl

theorem readKey_eval {ι : Type} {l : Nat} (x : Query.Inputs ι) (i : ι) :
    (DslPubkeyQuery.readKey (l := l) i).eval x = .ok (x.key i) := by
  exact rfl

theorem reads_iff (d : Call) (s : Seen) : (create d.c.slot).read.eval d.inputs = .ok s ↔
    d.ix.size = 217 ∧ d.mint.key = d.dex.before.quoteMint ∧ 0 < d.dex.before.nextMarketId ∧ s = seen d := by
  rw [← d.ix_size_iff 217 (by decide)]
  simp only [create]
  query_ok [Rec.Dex.q.quoteMint, Rec.Dex.eval_q.nextMarketId, Query.arg, argPubkey_eval, readKey_eval]
  constructor
  · rintro ⟨size, mint, positive, rfl⟩
    exact ⟨size, mint.symm, positive, rfl⟩
  · rintro ⟨size, mint, positive, rfl⟩
    exact ⟨size, mint.symm, positive, rfl⟩

theorem add_ok (a b r : UInt64) : (Scalar.add a b).eval = .ok r ↔ a.toNat + b.toNat < 2 ^ 64 ∧ r = a + b := by
  change (if a.toNat + b.toNat < 2 ^ 64 then Except.ok (a + b) else Except.error Err.arithmeticOverflow) = _ ↔ _
  split
  all_goals simp [*, eq_comm]

theorem computes_iff (d : Call) (n : UInt64) : ((create d.c.slot).compute (seen d) d.c.slot).eval = .ok n ↔
    d.dex.before.nextMarketId.toNat + 1 < 2 ^ 64 ∧ Sound d.terms ∧ d.terms.rentTo ≠ d.market.key ∧
    n = d.dex.before.nextMarketId + 1 := by
  simp only [create, seen, Scalar.eval_ok_bind, sound_iff, Scalar.eval_ok_require, exists_const,
    add_ok, Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · rintro ⟨rules, rent, room, same⟩
    exact ⟨room, rules, rent, same⟩
  · rintro ⟨room, rules, rent, same⟩
    exact ⟨rules, rent, room, same⟩

theorem specs_iff (d : Call) : (∀ p ∈ (create d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
    (d.dex.writable ∧ IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker) ∧
    d.market.writable ∧ d.market.signed ∧ IsRecord d.market.old d.pid Rec.Market.size 0 := by
  spec_facts [create, Rec.Dex.account, Rec.Dex.accountOf, unused]
  exact Iff.rfl

theorem meets_iff (d : Call) : d.Meets (create d.c.slot) ↔ d.Allowed := by
  constructor
  · rintro ⟨count, distinct, specs, s, n, read, computed⟩
    obtain ⟨size, mint, positive, rfl⟩ := (reads_iff d s).mp read
    obtain ⟨room, rules, rent, _⟩ := (computes_iff d n).mp computed
    obtain ⟨⟨wd, rd⟩, wm, signed, rm⟩ := (specs_iff d).mp specs
    exact ⟨count, distinct, size, wd, wm, signed, rd, mint, rm, positive, room, rules, rent⟩
  · rintro ⟨count, distinct, size, wd, wm, signed, rd, mint, rm, positive, room, rules, rent⟩
    exact ⟨count, distinct, (specs_iff d).mpr ⟨⟨wd, rd⟩, wm, signed, rm⟩, _, _,
      (reads_iff d _).mpr ⟨size, mint, positive, rfl⟩, (computes_iff d _).mpr ⟨room, rules, rent, rfl⟩⟩

theorem met (d : Call) (ok : d.ok) : d.Meets (create d.c.slot) :=
  d.met_routed create routes (safe _) (bounded _) ok

theorem works (d : Call) : d.ok ↔ d.Allowed := by
  refine ⟨fun ok => (meets_iff d).mp (met d ok), fun allowed => ?_⟩
  refine d.meets_routed create routes (safe _) (bounded _) (fun _ _ _ => rfl) (fun p listed => ?_)
    (Nat.le_of_eq allowed.2.2.1.symm) ((meets_iff d).mpr allowed)
  simp only [create, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  all_goals decide

theorem exactlyFour : Call.ExactlyThisManyAccounts :=
  Attempt.exactlyOf fun d ok => d.ran_routed routes ok

/-! ### What it does -/

/-- Everything a successful call leaves behind. -/
theorem effect (d : Call) (ok : d.ok) :
    d.OnlyChanges [d.dex.key, d.market.key] ∧ d.calls = [] ∧ d.dex.OnlyDataChanges ∧ d.market.OnlyDataChanges ∧
    d.dex.new.data = DslLifecycle.applyWordsBytes d.dex.old.data
      (Rec.Dex.set [.nextMarketId (d.dex.before.nextMarketId + 1)]).words ∧
    d.market.new.data = DslLifecycle.applyWordsBytes d.market.old.data
      (Rec.Market.init (marketOf (seen d) d.c.slot)).words := by
  obtain ⟨_, _, _, _, _, _, dexIs, _, marketIs, _⟩ := (works d).mp ok
  have ran := d.ran_routed routes ok
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 4 < 2 ^ 64 by decide)
  obtain ⟨count, v, n, saw, _, read, computed, _, quiet, wrote⟩ := Handler.ran_quiet create (safe _)
    (bounded _) (fun _ _ _ _ => rfl) d.fits ran (show 4 < 2 ^ 64 by decide)
  have target : ∀ i, d.key i = (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 4 count) 4).key i :=
    fun i => d.key_eq saw i
  obtain ⟨_, _, _, rfl⟩ := (reads_iff d v).mp read
  obtain ⟨_, _, _, rfl⟩ := (computes_iff d n).mp computed
  have listed : ∀ i : Fin 2, (d.key ((create d.c.slot).targets i),
      ((create d.c.slot).fields i (seen d) d.c.slot (d.dex.before.nextMarketId + 1)).words) ∈
      List.ofFn (fun i : Fin 2 =>
        ((trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 4 count) 4).key ((create d.c.slot).targets i),
          ((create d.c.slot).fields i (seen d) d.c.slot (d.dex.before.nextMarketId + 1)).words)) := by
    intro i
    rw [target]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  have newD : d.dex.new = _ := d.newData ok wrote (listed 0) List.not_mem_nil dexIs.1 Rec.Dex.readBytes
  have newM : d.market.new = _ := d.newData ok wrote (listed 1) List.not_mem_nil marketIs.1 Rec.Market.readBytes
  refine ⟨?_, quiet, d.onlyData ok wrote (listed 0) List.not_mem_nil dexIs.1 _,
    d.onlyData ok wrote (listed 1) List.not_mem_nil marketIs.1 _,
    (congrArg ChainAcct.data newD).trans (TypedRecord.afterWrites_eq _ _),
    (congrArg ChainAcct.data newM).trans (TypedRecord.afterWrites_eq _ _)⟩
  refine d.onlyChanges wrote (fun p member => ?_) (fun k member => (List.not_mem_nil member).elim)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
  change _ ∈ [d.key Create.dex, d.key Create.market]
  match i with
  | 0 =>
    rw [target]
    exact List.mem_cons_self
  | 1 =>
    rw [target Create.market]
    exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)

/-- The new market is the record of the handler. -/
theorem market_is (d : Call) (ok : d.ok) : d.market.after = marketOf (seen d) d.c.slot := by
  have size : d.market.old.data.size = Rec.Market.size.toNat := ((works d).mp ok).2.2.2.2.2.2.2.2.1.2.2.1
  obtain ⟨_, _, _, _, _, new⟩ := effect d ok
  change Rec.Market.readBytes d.market.new.data = _
  rw [new]
  exact Rec.Market.readBytes_init _ _ (Nat.le_of_eq size.symm)

theorem oneMoveDoesNotTake : OneMoveDoesNotTake := by
  intro d ok m size money price next value change large enough near
  have allowed : Sound d.terms := ((works d).mp ok).2.2.2.2.2.2.2.2.2.2.2.1
  have words : m = marketOf (seen d) d.c.slot := market_is d ok
  have mm : m.mmBps = d.terms.mmBps := by rw [words]; rfl
  have im : m.imBps = d.terms.imBps := by rw [words]; rfl
  have move : m.maxMoveBps = d.terms.maxMoveBps := by rw [words]; rfl
  by_cases none_ : size = 0
  · subst none_
    unfold Percolator.Core.Audit.TradeText.marginOf
    rw [ite_eq_left rfl, Nat.zero_mul]
    exact Nat.zero_le _
  have enough : divUp (value * m.imBps.toNat) 10000 + 2 ≤ money := by
    refine Nat.le_trans (Nat.add_le_add_right ?_ 2) enough
    unfold Percolator.Core.Audit.TradeText.marginOf
    rw [ite_eq_right none_]
    exact Nat.le_max_left _ _
  have rule := allowed.2.1
  rw [← mm, ← move, ← im] at rule
  have rate : m.mmBps.toNat ≤ 10000 := by
    have := UInt64.le_iff_toNat_le.mp allowed.2.2.1
    rw [← im, show (10000 : UInt64).toNat = 10000 from rfl] at this
    omega
  obtain ⟨newer, total⟩ := one_move (size := size) (price := price.toNat) (next := next.toNat) rate rule near
  have bps : 0 < 10000 := by decide
  have atNew := up_mono bps (Nat.mul_le_mul_right m.mmBps.toNat newer)
  have atOld := up_mono bps (Nat.mul_le_mul_right m.mmBps.toNat (Nat.le_add_right value
    (divUp (size * change) 1000000)))
  change _ ≤ divUp (value * m.imBps.toNat) 10000 + 2 at total
  change _ ≤ divUp ((value + divUp (size * change) 1000000) * m.mmBps.toNat) 10000 at atNew
  change _ ≤ divUp ((value + divUp (size * change) 1000000) * m.mmBps.toNat) 10000 at atOld
  change divUp ((value + divUp (size * change) 1000000) * m.mmBps.toNat) 10000 + divUp (size * change) 1000000 ≤
    _ at total
  change m.minMm.toNat ≤ divUp (value * m.mmBps.toNat) 10000 at large
  unfold Percolator.Core.Audit.TradeText.marginOf
  rw [ite_eq_right none_]
  change max (divUp (divUp (size * next.toNat) 1000000 * m.mmBps.toNat) 10000) m.minMm.toNat +
    divUp (size * change) 1000000 ≤ money
  omega

theorem dex_is (d : Call) (ok : d.ok) :
    d.dex.after = { d.dex.before with nextMarketId := d.dex.before.nextMarketId + 1 } := by
  have size : d.dex.old.data.size = 80 := ((works d).mp ok).2.2.2.2.2.2.1.2.2.1
  obtain ⟨_, _, _, _, new, _⟩ := effect d ok
  change Rec.Dex.readBytes d.dex.new.data = _
  rw [new]
  exact Rec.Dex.readBytes_set _ _ (Nat.le_of_eq size.symm)

theorem exactlyAsAsked : ExactlyAsAsked := by
  intro d ok
  obtain ⟨live, owner, size, _⟩ := ((works d).mp ok).2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, only, _, new⟩ := effect d ok
  refine ⟨only, ⟨?_, ?_, ?_, ?_⟩, (market_is d ok).trans ?_⟩
  · rw [only.2.1]
    exact live
  · rw [only.2.1]
    exact owner
  · rw [new, DslLifecycle.applyWordsBytes_size]
    exact size
  · rw [new]
    exact Rec.Market.init_marker _ _ (Nat.le_of_eq size.symm)
  · rfl

theorem marginCoversFiveMoves : MarginCoversFiveMoves := by
  intro d ok
  have rules := ((works d).mp ok).2.2.2.2.2.2.2.2.2.2.2.1
  simp only [market_is d ok]
  exact rule rules

theorem rentHasSomewhereToGo : RentHasSomewhereToGo := by
  intro d ok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rules, rent⟩ := (works d).mp ok
  simp only [market_is d ok]
  exact ⟨rules.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, rent⟩

theorem nothingElseChanges : NothingElseChanges := fun d ok =>
  have e := effect d ok
  ⟨e.1, e.2.1, e.2.2.1, dex_is d ok⟩

end Percolator.Core.Proofs.CreateMarket
