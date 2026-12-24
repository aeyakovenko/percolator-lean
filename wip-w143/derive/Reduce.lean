import Percolator.Core.Audit.Accounts
import Percolator.Core.Proofs.TradePage
import Percolator.Core.Proofs.Program
import Percolator.Insurance.Proofs.WithdrawPromises
/-! Who only gives up contracts is never asked for more margin, and really gets smaller. Both trades (Ops 11 and 23) and
the takeover (Op 15) move contracts with one function, `move`, on one side of one market: `removes` contracts leave a
position of `had` units, and `adds` contracts go to somebody else on the same side. Here are the old statements, of
`move` itself and in the page's word `marginNeeded`. Then two short ones about refusals.

Old theorems of PromiseCoreLiqAndAdl, Program (main) and AbstractInsuranceSpecs. A name without a file is in this one.
- reduce_only_never_increases_risk: reduces (the numbers), move_reduces (the function),
  seller, buyer (every accepted trade)
- compiled_close_strictly_reduces_position: move_strict, Shares.move_keeps
- entrypoint_invalid_opcodes_err: unknown_refused, unknown (the error's number is not promised)
- entrypoint_empty_ix_err: unknown_refused (the same)
- withdraw_exact_payout_nonzero: payout_nonzero
-/
set_option autoImplicit false
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl.TradeSides (move)
open Percolator.Core.Impl.Settle (Side)
open Percolator.Core.Impl.TradeMoney (split)
open Percolator.Core.Proofs.TradeSides
namespace DeriveReduce

theorem divUp_mono {a a' d d' : Nat} (pos : 0 < d) (pos' : 0 < d') (h : a' * d ≤ a * d') :
    divUp a' d' ≤ divUp a d := by
  by_cases z' : a' = 0
  · simp [divUp, z']
  have z : a ≠ 0 := by
    intro z
    rw [z, Nat.zero_mul] at h
    have := Nat.mul_pos (Nat.pos_of_ne_zero z') pos
    omega
  unfold divUp
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have up : a ≤ (a + d - 1) / d * d := by
    have := Nat.lt_div_mul_add (a := a + d - 1) pos
    omega
  have : a' ≤ (a + d - 1) / d * d' := by
    refine Nat.le_of_mul_le_mul_right ?_ pos
    calc a' * d ≤ a * d' := h
      _ ≤ (a + d - 1) / d * d * d' := Nat.mul_le_mul_right _ up
      _ = (a + d - 1) / d * d' * d := Nat.mul_right_comm ..
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pos', Nat.succ_mul]
  omega

/-- On a side with no more contracts than units, `contractsUp` is one formula. -/
theorem contracts_eq {l : Rec.Leg} {m : Rec.Market} (cut : (sideContracts l m).toNat ≤ (sideUnits l m).toNat)
    (some : 0 < (sideUnits l m).toNat) :
    contractsUp l m = divUp (l.rawBasis.toNat * (sideContracts l m).toNat) (sideUnits l m).toNat := by
  unfold contractsUp
  dsimp only
  rw [ite_eq_right (by omega)]
  split
  · next whole =>
    rw [Nat.le_antisymm cut whole]
    unfold divUp
    by_cases z : l.rawBasis.toNat = 0
    · simp [z]
    · have := Nat.mul_pos (Nat.pos_of_ne_zero z) some
      rw [ite_eq_right (by omega), Nat.add_sub_assoc (by omega), Nat.add_comm, Nat.add_mul_div_right _ _ some,
        Nat.div_eq_of_lt (by omega), Nat.zero_add]
  · rfl

/-- `reduce_only_never_increases_risk`, of the numbers in the records: `red` units leave a position, the side keeps at
least all other units, and has no more contracts than before. Then the position stands for no more contracts than
before, and needs no more margin, at any price and any rate. -/
theorem reduces {l l' : Rec.Leg} {m m' : Rec.Market} {red : Nat} (bps : UInt64)
    (goes : l'.rawBasis.toNat + red = l.rawBasis.toNat) (part : l.rawBasis.toNat ≤ (sideUnits l m).toNat)
    (units : (sideUnits l m).toNat ≤ (sideUnits l' m').toNat + red)
    (contracts : (sideContracts l' m').toNat ≤ (sideContracts l m).toNat)
    (cut : (sideContracts l m).toNat ≤ (sideUnits l m).toNat)
    (cut' : (sideContracts l' m').toNat ≤ (sideUnits l' m').toNat)
    (uncut : sideContracts l m = sideUnits l m → sideContracts l' m' = sideUnits l' m')
    (price : m'.markPrice = m.markPrice) (floor : m'.minMm = m.minMm) :
    l'.rawBasis.toNat ≤ l.rawBasis.toNat ∧ contractsUp l' m' ≤ contractsUp l m ∧
      marginNeeded l' m' bps ≤ marginNeeded l m bps := by
  have size : contractsUp l' m' ≤ contractsUp l m := by
    by_cases none' : (sideUnits l' m').toNat = 0
    · simp [contractsUp, none']
    by_cases gone : l'.rawBasis.toNat = 0
    · simp [contractsUp, gone, divUp]
    rw [contracts_eq cut (by omega), contracts_eq cut' (by omega)]
    refine divUp_mono (by omega) (by omega) ?_
    generalize l.rawBasis.toNat = u at *
    generalize l'.rawBasis.toNat = u' at *
    generalize (sideUnits l m).toNat = U at *
    generalize (sideUnits l' m').toNat = U' at *
    generalize (sideContracts l m).toNat = C at *
    have less : u' * U ≤ u * U' := by
      subst goes
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le part
      have h1 := Nat.mul_le_mul_left (u' + red) (show u' + b ≤ U' by omega)
      refine Nat.le_trans ?_ h1
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm red u']
      omega
    calc u' * (sideContracts l' m').toNat * U ≤ u' * C * U :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ contracts)
      _ = u' * U * C := Nat.mul_right_comm ..
      _ ≤ u * U' * C := Nat.mul_le_mul_right _ less
      _ = u * C * U' := Nat.mul_right_comm ..
  refine ⟨by omega, size, ?_⟩
  unfold marginNeeded
  dsimp only
  rw [price, floor]
  by_cases none' : l'.rawBasis = 0
  · rw [ite_eq_left none']
    exact Nat.zero_le _
  have some : l.rawBasis ≠ 0 := by
    intro z
    rw [z] at goes
    exact none' (UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero] at goes ⊢; omega))
  rw [ite_eq_right none', ite_eq_right some]
  have mono (d : Nat) (pos : 0 < d) {a b : Nat} (h : a ≤ b) : divUp a d ≤ divUp b d :=
    divUp_mono pos pos (Nat.mul_le_mul_right _ h)
  have value := mono BPS_DEN.toNat (by decide) (Nat.mul_le_mul_right bps.toNat
    (mono POS_SCALE.toNat (by decide) (Nat.mul_le_mul_right m.markPrice.toNat size)))
  have cushion : (if sideUnits l' m' ≤ sideContracts l' m' then 0 else divUp (contractsUp l' m') 2_000_000) ≤
      if sideUnits l m ≤ sideContracts l m then 0 else divUp (contractsUp l m) 2_000_000 := by
    by_cases whole : sideUnits l m ≤ sideContracts l m
    · have same := uncut (UInt64.toNat_inj.mp (Nat.le_antisymm cut (UInt64.le_iff_toNat_le.mp whole)))
      rw [ite_eq_left whole, ite_eq_left (UInt64.le_iff_toNat_le.mpr (Nat.le_of_eq (congrArg UInt64.toNat same.symm)))]
      exact Nat.le_refl _
    · rw [ite_eq_right whole]
      split
      · exact Nat.zero_le _
      · exact mono _ (by decide) size
  omega

/-- **What the program's `move` does to the one who gives contracts up.** The two records `l`, `l'` hold the position
before and after, `m` and `m'` the market with the side that `move` changes. Nobody takes over more than is given up. -/
theorem move_reduces {s s' : Side} {had held removes adds taken added : UInt64} (hC : s.contracts ≤ s.units)
    (hHad : had ≤ s.units) (hHeld : held.toNat = worth s.units.toNat s.contracts.toNat had.toNat)
    (hr : removes ≤ held) (h : (move s had held removes adds).eval = .ok (s', taken, added)) (over : adds ≤ removes)
    {l l' : Rec.Leg} {m m' : Rec.Market} (bps : UInt64)
    (before : l.rawBasis = had ∧ sideContracts l m = s.contracts ∧ sideUnits l m = s.units)
    (after : l'.rawBasis = had - taken ∧ sideContracts l' m' = s'.contracts ∧ sideUnits l' m' = s'.units)
    (price : m'.markPrice = m.markPrice) (floor : m'.minMm = m.minMm) :
    l'.rawBasis.toNat ≤ l.rawBasis.toNat ∧ contractsUp l' m' ≤ contractsUp l m ∧
      marginNeeded l' m' bps ≤ marginNeeded l m bps := by
  obtain ⟨-, enough, units, contracts, less, -, -, -, -, -, uncut⟩ := move_ok hC hHad hHeld hr h
  obtain ⟨b1, b2, b3⟩ := before
  obtain ⟨a1, a2, a3⟩ := after
  rw [UInt64.le_iff_toNat_le] at hC hHad less over
  have left := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr enough)
  refine reduces (red := taken.toNat) bps ?_ ?_ ?_ ?_ ?_ ?_ ?_ price floor
  · rw [a1, b1, left]
    omega
  · rw [b1, b3]
    exact hHad
  · rw [b3, a3]
    omega
  · rw [a2, b2]
    omega
  · rw [b2, b3]
    exact hC
  · rw [a2, a3]
    exact less
  · rw [a2, a3, b2, b3]
    exact fun same => (uncut same).1

/-- `compiled_close_strictly_reduces_position`: who gives up a contract loses at least one unit, no more than they had
or the side has, and the side had the contracts. That the contracts per unit do not fall is `Shares.move_keeps`. -/
theorem move_strict {s s' : Side} {had held removes adds taken added : UInt64} (hC : s.contracts ≤ s.units)
    (hHad : had ≤ s.units) (hHeld : held.toNat = worth s.units.toNat s.contracts.toNat had.toNat)
    (hr : removes ≤ held) (h : (move s had held removes adds).eval = .ok (s', taken, added)) (some : 0 < removes) :
    had.toNat - taken.toNat < had.toNat ∧ taken.toNat ≤ had.toNat ∧ taken.toNat ≤ s.units.toNat ∧
      removes.toNat ≤ s.contracts.toNat := by
  obtain ⟨-, enough, -, contracts, -, -, -, remover, -, -, -⟩ := move_ok hC hHad hHeld hr h
  rw [UInt64.le_iff_toNat_le] at hC hHad hr
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_zero] at some
  have pos : 0 < s.units.toNat := by
    refine Nat.pos_of_ne_zero fun z => ?_
    rw [z, show s.contracts.toNat = 0 by omega, show had.toNat = 0 by omega] at hHeld
    simp [worth] at hHeld
    omega
  rw [worth_eq hC pos] at hHeld
  have heldLe : held.toNat ≤ s.contracts.toNat := by
    rw [hHeld]
    refine Nat.div_le_of_le_mul ?_
    exact Nat.mul_le_mul_right _ hHad
  have goes : taken.toNat ≠ 0 := by
    intro z
    simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require] at h
    obtain ⟨_, -, taken', h2, _, -, _, -, _, -, h⟩ := h
    simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    rw [Scalar.eval_ite] at h2
    by_cases c : removes = held
    · rw [decide_eq_true c] at h2
      obtain rfl := Except.ok.inj h2
      rw [z, Nat.zero_mul, Nat.zero_div] at hHeld
      omega
    · rw [decide_eq_false c] at h2
      have := (mulDivCeil_exact h2).2.2.2.1
      rw [z, Nat.zero_mul] at this
      have := Nat.mul_pos some pos
      omega
  omega

/-! ### In every accepted trade -/
open Percolator.Core.Audit.TradeText Percolator.Core.Proofs Percolator.Core.Audit.Positions

/-- A portfolio that has a record in the market has the one that was stored. -/
theorem of_stored {c : Chain} {p k : Pubkey} {id : UInt64} {y : Impl.TradeFill.Position} {l : Rec.Leg}
    (stored : TradeDone.Stored c p k id y) (is : l ∈ legsIn c p k) :
    ∃ l, legsIn c p k = [l] ∧ TradeDone.Holds l k id y := by
  unfold TradeDone.Stored at stored
  split at stored
  · rw [stored] at is
    exact absurd is List.not_mem_nil
  · exact stored

/-- Who is long and sells, and is still long, needs no more margin in this market, at any rate. The market's price is
the same before and after. -/
theorem seller {d : Deal} {matcher : List Pubkey} (done : TradeDone.Done d matcher)
    (sane : Sane d.before d.pid d.dex) {f : Fill} (mem : f ∈ d.fills) (bps : UInt64) {l l' : Rec.Leg}
    (was : l ∈ legsIn d.before f.seller f.market) (is : l' ∈ legsIn d.after f.seller f.market)
    (long : l.side = SIDE_LONG) (long' : l'.side = SIDE_LONG) :
    l'.rawBasis.toNat ≤ l.rawBasis.toNat ∧ contractsUp l' (f.m d.after) ≤ contractsUp l (f.m d.before) ∧
      marginNeeded l' (f.m d.after) bps ≤ marginNeeded l (f.m d.before) bps := by
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := TradeDone.filled done mem
  have sound := TradeDone.sound done sane mem
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, hs, hl, -, -, -, -, -, mvL, mvS, -, -, -, -,
    -, pb, -⟩ := (TradeFill.fill_ok fd.run).parts
  have bt := TradeEffects.split_parts (UInt64.ofNat f.qty) heldShort heldLong true
  have bf := TradeEffects.split_parts (UInt64.ofNat f.qty) heldShort heldLong false
  dsimp only at bt bf mvL mvS
  simp only [ite_true, Bool.false_eq_true, ite_false] at bt bf
  have hold : (TradeDone.read d.before f.seller f.market).long = l.rawBasis := by
    have person : PortfolioOf d.before d.pid d.dex f.seller := by
      rcases (done.markets f mem).2 with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
      · exact done.records.2
      · exact done.records.1
    rcases TradeDone.one_record (k := f.market) sane person with none_ | ⟨l1, one, -⟩
    · rw [none_] at was
      exact absurd was List.not_mem_nil
    · have same : l = l1 := List.mem_singleton.mp (one ▸ was)
      unfold TradeDone.read
      rw [one, same]
      exact ite_eq_left (same ▸ long)
  have after := fd.seller
  obtain ⟨l1, one, held⟩ := of_stored after is
  rw [one, List.mem_singleton] at is
  subst is
  have side := held.side
  have some : b'.long ≠ 0 := by
    intro z
    rw [long'] at side
    simp only [z, ne_eq, not_true_eq_false, ite_false] at side
    split at side <;> exact absurd side (by decide)
  have flat : b'.short = 0 :=
    ((TradeEffects.one_side_after fd.run sound).2).resolve_left some
  have units := pb.units.1
  have all := (move_ok sound.cut.1 (UInt64.le_iff_toNat_le.mpr (by have := sound.within.1; omega)) hl
    (UInt64.le_iff_toNat_le.mpr bf.2.1) mvL).all
  have kept : ((split (UInt64.ofNat f.qty) heldShort heldLong).charged false).toNat = 0 := by
    refine Nat.eq_zero_of_not_pos fun open_ => some ?_
    rw [units, all ((bf.2.2 open_).trans hl), UInt64.sub_self]
  have after : f.m d.after = TradeDone.marketWith (f.m d.before) m' := fd.market
  rw [after]
  refine move_reduces sound.cut.1 (UInt64.le_iff_toNat_le.mpr (by have := sound.within.1; omega)) hl
    (UInt64.le_iff_toNat_le.mpr bf.2.1) mvL (UInt64.le_iff_toNat_le.mpr (by omega)) bps
    ⟨hold.symm, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ rfl rfl
  · simp [sideContracts, long, TradeDone.bookOf]
  · simp [sideUnits, long, TradeDone.bookOf]
  · rw [held.numbers.1, ← units]
    show b'.long + b'.short = _
    rw [flat, UInt64.add_zero]
  · simp [sideContracts, long', TradeDone.marketWith]
  · simp [sideUnits, long', TradeDone.marketWith]
theorem notLong : (SIDE_SHORT == SIDE_LONG) = false := by decide
/-- The same for who is short and buys, and is still short. -/
theorem buyer {d : Deal} {matcher : List Pubkey} (done : TradeDone.Done d matcher)
    (sane : Sane d.before d.pid d.dex) {f : Fill} (mem : f ∈ d.fills) (bps : UInt64) {l l' : Rec.Leg}
    (was : l ∈ legsIn d.before f.buyer f.market) (is : l' ∈ legsIn d.after f.buyer f.market)
    (short : l.side = SIDE_SHORT) (short' : l'.side = SIDE_SHORT) :
    l'.rawBasis.toNat ≤ l.rawBasis.toNat ∧ contractsUp l' (f.m d.after) ≤ contractsUp l (f.m d.before) ∧
      marginNeeded l' (f.m d.after) bps ≤ marginNeeded l (f.m d.before) bps := by
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := TradeDone.filled done mem
  have sound := TradeDone.sound done sane mem
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, hs, hl, -, -, -, -, -, mvL, mvS, -, -, -, -,
    pa, -, -⟩ := (TradeFill.fill_ok fd.run).parts
  have bt := TradeEffects.split_parts (UInt64.ofNat f.qty) heldShort heldLong true
  have bf := TradeEffects.split_parts (UInt64.ofNat f.qty) heldShort heldLong false
  dsimp only at bt bf mvL mvS
  simp only [ite_true, Bool.false_eq_true, ite_false] at bt bf
  have hold : (TradeDone.read d.before f.buyer f.market).short = l.rawBasis := by
    have person : PortfolioOf d.before d.pid d.dex f.buyer := by
      rcases (done.markets f mem).2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact done.records.1
      · exact done.records.2
    rcases TradeDone.one_record (k := f.market) sane person with none_ | ⟨l1, one, -⟩
    · rw [none_] at was
      exact absurd was List.not_mem_nil
    · have same : l = l1 := List.mem_singleton.mp (one ▸ was)
      unfold TradeDone.read
      rw [one, same]
      exact ite_eq_left (same ▸ short)
  have after := fd.buyer
  obtain ⟨l1, one, held⟩ := of_stored after is
  rw [one, List.mem_singleton] at is
  subst is
  have side := held.side
  have some : a'.short ≠ 0 := by
    intro z
    rw [short'] at side
    simp only [z, ne_eq, not_true_eq_false, ite_false] at side
    split at side <;> exact absurd side (by decide)
  have flat : a'.long = 0 :=
    ((TradeEffects.one_side_after fd.run sound).1).resolve_right some
  have units := pa.units.2
  have all := (move_ok sound.cut.2 (UInt64.le_iff_toNat_le.mpr (by have := sound.within.2; omega)) hs
    (UInt64.le_iff_toNat_le.mpr bt.2.1) mvS).all
  have kept : ((split (UInt64.ofNat f.qty) heldShort heldLong).charged true).toNat = 0 := by
    refine Nat.eq_zero_of_not_pos fun open_ => some ?_
    rw [units, all ((bt.2.2 open_).trans hs), UInt64.sub_self]
  have after : f.m d.after = TradeDone.marketWith (f.m d.before) m' := fd.market
  rw [after]
  refine move_reduces sound.cut.2 (UInt64.le_iff_toNat_le.mpr (by have := sound.within.2; omega)) hs
    (UInt64.le_iff_toNat_le.mpr bt.2.1) mvS (UInt64.le_iff_toNat_le.mpr (by omega)) bps
    ⟨hold.symm, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ rfl rfl
  · simp [sideContracts, short, notLong, TradeDone.bookOf]
  · simp [sideUnits, short, notLong, TradeDone.bookOf]
  · rw [held.numbers.1, ← units]
    show a'.long + a'.short = _
    rw [flat, UInt64.zero_add]
  · simp [sideContracts, short', notLong, TradeDone.marketWith]
  · simp [sideUnits, short', notLong, TradeDone.marketWith]

/-- An instruction that is empty or begins with a byte that is not in the page's list never succeeds, whatever the
accounts and signers are. Of the old `isDeadOp`, 15 and 26 are operations now. -/
theorem unknown_refused (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (bounds : AgaveTxBounds c ms sg ix)
    (bad : ix.size = 0 ∨ byteArrayRead ix 0 ∉ Percolator.Core.Audit.Program.opcodes) :
    ¬ Ran program c ms sg ix pid c' := fun ran => by
  obtain ⟨some, listed⟩ := onlyListed c c' ms sg ix pid bounds ran
  exact bad.elim (by omega) (· listed)
/-- The first bytes that no operation has. -/
theorem unknown (op : UInt8) (is : op = 1 ∨ op = 3 ∨ op = 18 ∨ op = 20 ∨ 27 ≤ op.toNat) :
    op ∉ Percolator.Core.Audit.Program.opcodes := by
  revert op
  decide +kernel

/-- `withdraw_exact_payout_nonzero`: a withdrawal that succeeds pays at least 1. -/
theorem payout_nonzero {kind : Percolator.InsuranceModule.PoolKind} (d : Percolator.Insurance.Audit.Withdraw kind)
    (ok : d.ok) : 0 < d.payout := by
  obtain ⟨-, -, -, some, least⟩ := (Percolator.Insurance.Proofs.WithdrawPromises.onlyAndAlways.2 d).1 ok
  omega
end DeriveReduce
#print axioms DeriveReduce.seller
#print axioms DeriveReduce.buyer
#print axioms DeriveReduce.move_reduces
#print axioms DeriveReduce.move_strict
#print axioms DeriveReduce.unknown_refused
#print axioms DeriveReduce.unknown
#print axioms DeriveReduce.payout_nonzero
