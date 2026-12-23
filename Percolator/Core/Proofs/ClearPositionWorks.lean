import Percolator.Core.Proofs.ClearPositionSane
import Percolator.Core.Proofs.EntryWorks

/-! # ClearDeadLeg: what is refused, and that it works for everybody (sentences 5 and 6) -/
namespace Percolator.Core.Proofs.ClearPosition
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Impl.ClearPosition Percolator.Core.Proofs.Words
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.ClearPosition Percolator.Core.Proofs.SaneStep

/-- Sentence 5. -/
theorem refusedChangesNothing : RefusedChangesNothing := fun c pid ms sg ix bounds => by
  refine ⟨fun no => ?_, fun ok => ?_⟩
  · unfold clearOk Contract.succeeded at no
    unfold runClear executeChainTxn
    cases e : handle ACC_MEM_LO (serializeTx c ms sg ix pid) with
    | ok u post => simp [e] at no
    | err _ _ => simp only [e]
  · obtain ⟨_, ran, -⟩ := ran_of_ok ok
    obtain ⟨mkt, pfl, x, _, _, _, rfl, k0, k1, saw, sat0, sat, read, -⟩ := did bounds ran
    have fits := fun m h => Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (bounds.2.1 m h)
    have s := read.status
    have size0 : _ = Rec.Market.size := sat0.exactSize _ rfl
    have size : _ = Rec.Portfolio.accountSize := sat.exactSize _ rfl
    have owner0 : (x.acct 0).owner = x.pid := sat0.owner
    have tag0 := sat0.tag _ _ rfl
    have owner : (x.acct 1).owner = x.pid := sat.owner
    have tag := sat.tag _ _ rfl
    rw [saw.acct 0, k0] at s size0 owner0 tag0
    rw [saw.acct 1, k1] at size owner tag
    refine ⟨mkt, pfl, rfl, ⟨_, owner0.trans saw.program, ?_, tag0, rfl⟩, ⟨_, owner.trans saw.program, ?_, tag, rfl⟩, s⟩
    · rw [← size0, UInt64.toNat_ofNat_of_lt' (fits mkt List.mem_cons_self)]
    · rw [← size, UInt64.toNat_ofNat_of_lt' (fits pfl (List.mem_cons_of_mem _ List.mem_cons_self))]

theorem term_le {a : Nat → Nat} {i n : Nat} (hi : i < n) : a i ≤ ((List.range n).map a).sum := by
  have h := sum_change (a := fun _ => 0) (b := fun j => if j = i then a i else 0) hi fun j ne => ite_eq_right ne
  simp only [Nat.add_zero, ↓reduceIte] at h
  have : ((List.range n).map fun j => if j = i then a i else 0).sum ≤ ((List.range n).map a).sum := by
    clear h hi
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero]
      split
      · next e =>
        subst e
        omega
      · omega
  omega

/-- The one place of a position, as the handler finds it. -/
theorem find_it {c : Chain} {p : Pubkey} {j : Nat} {mid : UInt64} (once : ((positions c p).map (·.marketId)).Nodup)
    (hj : j < 8) (used : (positionIn (c.acctOrEmpty p).data j).active ≠ 0)
    (number : (positionIn (c.acctOrEmpty p).data j).marketId = mid) :
    [0, 1, 2, 3, 4, 5, 6, 7].find? (hit (c.acctOrEmpty p).data mid) = some (UInt64.ofNat j) := by
  have all : ∀ j, (hj : j < 8) → [(0 : UInt64), 1, 2, 3, 4, 5, 6, 7][j] = UInt64.ofNat j := by decide
  have nat {a : Nat} (ha : a < 8) : (UInt64.ofNat a).toNat = a :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans ha (by decide))
  refine List.find?_eq_some_iff_getElem.mpr ⟨(hit_eq (by rw [nat hj]; exact hj)).mpr ?_, j, hj, all j hj,
    fun a ha => ?_⟩
  · rw [nat hj]
    exact ⟨used, number⟩
  · have small : a < 8 := Nat.lt_trans ha hj
    rw [all a small, Bool.not_eq_true']
    refine Bool.eq_false_iff.mpr fun yes => ?_
    have h := (hit_eq (by rw [nat small]; exact small)).mp yes
    rw [nat small] at h
    exact Nat.ne_of_lt ha (one_place once small hj h.1 used (h.2.trans number.symm))

/-- The value that the handler reads at place `i`. Its first word fixes the side, so the value names itself. -/
theorem names_itself {T : Type} {word : T → UInt64} (F : UInt64 → T) {w : UInt64} (h : ∀ u, word (F u) = w) :
    ∃ v, v = F (word v) ∧ word v = w := ⟨F w, by rw [h], h w⟩

/-- What the handler reads passes its checks if the position is as sentence 6 says. -/
theorem can_read {x : Query.Inputs (Fin 2)} {i : UInt64} (hi : i.toNat < 8) (data : x.ix.size = 1)
    (status : (Rec.Market.readBytes (x.acct 0).data).status = STATUS_ACTIVE ∨
      (Rec.Market.readBytes (x.acct 0).data).status = STATUS_WINDDOWN)
    (first : [0, 1, 2, 3, 4, 5, 6, 7].find?
      (hit (x.acct 1).data (Rec.Market.readBytes (x.acct 0).data).marketId) = some i)
    (market : (positionIn (x.acct 1).data i.toNat).market = x.key 0)
    (open_ : (positionIn (x.acct 1).data i.toNat).side ≠ SIDE_FLAT)
    (settled : (positionIn (x.acct 1).data i.toNat).entryK =
      Positions.index (Rec.Market.readBytes (x.acct 0).data) (positionIn (x.acct 1).data i.toNat).side) :
    ∃ v, Read x i v := by
  have off (o : UInt64) (h : o.toNat ≤ 96) := legOff (i := i) hi h
  have off0 : (Rec.Portfolio.size + i * Rec.Leg.size).toNat = 136 + i.toNat * 96 := by
    have := off 0 (by decide)
    rwa [UInt64.add_zero, show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at this
  have side := second_byte (x.acct 1).data (136 + i.toNat * 96)
  rw [positionIn_eq] at market open_ settled
  obtain ⟨v, value, word⟩ := names_itself (word := fun v : Place × Mine × Numbers => v.2.1.word0)
    (w := byteArrayReadU64 (x.acct 1).data (Rec.Portfolio.size + i * Rec.Leg.size).toNat)
    (fun u => (⟨Rec.Portfolio.size + i * Rec.Leg.size, shift u,
        byteArrayReadU64 (x.acct 1).data (Rec.Portfolio.size + i * Rec.Leg.size + Rec.Leg.posPnlOff).toNat == 0⟩,
      ⟨byteArrayReadU64 (x.acct 1).data (Rec.Portfolio.size + i * Rec.Leg.size).toNat,
        byteArrayReadU64 (x.acct 1).data (Rec.Portfolio.size + i * Rec.Leg.size + Rec.Leg.rawBasisOff).toNat,
        byteArrayReadU64 (x.acct 1).data (Rec.Portfolio.size + i * Rec.Leg.size + Rec.Leg.lockedMmOff).toNat,
        byteArrayReadU64 (x.acct 1).data (Rec.Portfolio.size + i * Rec.Leg.size + Rec.Leg.cachedMmOff).toNat,
        byteArrayReadU64 (x.acct 1).data (Rec.Portfolio.size + i * Rec.Leg.size + Rec.Leg.cachedImOff).toNat,
        byteArrayRead (x.acct 0).data Rec.Market.statusOff.toNat == STATUS_WINDDOWN⟩,
      ⟨byteArrayReadU64 (x.acct 0).data (Rec.Market.oiLongOff + shift u).toNat,
        byteArrayReadU64 (x.acct 0).data (Rec.Market.rawBasisLongOff + shift u).toNat,
        byteArrayReadU64 (x.acct 0).data Rec.Market.activeLegsOff.toNat,
        byteArrayReadU64 (x.acct 1).data Rec.Portfolio.capitalOff.toNat,
        byteArrayReadU64 (x.acct 1).data Rec.Portfolio.totalLockedMmOff.toNat,
        byteArrayReadU64 (x.acct 1).data Rec.Portfolio.totalMmOff.toNat,
        byteArrayReadU64 (x.acct 1).data Rec.Portfolio.totalImOff.toNat⟩)) fun _ => rfl
  rw [off0] at word
  refine ⟨v, ?_, status, first, ?_, ?_, ?_, value⟩
  · rw [data]
    rfl
  · rw [off _ (by decide)]
    exact market
  · rw [word, side]
    exact fun h => open_ (UInt8.toUInt64_inj.mp h)
  · rw [word, shift_eq side, off _ (by decide)]
    refine settled.trans (Eq.symm ?_)
    exact side_word (o := Rec.Market.kLongOff) (Rec.Market.readBytes (x.acct 0).data).kLong
      (Rec.Market.readBytes (x.acct 0).data).kShort rfl rfl

/-- Sentence 6. -/
theorem itWorks : ItWorks := by
  intro c pid dex mkt pfl l vault m ix bounds live sane backed isMkt isPfl wm wp member market open_ settled allowed
  obtain ⟨j, hj, here, used⟩ := mem_positions.mp member
  obtain ⟨totals, -, once, each⟩ := sane.2.1 pfl.key isPfl
  obtain ⟨-, number, -, sides, -, -⟩ := each l member
  rw [market] at number
  have sa : (c.acctOrEmpty mkt.key).data.size = 424 := isMkt.2.1
  have sb : (c.acctOrEmpty pfl.key).data.size = 904 := isPfl.2.1
  have apart : mkt.key ≠ pfl.key := fun e => by
    rw [e, sb] at sa
    exact absurd sa (by decide)
  have wa : metaIsWritable [mkt, pfl] mkt.key = true := by simp [metaIsWritable, wm]
  have wb : metaIsWritable [mkt, pfl] pfl.key = true := by simp [metaIsWritable, wp]
  have rich {k : Pubkey} {n : Nat} (w : metaIsWritable [mkt, pfl] k = true) (h : (c.acctOrEmpty k).data.size = n + 1) :
      (c.acctOrEmpty k).lamports ≠ 0 := by
    cases e : c.accts k with
    | some a =>
      rw [acctOrEmpty_of e]
      exact live k w a e
    | none =>
      simp only [Chain.acctOrEmpty, e] at h
      exact absurd h (Nat.succ_ne_zero _).symm
  have count : 2 ≤ [mkt, pfl].length := Nat.le_refl _
  have saw := Saw.of_inputs (c := c) (sg := []) (ix := ix) (pid := pid) count
  have run := fun a b => EntryWorks.entry_works (a := a) (b := b) (c := c) (ms := [mkt, pfl]) (sg := []) (ix := ix)
    (pid := pid) handler safe bounded PErr.aliasedAccounts bounds count (by simpa using apart) (Nat.zero_le _)
  dsimp only at run
  generalize Query.inputs c [mkt, pfl] [] ix pid (VerifiedHandler.prefixIndex 2 count) = x at saw run
  have keys := saw.keys
  simp only [List.take, List.map, List.ofFn_succ, List.ofFn_zero, List.cons.injEq] at keys
  have k0 : x.key 0 = mkt.key := keys.1.symm
  have k1 : x.key 1 = pfl.key := keys.2.1.symm
  have a0 : x.acct 0 = c.acctOrEmpty mkt.key := k0 ▸ saw.acct 0
  have a1 : x.acct 1 = c.acctOrEmpty pfl.key := k1 ▸ saw.acct 1
  have nat : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hj (by decide))
  obtain ⟨v, read⟩ : ∃ v, Read x (UInt64.ofNat j) v := by
    refine can_read (by rw [nat]; exact hj) (by rw [saw.data]; rfl) ?_ ?_ ?_ ?_ ?_
    · rw [a0]
      exact allowed.elim .inr fun h => .inl h.1
    · rw [a0, a1]
      exact find_it once hj (here ▸ used) ((congrArg Rec.Leg.marketId here).trans number)
    · rw [a1, k0, nat, here]
      exact market
    · rw [a1, nat, here]
      exact open_
    · rw [a0, a1, nat, here]
      exact settled
  obtain ⟨-, ex, en⟩ := read_value read
  rw [a0, a1, nat, here] at ex en
  -- the sums hold the position
  have inOwn (g : Rec.Leg → Nat) : g l ≤ heldIn c [pfl.key] mkt.key g := by
    have h := term_le (a := part (c.acctOrEmpty pfl.key).data mkt.key g) hj
    rw [← own_eq] at h
    have e : part (c.acctOrEmpty pfl.key).data mkt.key g j = g l := by
      unfold part
      rw [here, ite_eq_left ⟨used, market⟩]
    rw [e] at h
    simpa [heldIn_eq] using h
  have inHeader (g : Rec.Leg → UInt64) : (g l).toNat ≤ sumOf g (c.acctOrEmpty pfl.key).data := by
    have h := term_le (a := active (c.acctOrEmpty pfl.key).data g) hj
    rw [← header_sum, active_used g (here ▸ used), here] at h
    exact h
  have room : (portfolioAt c pfl.key).capital.toNat + l.lockedMm.toNat < 2 ^ 64 := by
    have paid := backed [pfl.key] (by simp)
    simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at paid
    rw [Booked.owedBy_portfolio isPfl, ite_eq_left rfl] at paid
    have small : tokens c vault < 2 ^ 64 := by
      unfold tokens
      dsimp only
      split
      · exact UInt64.toNat_lt _
      · decide
    have mine : l.lockedMm.toNat ≤ (portfolioAt c pfl.key).totalLockedMm.toNat :=
      Nat.le_trans (inHeader Rec.Leg.lockedMm) (Nat.le_of_eq totals.1.symm)
    omega
  obtain ⟨sL, sS, -, sN⟩ := sane.1 [pfl.key] (by simp) (by simpa using isPfl) mkt.key isMkt
  have nL := inOwn (units SIDE_LONG)
  have nS := inOwn (units SIDE_SHORT)
  have nN := inOwn (fun l => if l.side = SIDE_FLAT then 0 else 1)
  rw [ite_eq_right open_] at nN
  have mine : l.rawBasis.toNat ≤ (sideUnits l m).toNat := by
    unfold sideUnits
    rcases sides.resolve_left open_ with s | s
    · simp only [units, s, ↓reduceIte] at nL
      simp only [s, beq_self_eq_true, ↓reduceIte]
      exact Nat.le_trans nL sL
    · simp only [units, s, ↓reduceIte] at nS
      rw [s, ite_eq_right (by decide)]
      exact Nat.le_trans nS sS
  have ok : v.2.1.windsDown = true ∨ held v.2.1 v.2.2 = 0 := by
    rw [ex, en]
    exact allowed.imp (fun h => beq_iff_eq.mpr h) fun h => h.2
  obtain ⟨new, compute⟩ := closeOne_works (p := v.1) c.slot ok (by rw [ex, en]; exact mine)
    (by rw [en]; exact Nat.le_trans nN sN) (by rw [ex, en]; exact room)
    (by rw [ex, en]; exact Nat.le_trans (inHeader Rec.Leg.lockedMm) (Nat.le_of_eq totals.1.symm))
    (by rw [ex, en]; exact Nat.le_trans (inHeader Rec.Leg.cachedMm) (Nat.le_of_eq totals.2.1.symm))
    (by rw [ex, en]; exact Nat.le_trans (inHeader Rec.Leg.cachedIm) (Nat.le_of_eq totals.2.2.1.symm))
  have specs : ∀ p ∈ handler.specs, p.2.Sat x p.1 := by
    intro p hp
    simp only [handler, DslMultiWrite.VerifiedHandlerNEv.mk2, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact { writable := fun _ => (saw.writable 0).trans (k0 ▸ wa), signer := fun h => absurd h (by decide)
              owner := (congrArg _ a0).trans (isMkt.1.trans saw.program.symm)
              minSize := fun _ => by rw [a0, sa]; decide
              exactSize := fun _ h => by
                obtain rfl := Option.some.inj h
                rw [a0, sa]
                rfl
              magic := fun _ _ h => nomatch h
              tag := fun _ _ h => by
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
                rw [a0]
                exact isMkt.2.2.1
              lamports := fun _ => by
                rw [a0]
                exact rich wa sa }
    · exact { writable := fun _ => (saw.writable 1).trans (k1 ▸ wb), signer := fun h => absurd h (by decide)
              owner := (congrArg _ a1).trans (isPfl.1.trans saw.program.symm)
              minSize := fun _ => by rw [a1, sb]; decide
              exactSize := fun _ h => by
                obtain rfl := Option.some.inj h
                rw [a1, sb]
                rfl
              magic := fun _ _ h => nomatch h
              tag := fun _ _ h => by
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
                rw [a1]
                exact isPfl.2.2.1
              lamports := fun _ => by
                rw [a1]
                exact rich wb sb }
  have distinct : ∀ p ∈ handler.distinct, x.key p.1 ≠ x.key p.2 := by
    intro p hp
    simp only [handler, DslMultiWrite.VerifiedHandlerNEv.mk2, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact fun e => apart (k0.symm.trans (e.trans k1))
  obtain ⟨post, done⟩ := run v new ⟨specs, distinct, read_iff.mpr ⟨_, read⟩, compute⟩
    (st := serializeTx c [mkt, pfl] [] ix pid) rfl rfl rfl
  unfold clearOk Contract.succeeded
  rw [same, CheckedDispatch.exactly_run bounds rfl]
  change (match handler.entry getClockSlot PErr.aliasedAccounts ACC_MEM_LO (serializeTx c [mkt, pfl] [] ix pid) with
    | .ok _ _ => true
    | .err _ _ => false) = true
  rw [done]

end Percolator.Core.Proofs.ClearPosition
