import Percolator.Core.Proofs.ClearPositionSane
import LeanSVM.Verify.TransactionHandlerWorks

/-! # ClearDeadLeg: what is refused, and that it works for everybody (sentences 5 and 6) -/
namespace Percolator.Core.Proofs.ClearPosition
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.Query
open LeanSVM.Verify.VerifiedHandler (prefixIndex)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Impl.ClearPosition Percolator.Core.Proofs.Words
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.ClearPosition Percolator.Core.Proofs.SaneStep

/-- Sentence 5. -/
theorem refusedChangesNothing : RefusedChangesNothing := fun c pid ms sg ix bounds => by
  refine ⟨fun no => ?_, fun ok => ?_⟩
  · unfold clearOk Contract.succeeded at no
    unfold runClear executeChainTxn
    cases e : clearEntry ACC_MEM_LO (serializeTx c ms sg ix pid) with
    | ok u post => simp [e] at no
    | err _ _ => simp only [e]
  · obtain ⟨_, _, ran, -⟩ := ran_of_ok ok
    obtain ⟨mkt, pfl, x, j, new, rfl, k0, k1, saw, sat, read, -⟩ := did bounds ran
    have sat0 := sat (Clear.mkt, Rec.Market.account { writable := true }) (List.Mem.head _)
    have sat1 := sat (Clear.pfl, Rec.Portfolio.accountOf Rec.Portfolio.accountSize { writable := true })
      (List.Mem.tail _ (List.Mem.head _))
    have fits := fun m h => Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (bounds.2.1 m h)
    have size {n : Nat} {v : UInt64} (h : n < 2 ^ 64) (e : UInt64.ofNat n = v) : n = v.toNat := by
      rw [← e, UInt64.toNat_ofNat_of_lt' h]
    have at0 : x.acct Clear.mkt = c.acctOrEmpty mkt.key := k0 ▸ saw.acct Clear.mkt
    have at1 : x.acct Clear.pfl = c.acctOrEmpty pfl.key := k1 ▸ saw.acct Clear.pfl
    have size0 : UInt64.ofNat (x.acct Clear.mkt).data.size = 424 := sat0.exactSize 424 rfl
    have size1 : UInt64.ofNat (x.acct Clear.pfl).data.size = 904 := sat1.exactSize 904 rfl
    have owner0 : (x.acct Clear.mkt).owner = x.pid := sat0.owner
    have owner1 : (x.acct Clear.pfl).owner = x.pid := sat1.owner
    have tag0 := sat0.tag _ _ rfl
    have tag1 := sat1.tag _ _ rfl
    have s := read.status
    rw [at0] at s size0 owner0 tag0
    rw [at1] at size1 owner1 tag1
    have s' : (marketAt c mkt.key).status = STATUS_ACTIVE ∨ (marketAt c mkt.key).status = STATUS_WINDDOWN := by
      exact s
    exact ⟨mkt, pfl, rfl, ⟨_, owner0.trans saw.program,
        size (fits mkt List.mem_cons_self) size0, tag0, rfl⟩,
      ⟨_, owner1.trans saw.program,
        size (fits pfl (List.mem_cons_of_mem _ List.mem_cons_self)) size1, tag1, rfl⟩, s'⟩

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
  have hit_eq {i : UInt64} (small : i.toNat < 8) : hit (c.acctOrEmpty p).data mid i = true ↔
      (positionIn (c.acctOrEmpty p).data i.toNat).active ≠ 0 ∧ (positionIn (c.acctOrEmpty p).data i.toNat).marketId =
          mid := by
    rw [position_at _ small]
    unfold hit
    rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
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

/-- The handler succeeds if its accounts pass and its read and its calculation do. -/
private theorem succeeds {c : Chain} {pid : Pubkey} {mkt pfl : TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {v new}
    (bounds : AgaveTxBounds c [mkt, pfl] sg ix) (count : 2 ≤ [mkt, pfl].length) (apart : mkt.key ≠ pfl.key)
    (long : (1 : UInt64).toNat ≤ ix.size)
    (specs : ∀ q ∈ (clear c.slot).specs, q.2.Sat (trailingInputs c [mkt, pfl] sg ix pid (prefixIndex 2 count) 2) q.1)
    (read : (clear c.slot).read.eval (trailingInputs c [mkt, pfl] sg ix pid (prefixIndex 2 count) 2) = .ok v)
    (compute : ((clear c.slot).compute v c.slot).eval = .ok new) : clearOk c pid [mkt, pfl] sg ix = true := by
  have saw : Saw (trailingInputs c [mkt, pfl] sg ix pid (prefixIndex 2 count) 2) c [mkt, pfl] sg ix pid :=
    have s := Saw.of_inputs (c := c) (sg := sg) (ix := ix) (pid := pid) count
    ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  have keys := saw.keys
  simp only [List.take, List.map, List.ofFn_succ, List.ofFn_zero, List.cons.injEq] at keys
  have k0 := keys.1.symm
  have k1 := keys.2.1.symm
  have distinct : ∀ p ∈ (clear c.slot).distinct,
      (trailingInputs c [mkt, pfl] sg ix pid (prefixIndex 2 count) 2).key p.1 ≠
        (trailingInputs c [mkt, pfl] sg ix pid (prefixIndex 2 count) 2).key p.2 := by
    intro p hp
    simp only [clear, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact fun e => apart (k0.symm.trans (e.trans k1))
    · exact fun e => apart (k0.symm.trans (e.symm.trans k1))
  have unique : (([mkt, pfl].take 2).map TxAccMeta.key).Nodup := by simpa using apart
  let dep : Deployment :=
    { progId := pid, entrypoint := Handler.entry clear getClockSlot PErr.aliasedAccounts, isOffCurve := fun _ => False,
      isProgPda := fun _ => False, userSigns := fun _ => True, pdaSigns := fun _ => True }
  obtain ⟨_, _, _, post, done, -⟩ := Handler.works_no_call clear (safe c.slot) (bounded c.slot)
    (dupErr := PErr.aliasedAccounts) dep (c := c) (ms := [mkt, pfl]) (sg := sg) (ix := ix)
    (cpi := defaultCpiHandler) (linked := []) (returns := (serializeTx c [mkt, pfl] sg ix pid).cpiReturnDataHandler)
    (defaultCpiHandler_satisfies_cpiPolicyNested pid) unlinked_nil rfl (fun _ _ => Or.inl ⟨trivial, fun f => f⟩)
    bounds count unique long specs distinct
    read compute (fun _ => rfl)
  unfold clearOk Contract.succeeded
  rw [entry_eq, CheckedDispatch.exactly_run bounds rfl]
  change (match Handler.entry clear getClockSlot PErr.aliasedAccounts ACC_MEM_LO (serializeTx c [mkt, pfl] sg ix pid)
      with
    | .ok _ _ => true
    | .err _ _ => false) = true
  have same : LeanSVM.Verify.Handler.start c [mkt, pfl] sg ix pid defaultCpiHandler []
      (serializeTx c [mkt, pfl] sg ix pid).cpiReturnDataHandler = serializeTx c [mkt, pfl] sg ix pid := rfl
  change Handler.entry clear getClockSlot PErr.aliasedAccounts ACC_MEM_LO _ = _ at done
  rw [same] at done
  rw [done]

/-- Sentence 6. -/
theorem itWorks : ItWorks := by
  intro c pid dex mkt pfl sg l vault m ix bounds live sane backed isMkt isPfl wm wp member market open_ settled allowed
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
  let x := trailingInputs c [mkt, pfl] sg ix pid (prefixIndex 2 count) 2
  have saw : Saw x c [mkt, pfl] sg ix pid :=
    have s := Saw.of_inputs (c := c) (sg := sg) (ix := ix) (pid := pid) count
    ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  have keys := saw.keys
  simp only [List.take, List.map, List.ofFn_succ, List.ofFn_zero, List.cons.injEq] at keys
  have k0 : x.key Clear.mkt = mkt.key := keys.1.symm
  have k1 : x.key Clear.pfl = pfl.key := keys.2.1.symm
  have a0 : x.acct Clear.mkt = c.acctOrEmpty mkt.key := k0 ▸ saw.acct Clear.mkt
  have a1 : x.acct Clear.pfl = c.acctOrEmpty pfl.key := k1 ▸ saw.acct Clear.pfl
  have nat : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hj (by decide))
  have small : (UInt64.ofNat j).toNat < 8 := by rw [nat]; exact hj
  have leg := position_at (c.acctOrEmpty pfl.key).data small
  rw [nat, here] at leg
  have mr : marketAt c mkt.key = Rec.Market.readBytes (c.acctOrEmpty mkt.key).data := rfl
  have read : Read x (UInt64.ofNat j) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [saw.data]
      rfl
    · rw [a0]
      have al : (marketAt c mkt.key).status = STATUS_WINDDOWN ∨
          ((marketAt c mkt.key).status = STATUS_ACTIVE ∧ contracts l (marketAt c mkt.key) = 0) := allowed
      rw [mr] at al
      exact al.elim .inr fun h => .inl h.1
    · rw [a0, a1]
      rw [mr] at number
      exact find_it once hj (here ▸ used) ((congrArg Rec.Leg.marketId here).trans number)
    · rw [a1, k0, ← market, leg]
    · rw [a1]
      rw [leg] at open_
      exact open_
  obtain ⟨ex, en⟩ := seen_eq a0 a1 small
  rw [nat, here] at ex en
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
  have wound : (mineSeen (seenOf x (UInt64.ofNat j))).windsDown = true ∨
      held (mineSeen (seenOf x (UInt64.ofNat j))) (numbersSeen (seenOf x (UInt64.ofNat j))) = 0 := by
    rw [ex, en]
    exact allowed.imp (fun h => beq_iff_eq.mpr h) fun h => h.2
  have settled' : (seenOf x (UInt64.ofNat j)).entryK = (if (seenOf x (UInt64.ofNat j)).side == SIDE_LONG
      then (seenOf x (UInt64.ofNat j)).kLong else (seenOf x (UInt64.ofNat j)).kShort) := by
    change (Rec.Leg.readBytesAt (x.acct Clear.pfl).data (Rec.Portfolio.placeOff (UInt64.ofNat j))).entryK =
      if (Rec.Leg.readBytesAt (x.acct Clear.pfl).data (Rec.Portfolio.placeOff (UInt64.ofNat j))).side == SIDE_LONG
      then (Rec.Market.readBytes (x.acct Clear.mkt).data).kLong
      else (Rec.Market.readBytes (x.acct Clear.mkt).data).kShort
    rw [a0, a1]
    have st : l.entryK = index (marketAt c mkt.key) l.side := settled
    rw [leg, mr] at st
    simp only [beq_iff_eq]
    exact st
  obtain ⟨new, compute⟩ := closeOne_works settled' wound (by rw [ex, en]; exact mine)
    (by rw [en]; exact Nat.le_trans nN sN) (by rw [ex, en]; exact room)
    (by rw [ex, en]; exact Nat.le_trans (inHeader Rec.Leg.lockedMm) (Nat.le_of_eq totals.1.symm))
    (by rw [ex, en]; exact Nat.le_trans (inHeader Rec.Leg.cachedMm) (Nat.le_of_eq totals.2.1.symm))
    (by rw [ex, en]; exact Nat.le_trans (inHeader Rec.Leg.cachedIm) (Nat.le_of_eq totals.2.2.1.symm))
  have specs : ∀ p ∈ (clear c.slot).specs, p.2.Sat x p.1 := by
    intro p hp
    simp only [clear, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact { writable := fun _ => (saw.writable Clear.mkt).trans (k0 ▸ wa), signer := fun h => absurd h (by decide)
              owner := (congrArg _ a0).trans (isMkt.1.trans saw.program.symm)
              minSize := fun _ => by rw [a0, sa]; decide
              magic := fun _ _ h => nomatch h
              tag := fun _ _ h => by
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
                rw [a0]
                exact isMkt.2.2.1
              exactSize := fun _ h => by
                obtain rfl := Option.some.inj h
                rw [a0, sa]
                rfl
              lamports := fun _ => by
                rw [a0]
                exact rich wa sa }
    · exact { writable := fun _ => (saw.writable Clear.pfl).trans (k1 ▸ wb), signer := fun h => absurd h (by decide)
              owner := (congrArg _ a1).trans (isPfl.1.trans saw.program.symm)
              minSize := fun _ => by rw [a1, sb]; decide
              magic := fun _ _ h => nomatch h
              tag := fun _ _ h => by
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
                rw [a1]
                exact isPfl.2.2.1
              exactSize := fun _ h => by
                obtain rfl := Option.some.inj h
                rw [a1, sb]
                rfl
              lamports := fun _ => by
                rw [a1]
                exact rich wb sb }
  exact succeeds bounds count apart (show UInt64.toNat 1 ≤ 1 by decide) specs
    ((read_iff c.slot x _).mpr ⟨_, read, rfl⟩) compute

/-- A call of the handler that succeeded, whatever called programs would do, succeeds. -/
theorem ok_of_ran {c c' : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {calls}
    (bounds : AgaveTxBounds c ms sg ix) (ran : RanCalling clearEntry c ms sg ix pid c' calls) :
    clearOk c pid ms sg ix = true := by
  rw [entry_eq] at ran
  obtain ⟨two, ran⟩ := RanCalling.exactly bounds ran (show 2 < 2 ^ 64 by decide)
  obtain ⟨count, v, new, -, sat, read, computed, apart, -, -⟩ :=
    Handler.ran_quiet clear (safe _) (bounded _) (fun _ _ _ _ => rfl) bounds ran (show 2 < 2 ^ 64 by decide)
  match ms, two with
  | [mkt, pfl], _ =>
    have keys := (Saw.of_inputs (c := c) (sg := sg) (ix := ix) (pid := pid) count).keys
    simp only [List.take, List.map, List.ofFn_succ, List.ofFn_zero, List.cons.injEq] at keys
    have long : (1 : UInt64).toNat ≤ ix.size := by
      obtain ⟨j, checks, -⟩ := (read_iff _ _ _).mp read
      have size := congrArg UInt64.toNat checks.ix
      have data : (trailingInputs c [mkt, pfl] sg ix pid (prefixIndex 2 count) 2).ix = ix :=
        (Saw.of_inputs (c := c) (sg := sg) (ix := ix) (pid := pid) count).data
      rw [data] at size
      rw [UInt64.toNat_ofNat'] at size
      exact size ▸ Nat.mod_le _ _
    refine succeeds bounds count (fun e => ?_) long sat read computed
    exact apart 0 1 (by decide) (keys.1.symm.trans (e.trans keys.2.1))

end Percolator.Core.Proofs.ClearPosition
