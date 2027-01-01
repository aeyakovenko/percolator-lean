import LeanSVM.Verify.DslSubWordAndSize
import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.TransactionKept
import Percolator.Core.Audit.Accounts

/-! # What a record holds after a handler wrote words into it -/
namespace Percolator.Core.Proofs.Words
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.Core Percolator.Core.Audit

/-- The data after the words are written, one after the other. -/
def put (d : ByteArray) (ws : Contract.Words) : ByteArray :=
  ws.foldl (fun d w => patch d w.1.toNat (u64ToLeBytes w.2)) d

theorem afterWrites_eq (a : ChainAcct) (ws : Contract.Words) : afterWrites a ws = put a.data ws := by
  have h (db : AccountDb) :
      ((Contract.words Pubkey.zero ws).apply db Pubkey.zero).data = put (db Pubkey.zero).data ws := by
    induction ws generalizing db with
    | nil => rfl
    | cons w ws ih =>
      refine (ih _).trans ?_
      simp only [Contract.apply, ↓reduceIte]
      rfl
  exact h _

theorem put_size (d : ByteArray) (ws : Contract.Words) : (put d ws).size = d.size := by
  induction ws generalizing d with
  | nil => rfl
  | cons w ws ih => exact (ih _).trans (patch_size ..)

/-- No word touches the `n` bytes from `o` on. -/
abbrev Clear (ws : Contract.Words) (o n : Nat) : Prop := ∀ w ∈ ws, o + n ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ o

theorem patch_other {d : ByteArray} {i j : Nat} {v : UInt64} (h : j < i ∨ i + 8 ≤ j) :
    byteArrayRead (patch d i (u64ToLeBytes v)) j = byteArrayRead d j := by
  by_cases hj : j < d.size
  · rw [patch_byte hj, byteArrayRead, dite_eq_left hj]
    split
    · rw [List.getElem?_eq_none (by change 8 ≤ _; omega)]
      rfl
    · rfl
  · rw [byteArrayRead, byteArrayRead, dite_eq_right (by rwa [patch_size]), dite_eq_right hj]

theorem byte_other {ws : Contract.Words} {j : Nat} (h : Clear ws j 1) (d : ByteArray) :
    byteArrayRead (put d ws) j = byteArrayRead d j := by
  induction ws generalizing d with
  | nil => rfl
  | cons w ws ih =>
    exact (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _).trans
      (patch_other ((h w List.mem_cons_self).imp (by omega) id))

theorem Clear.sub {ws : Contract.Words} {o n p m : Nat} (h : Clear ws o n) (a : o ≤ p) (b : p + m ≤ o + n) :
    Clear ws p m := fun w hw => (h w hw).imp (by omega) (by omega)

theorem u32_other {ws : Contract.Words} {o : Nat} (h : Clear ws o 4) (d : ByteArray) :
    byteArrayReadU32 (put d ws) o = byteArrayReadU32 d o := by
  unfold byteArrayReadU32
  rw [byte_other (h.sub (by omega) (by omega)), byte_other (h.sub (by omega) (by omega)),
    byte_other (h.sub (by omega) (by omega)), byte_other (h.sub (by omega) (by omega))]

theorem u16_other {ws : Contract.Words} {o : Nat} (h : Clear ws o 2) (d : ByteArray) :
    byteArrayReadU16 (put d ws) o = byteArrayReadU16 d o := by
  unfold byteArrayReadU16
  rw [byte_other (h.sub (by omega) (by omega)), byte_other (h.sub (by omega) (by omega))]

theorem u64_other {ws : Contract.Words} {o : Nat} (h : Clear ws o 8) (d : ByteArray) :
    byteArrayReadU64 (put d ws) o = byteArrayReadU64 d o := by
  unfold byteArrayReadU64
  rw [u32_other (h.sub (by omega) (by omega)), u32_other (h.sub (by omega) (by omega))]

theorem key_other {ws : Contract.Words} {o : Nat} (h : Clear ws o 32) (d : ByteArray) :
    byteArrayReadPubkey (put d ws) o = byteArrayReadPubkey d o := by
  unfold byteArrayReadPubkey
  rw [u64_other (h.sub (by omega) (by omega)), u64_other (h.sub (by omega) (by omega)),
    u64_other (h.sub (by omega) (by omega)), u64_other (h.sub (by omega) (by omega))]

/-- The word that was written last at `o`, or `old`. -/
def last (ws : Contract.Words) (o : Nat) (old : UInt64) : UInt64 :=
  ws.foldl (fun r w => if w.1.toNat = o then w.2 else r) old

theorem u64_put {ws : Contract.Words} {o : Nat} (h : ∀ w ∈ ws, w.1.toNat = o ∨ o + 8 ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ o)
    {d : ByteArray} (fit : o + 8 ≤ d.size) :
    byteArrayReadU64 (put d ws) o = last ws o (byteArrayReadU64 d o) := by
  induction ws generalizing d with
  | nil => rfl
  | cons w ws ih =>
    refine (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by rwa [patch_size])).trans ?_
    refine congrArg (last ws o) ?_
    dsimp only
    rcases h w List.mem_cons_self with e | e
    · rw [ite_eq_left e, ← e]
      exact Contract.byteArrayReadU64_patch_u64 (by omega)
    · rw [ite_eq_right (by omega)]
      have one : Clear [w] o 8 := fun x hx => List.mem_singleton.mp hx ▸ e
      exact u64_other one d

/-! ### Positions of a portfolio -/

/-- The position whose bytes start at `o`. -/
def legFrom (d : ByteArray) (o : Nat) : Rec.Leg :=
  ⟨byteArrayRead d o, byteArrayRead d (o + 1), byteArrayReadU16 d (o + 2), byteArrayReadU32 d (o + 4),
    byteArrayReadU64 d (o + 8), byteArrayReadPubkey d (o + 16), byteArrayReadU64 d (o + 48),
    byteArrayReadU64 d (o + 56), byteArrayReadU64 d (o + 64), byteArrayReadU64 d (o + 72),
    byteArrayReadU64 d (o + 80), byteArrayReadU64 d (o + 88), byteArrayReadU64 d (o + 96)⟩

theorem slice_u64 {d : ByteArray} {o n i : Nat} (h : i + 8 ≤ n) :
    byteArrayReadU64 (sliceBytes d o n) i = byteArrayReadU64 d (o + i) := by
  simp only [byteArrayReadU64, byteArrayReadU32, Nat.add_assoc]
  simp only [byteArrayRead_sliceBytes d o n _ (show i < n by omega),
    byteArrayRead_sliceBytes d o n _ (show i + 1 < n by omega),
    byteArrayRead_sliceBytes d o n _ (show i + 2 < n by omega),
    byteArrayRead_sliceBytes d o n _ (show i + 3 < n by omega),
    byteArrayRead_sliceBytes d o n _ (show i + 4 < n by omega),
    byteArrayRead_sliceBytes d o n _ (show i + (4 + 1) < n by omega),
    byteArrayRead_sliceBytes d o n _ (show i + (4 + 2) < n by omega),
    byteArrayRead_sliceBytes d o n _ (show i + (4 + 3) < n by omega)]

theorem slice_u32 {d : ByteArray} {o n i : Nat} (h : i + 4 ≤ n) :
    byteArrayReadU32 (sliceBytes d o n) i = byteArrayReadU32 d (o + i) := by
  simp only [byteArrayReadU32, Nat.add_assoc]
  simp only [byteArrayRead_sliceBytes d o n _ (show i < n by omega),
    byteArrayRead_sliceBytes d o n _ (show i + 1 < n by omega),
    byteArrayRead_sliceBytes d o n _ (show i + 2 < n by omega),
    byteArrayRead_sliceBytes d o n _ (show i + 3 < n by omega)]

theorem slice_u16 {d : ByteArray} {o n i : Nat} (h : i + 2 ≤ n) :
    byteArrayReadU16 (sliceBytes d o n) i = byteArrayReadU16 d (o + i) := by
  simp only [byteArrayReadU16, Nat.add_assoc]
  simp only [byteArrayRead_sliceBytes d o n _ (show i < n by omega),
    byteArrayRead_sliceBytes d o n _ (show i + 1 < n by omega)]

theorem slice_key {d : ByteArray} {o n i : Nat} (h : i + 32 ≤ n) :
    byteArrayReadPubkey (sliceBytes d o n) i = byteArrayReadPubkey d (o + i) := by
  unfold byteArrayReadPubkey
  rw [slice_u64 (by omega), slice_u64 (by omega), slice_u64 (by omega), slice_u64 (by omega)]
  simp only [Nat.add_assoc]

theorem positionIn_eq (d : ByteArray) (j : Nat) : positionIn d j = legFrom d (136 + j * 104) := by
  change Rec.Leg.readBytes (sliceBytes d (136 + j * 104) 104) = _
  generalize 136 + j * 104 = o
  have r (d : ByteArray) : Rec.Leg.readBytes d = legFrom d 0 := rfl
  rw [r]
  unfold legFrom
  simp only [Nat.zero_add]
  have b (i : Nat) (h : i < 104) := byteArrayRead_sliceBytes d o 104 i h
  have u (i : Nat) (h : i + 8 ≤ 104) := slice_u64 (d := d) (o := o) h
  rw [b 0 (by decide), b 1 (by decide), slice_u16 (by decide), slice_u32 (by decide), u 8 (by decide),
    slice_key (by decide), u 48 (by decide), u 56 (by decide), u 64 (by decide), u 72 (by decide), u 80 (by decide),
    u 88 (by decide), u 96 (by decide)]
  rfl

/-- The same place, read at its byte offset. -/
theorem positionIn_at (d : ByteArray) {j : Nat} (small : j < 256) :
    positionIn d j = Rec.Leg.readBytesAt d (Rec.Portfolio.placeOff (UInt64.ofNat j)) := by
  have base : (Rec.Portfolio.placeOff (UInt64.ofNat j)).toNat = 136 + j * 104 := by
    have a : Rec.Portfolio.size.toNat = 136 := rfl
    have b : Rec.Leg.size.toNat = 104 := rfl
    unfold Rec.Portfolio.placeOff
    rw [UInt64.toNat_add, UInt64.toNat_mul, a, b, UInt64.toNat_ofNat']
    omega
  have at_ (o : UInt64) (h : o.toNat < 104) :
      136 + j * 104 + o.toNat = (Rec.Portfolio.placeOff (UInt64.ofNat j) + o).toNat := by
    rw [UInt64.toNat_add, base]
    omega
  rw [positionIn_eq]
  unfold legFrom Rec.Leg.readBytesAt
  svm_struct_congr
    [congrArg (byteArrayRead d) base.symm, congrArg (byteArrayRead d) (at_ 1 (by decide)),
      congrArg (byteArrayReadU16 d) (at_ 2 (by decide)),
      congrArg (byteArrayReadU32 d) (at_ 4 (by decide)), congrArg (byteArrayReadU64 d) (at_ 8 (by decide)),
      congrArg (byteArrayReadPubkey d) (at_ 16 (by decide)), congrArg (byteArrayReadU64 d) (at_ 48 (by decide)),
      congrArg (byteArrayReadU64 d) (at_ 56 (by decide)), congrArg (byteArrayReadU64 d) (at_ 64 (by decide)),
      congrArg (byteArrayReadU64 d) (at_ 72 (by decide)), congrArg (byteArrayReadU64 d) (at_ 80 (by decide)),
      congrArg (byteArrayReadU64 d) (at_ 88 (by decide)),
      congrArg (byteArrayReadU64 d) (at_ 96 (by decide))]

theorem leg_other {ws : Contract.Words} {o : Nat} (h : Clear ws o 104) (d : ByteArray) :
    legFrom (put d ws) o = legFrom d o := by
  unfold legFrom
  rw [byte_other (h.sub (by omega) (by omega)), byte_other (h.sub (by omega) (by omega)),
    u16_other (h.sub (by omega) (by omega)), u32_other (h.sub (by omega) (by omega)), u64_other (h.sub (by omega)
      (by omega)), key_other (h.sub (by omega)
      (by omega)),
    u64_other (h.sub (by omega) (by omega)), u64_other (h.sub (by omega) (by omega)),
    u64_other (h.sub (by omega) (by omega)), u64_other (h.sub (by omega) (by omega)),
    u64_other (h.sub (by omega) (by omega)), u64_other (h.sub (by omega) (by omega)),
    u64_other (h.sub (by omega) (by omega))]

/-! ### Writing what is there already -/

theorem u64_bytes (d : ByteArray) (o : Nat) : u64ToLeBytes (byteArrayReadU64 d o) =
    [byteArrayRead d o, byteArrayRead d (o + 1), byteArrayRead d (o + 2), byteArrayRead d (o + 3),
      byteArrayRead d (o + 4), byteArrayRead d (o + 5), byteArrayRead d (o + 6), byteArrayRead d (o + 7)] := by
  unfold byteArrayReadU64 byteArrayReadU32 u64ToLeBytes
  simp only [List.cons.injEq, and_true, Nat.add_assoc, Nat.reduceAdd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | (exfalso; omega) | simp [-UInt32.toUInt64_shiftLeft]

theorem bytes_eq {a b : ByteArray} (size : a.size = b.size)
    (each : ∀ i < b.size, byteArrayRead a i = byteArrayRead b i) : a = b := by
  refine ByteArray.ext (Array.ext size fun i h h' => ?_)
  have := each i h'
  unfold byteArrayRead at this
  rw [dite_eq_left (show i < a.size from h), dite_eq_left (show i < b.size from h')] at this
  exact this

theorem patch_still (d : ByteArray) (o : Nat) : patch d o (u64ToLeBytes (byteArrayReadU64 d o)) = d := by
  refine bytes_eq (patch_size ..) fun i lt => ?_
  by_cases inside : o ≤ i ∧ i < o + 8
  · rw [patch_byte lt, ite_eq_left inside.1, u64_bytes]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le inside.1
    rw [Nat.add_sub_cancel_left]
    have : k < 8 := by omega
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals first | rfl | (exfalso; omega)
  · exact patch_other (by omega)

theorem put_still {d : ByteArray} : ∀ {ws : Contract.Words}, (∀ w ∈ ws, w.2 = byteArrayReadU64 d w.1.toNat) →
    put d ws = d
  | [], _ => rfl
  | w :: ws, h => by
    change put (patch d w.1.toNat (u64ToLeBytes w.2)) ws = d
    rw [h w List.mem_cons_self, patch_still]
    exact put_still fun x m => h x (List.mem_cons_of_mem _ m)

end Percolator.Core.Proofs.Words
