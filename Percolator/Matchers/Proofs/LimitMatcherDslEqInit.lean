import Percolator.Matchers.Proofs.LimitMatcherDslRef
import Percolator.Matchers.Proofs.LimitMatcherDslBytes
import Percolator.Matchers.Proofs.LimitMatcherDslClear

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Percolator.LimitMatcher.DslEq

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI Percolator Percolator.LimitMatcher
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslSubWordAndSize LeanSVM.Verify.HandlerContract

/-- The 32 bytes at `k` lie outside the book's 896 data bytes at `d`. -/
def Apart (d k : Ptr) : Prop :=
  ∀ c : UInt64, c.toNat < 32 → ¬ (k + c - d).toNat < 896

theorem apart_of_disjoint {d k : Ptr} (h : LeanSVM.Verify.spansDisjoint d BookOff.size k 32)
    (hd : d.toNat + 896 < 2 ^ 64) (hk : k.toNat + 32 ≤ 2 ^ 64) : Apart d k := by
  intro c hc
  unfold LeanSVM.Verify.spansDisjoint at h
  have hb : BookOff.size.toNat = 896 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  rw [hb, h32] at h
  have hkc : (k + c).toNat = k.toNat + c.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_sub, hkc]
  rcases h with h | h
  · have mod : (2 ^ 64 - d.toNat + (k.toNat + c.toNat)) % 2 ^ 64 = k.toNat + c.toNat - d.toNat := by
      rw [show 2 ^ 64 - d.toNat + (k.toNat + c.toNat) = k.toNat + c.toNat - d.toNat + 2 ^ 64 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [mod]
    omega
  · have mod : (2 ^ 64 - d.toNat + (k.toNat + c.toNat)) % 2 ^ 64 = 2 ^ 64 - d.toNat + (k.toNat + c.toNat) :=
      Nat.mod_eq_of_lt (by omega)
    rw [mod]
    omega

/-- `u` differs from `t` only inside the book's data bytes. -/
def InBook (d : Ptr) (t u : SvmState) : Prop :=
  ∀ x, ¬ (x - d).toNat < 896 → u.mem x = t.mem x

theorem mem_writeU64_out (s : SvmState) (a x v : UInt64) (h : ¬ (x - a).toNat < 8) :
    (s.writeU64 a v).mem x = s.mem x := by
  rw [near_iff] at h
  have e : a + 4 + 1 = a + 5 ∧ a + 4 + 2 = a + 6 ∧ a + 4 + 2 + 1 = a + 7 ∧ a + 2 + 1 = a + 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      simp only [UInt64.add_assoc]
      rfl
  have e7 : a + 6 + 1 = a + 7 := by
    rw [UInt64.add_assoc]
    rfl
  simp only [not_or] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [e.1, e.2.1, e.2.2.1, e.2.2.2, e7, beq_iff_eq, h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]

theorem inBook_write {d c v : UInt64} {t u : SvmState} (h : InBook d t u) (hc : c.toNat + 8 ≤ 896) :
    InBook d t (u.writeU64 (d + c) v) := by
  intro x hx
  rw [mem_writeU64_out u (d + c) x v (by
    rw [toNat_sub_slot]
    have hb := (x - d).toNat_lt
    have mod : (2 ^ 64 - c.toNat + (x - d).toNat) % 2 ^ 64 = (x - d).toNat - c.toNat := by
      rw [show 2 ^ 64 - c.toNat + (x - d).toNat = (x - d).toNat - c.toNat + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [mod]
    omega)]
  exact h x hx

theorem readU64_congr (t u : SvmState) (a : UInt64) (h : ∀ i : UInt64, i.toNat < 8 → u.mem (a + i) = t.mem (a + i)) :
    u.readU64 a = t.readU64 a := by
  have h0 := h 0 (by decide)
  rw [UInt64.add_zero] at h0
  simp only [SvmState.readU64, SvmState.readU32, SvmState.readU16]
  have e : a + 4 + 1 = a + 5 ∧ a + 4 + 2 = a + 6 ∧ a + 4 + 2 + 1 = a + 7 ∧ a + 2 + 1 = a + 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      simp only [UInt64.add_assoc]
      rfl
  simp only [e.1, e.2.1, e.2.2.1, e.2.2.2]
  have e7 : a + 6 + 1 = a + 7 := by
    rw [UInt64.add_assoc]
    rfl
  have e8 : a + 4 + 3 = a + 7 := by
    rw [UInt64.add_assoc]
    rfl
  simp only [e7, e8, h0, h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
    h 6 (by decide), h 7 (by decide)]

theorem read_key {d k m : UInt64} {t u : SvmState} (h : InBook d t u) (ha : Apart d k) (hm : m.toNat ≤ 24) :
    u.readU64 (k + m) = t.readU64 (k + m) := by
  apply readU64_congr
  intro i hi
  apply h
  rw [UInt64.add_assoc]
  apply ha
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The four word writes of one public key at `d + c`. -/
def putKey (u : SvmState) (d c : UInt64) (v : Pubkey) : SvmState :=
  (((u.writeU64 (d + c) v.w0).writeU64 (d + (c + 8)) v.w1).writeU64 (d + (c + 16)) v.w2).writeU64 (d + (c + 24)) v.w3

theorem inBook_putKey {d c : UInt64} {v : Pubkey} {t u : SvmState} (h : InBook d t u) (hc : c.toNat + 32 ≤ 896) :
    InBook d t (putKey u d c v) := by
  have off : ∀ m : UInt64, m.toNat ≤ 24 → (c + m).toNat + 8 ≤ 896 := by
    intro m hm
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  exact inBook_write (inBook_write (inBook_write (inBook_write h (by omega)) (off 8 (by decide)))
    (off 16 (by decide))) (off 24 (by decide))

theorem pubkeyCopy_app {d k c : UInt64} {t u : SvmState} (h : InBook d t u) (ha : Apart d k)
    (hc : c.toNat + 32 ≤ 896) {β : Type} (f : Unit → SolanaM β) :
    (pubkeyCopy (d + c) k >>= f) u = f () (putKey u d c (readPubkey t k)) := by
  have off : ∀ m : UInt64, m.toNat ≤ 24 → (c + m).toNat + 8 ≤ 896 := by
    intro m hm
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  have h1 := inBook_write (v := t.readU64 k) h (show c.toNat + 8 ≤ 896 by omega)
  have h2 := inBook_write (v := t.readU64 (k + 8)) h1 (off 8 (by decide))
  have h3 := inBook_write (v := t.readU64 (k + 16)) h2 (off 16 (by decide))
  have r0 : u.readU64 k = t.readU64 k := by
    have := read_key (m := 0) h ha (by decide)
    rwa [UInt64.add_zero] at this
  have r1 := read_key (m := 8) h1 ha (by decide)
  have r2 := read_key (m := 16) h2 ha (by decide)
  have r3 := read_key (m := 24) h3 ha (by decide)
  have run : (pubkeyCopy (d + c) k >>= f) u =
      (let u1 := u.writeU64 (d + c) (u.readU64 k)
       let u2 := u1.writeU64 (d + c + 8) (u1.readU64 (k + 8))
       let u3 := u2.writeU64 (d + c + 16) (u2.readU64 (k + 16))
       f () (u3.writeU64 (d + c + 24) (u3.readU64 (k + 24)))) := by
    show SolanaM.bind _ f u = _
    unfold SolanaM.bind pubkeyCopy
    rfl
  rw [run]
  simp only [UInt64.add_assoc, r0, r1, r2, r3]
  rfl

theorem magic_status (s : SvmState) (d : UInt64) :
    (s.writeU32 (d + 0) MAGIC_MRET).writeU32 (d + 4) 0 = s.writeU64 (d + 0) MAGIC_MRET.toUInt64 := by
  rw [UInt64.add_zero]
  rfl

theorem init_tail (d o p x : Ptr) (ho : Apart d o) (hp : Apart d p) (hx : Apart d x) (t : SvmState) :
    (loadPubkeyAt o 0 >>= fun a => loadPubkeyAt p 0 >>= fun b => loadPubkeyAt x 0 >>= fun c =>
      zeroWords (d + 0) 0 (UInt64.ofNat 112) >>= fun _ =>
      storeU64 d BookOff.magic MAGIC_MRET.toUInt64 >>= fun _ =>
      storeU64 d BookOff.owner a.w0 >>= fun _ => storeU64 d (BookOff.owner + 8) a.w1 >>= fun _ =>
      storeU64 d (BookOff.owner + 16) a.w2 >>= fun _ => storeU64 d (BookOff.owner + 24) a.w3 >>= fun _ =>
      storeU64 d BookOff.percolatorProg b.w0 >>= fun _ => storeU64 d (BookOff.percolatorProg + 8) b.w1 >>= fun _ =>
      storeU64 d (BookOff.percolatorProg + 16) b.w2 >>= fun _ =>
      storeU64 d (BookOff.percolatorProg + 24) b.w3 >>= fun _ =>
      storeU64 d BookOff.dex c.w0 >>= fun _ => storeU64 d (BookOff.dex + 8) c.w1 >>= fun _ =>
      storeU64 d (BookOff.dex + 16) c.w2 >>= fun _ => storeU64 d (BookOff.dex + 24) c.w3 >>= fun _ =>
      Pure.pure ()) t =
    (zeroWords d 0 (BookOff.size >>> 3) >>= fun _ => storeU32 d BookOff.magic MAGIC_MRET >>= fun _ =>
      storeU32 d BookOff.status 0 >>= fun _ => pubkeyCopy (d + BookOff.owner) o >>= fun _ =>
      pubkeyCopy (d + BookOff.percolatorProg) p >>= fun _ => pubkeyCopy (d + BookOff.dex) x) t := by
  have zero : zeroWords d 0 (UInt64.ofNat 112) t = .ok () (zeroed t d 896) := by
    have h := zeroWords_eq d 112 (by decide) 0 t
    rwa [UInt64.add_zero] at h
  have hz : InBook d t (zeroed t d 896) := fun y hy => ite_eq_right hy
  have hm := inBook_write (c := 0) (v := MAGIC_MRET.toUInt64) hz (by decide)
  have h1 := inBook_putKey (c := BookOff.owner) (v := readPubkey t o) hm (by decide)
  have h2 := inBook_putKey (c := BookOff.percolatorProg) (v := readPubkey t p) h1 (by decide)
  have left : ∀ {β : Type} (k : Ptr) (f : Pubkey → SolanaM β), (loadPubkeyAt k 0 >>= f) t = f (readPubkey t k) t := by
    intro β k f
    show SolanaM.bind _ f t = _
    unfold SolanaM.bind
    rw [(loadPubkeyAt_ok_iff k 0 (readPubkey t (k + 0)) t t).mpr ⟨rfl, rfl⟩, UInt64.add_zero]
  have zb : ∀ {β : Type} (f : Unit → SolanaM β),
      (zeroWords d 0 (UInt64.ofNat 112) >>= f) t = f () (zeroed t d 896) := by
    intro β f
    show SolanaM.bind _ f t = _
    unfold SolanaM.bind
    rw [zero]
  have st64 : ∀ {β : Type} (off v : UInt64) (f : Unit → SolanaM β) (u : SvmState),
      (storeU64 d off v >>= f) u = f () (u.writeU64 (d + off) v) := fun _ _ _ _ => rfl
  have st32 : ∀ {β : Type} (off : UInt64) (v : UInt32) (f : Unit → SolanaM β) (u : SvmState),
      (storeU32 d off v >>= f) u = f () (u.writeU32 (d + off) v) := fun _ _ _ _ => rfl
  have size : BookOff.size >>> 3 = UInt64.ofNat 112 := rfl
  have copyLast : ∀ (u : SvmState), InBook d t u →
      pubkeyCopy (d + BookOff.dex) x u = .ok () (putKey u d BookOff.dex (readPubkey t x)) := by
    intro u hu
    have h := pubkeyCopy_app (c := BookOff.dex) hu hx (by decide) (fun _ => (Pure.pure () : SolanaM Unit))
    rw [bind_pure_unit] at h
    exact h
  rw [left, left, left, UInt64.add_zero, zb, size, zb]
  simp only [st64, st32]
  have mm : ((zeroed t d 896).writeU32 (d + BookOff.magic) MAGIC_MRET).writeU32 (d + BookOff.status) 0 =
      (zeroed t d 896).writeU64 (d + 0) MAGIC_MRET.toUInt64 := magic_status _ d
  rw [mm, pubkeyCopy_app (c := BookOff.owner) hm ho (by decide),
    pubkeyCopy_app (c := BookOff.percolatorProg) h1 hp (by decide), copyLast _ h2]
  rfl

theorem handleInitBook_eq_of (input : Ptr) (s : SvmState)
    (apart : ∀ ctx owner prog dex ix pid s1,
      parseStrict4 input PErr.aliasedAccounts s = .ok (ctx, owner, prog, dex, ix, pid) s1 →
      Apart ctx.dataPtr owner.keyPtr ∧ Apart ctx.dataPtr prog.keyPtr ∧ Apart ctx.dataPtr dex.keyPtr) :
    handleInitBook input s = Ref.handleInitBook input s := by
  unfold handleInitBook Ref.handleInitBook
  simp only [LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Verify.VerifiedHandler.AccountSpec.check,
    Query.argByteAt, Query.argAt, Query.byte, Query.word, Query.tag, Query.size, Query.lamports,
    Query.requireLamports, Query.same, Query.writable,
    Query.signer, Query.check, Query.branch, Key.ptr, LeanSVM.Verify.DslEvent.slot4, Dsl.signerSpec, Dsl.bookSpec,
    Dsl.readKey]
  cases hP : parseStrict4 input PErr.aliasedAccounts s with
  | err e t => simp only [Bind.bind, SolanaM.bind, hP]
  | ok r t =>
    obtain ⟨ctx, owner, prog, dex, ix, pid⟩ := r
    obtain ⟨ho, hp, hx⟩ := apart _ _ _ _ _ _ _ hP
    have hB : ∀ {β : Type} (f : _ → SolanaM β), (parseStrict4 input PErr.aliasedAccounts >>= f) s =
        f (ctx, owner, prog, dex, ix, pid) t := fun f => by
      show SolanaM.bind _ f s = _
      unfold SolanaM.bind
      rw [hP]
    rw [hB, hB]
    refine congrFun ?_ t
    simp only [sm_bind_assoc, sm_pure_bind, ge_iff_le, UInt64.zero_le, decide_true, require_true, query_pure_run,
      gt_iff_lt, UInt64.lt_irrefl, ↓reduceIte, Bool.false_eq_true]
    repeat' (refine bind_congr_fun _ _ _ fun _ => ?_)
    exact funext (init_tail ctx.dataPtr owner.keyPtr prog.keyPtr dex.keyPtr ho hp hx)

/-- On a serialized runtime input every non-duplicate account's key lies outside account 0's data. -/
theorem apart_of_valid {s : SvmState} {input : Ptr} {accs : List LeanSVM.Verify.SerializedAccSpec} {ixLen : UInt64}
    (hv : LeanSVM.Verify.ValidSerializedInput s input accs ixLen) (h4 : 4 ≤ accs.length)
    (hdup : (accs[0]'(by omega)).isDup = false) {j : Nat} (hj : 1 ≤ j) (hj4 : j < 4) :
    Apart (AccountView.dataPtr (LeanSVM.Verify.accPtr input accs 0))
      (AccountView.keyPtr (LeanSVM.Verify.accPtr input accs j)) := by
  intro c hc
  have h0 := hv.accPtr_toNat (k := 0) (by omega)
  have hJ := hv.accPtr_toNat (k := j) (by omega)
  have hMono := LeanSVM.Verify.accOffsetNat_mono (accs := accs) (i := 1) (j := j) hj (by omega)
  have hOne := LeanSVM.Verify.accOffsetNat_succ (accs := accs) (k := 0) (by omega)
  have hStride : 984 ≤ (accs[0]'(by omega)).stride.toNat := by
    have hslot := hv.slotsValid 0 (by omega)
    unfold LeanSVM.Verify.ValidAccSlot at hslot
    simp only [hdup, Bool.false_eq_true, ↓reduceIte] at hslot
    have hb := (LeanSVM.Verify.accStride_bounds _ hslot.2.2.2.2.2.2.2.2).1
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    unfold LeanSVM.Verify.SerializedAccSpec.stride
    simp only [hdup, Bool.false_eq_true, ↓reduceIte]
    omega
  have hTot := LeanSVM.Verify.accOffsetNat_add_stride_le_total (accs := accs) (k := j) (by omega)
  have hNo := hv.noWrap
  have zero : LeanSVM.Verify.accOffsetNat accs 0 = 0 := by
    cases accs
    all_goals rfl
  rw [zero, Nat.zero_add] at hOne
  rw [zero, Nat.add_zero] at h0
  have hD : (AccountView.dataPtr (LeanSVM.Verify.accPtr input accs 0)).toNat =
      (LeanSVM.Verify.accPtr input accs 0).toNat + 88 := by
    show (LeanSVM.Verify.accPtr input accs 0 + 88).toNat = _
    rw [UInt64.toNat_add, show (88 : UInt64).toNat = 88 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hK : (AccountView.keyPtr (LeanSVM.Verify.accPtr input accs j)).toNat =
      (LeanSVM.Verify.accPtr input accs j).toNat + 8 := by
    show (LeanSVM.Verify.accPtr input accs j + 8).toNat = _
    rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hStrideJ : 40 ≤ (accs[j]'(by omega)).stride.toNat ∨ (accs[j]'(by omega)).stride.toNat = 8 := by
    have hslot := hv.slotsValid j (by omega)
    unfold LeanSVM.Verify.ValidAccSlot at hslot
    unfold LeanSVM.Verify.SerializedAccSpec.stride
    cases h : (accs[j]'(by omega)).isDup
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hslot ⊢
      have hb := (LeanSVM.Verify.accStride_bounds _ hslot.2.2.2.2.2.2.2.2).1
      omega
    · exact Or.inr rfl
  have hKC : (AccountView.keyPtr (LeanSVM.Verify.accPtr input accs j) + c).toNat =
      (LeanSVM.Verify.accPtr input accs 0).toNat + LeanSVM.Verify.accOffsetNat accs j + 8 + c.toNat := by
    rw [UInt64.toNat_add, hK, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [UInt64.toNat_sub, hKC, hD]
  have mod : (2 ^ 64 - ((LeanSVM.Verify.accPtr input accs 0).toNat + 88) +
      ((LeanSVM.Verify.accPtr input accs 0).toNat + LeanSVM.Verify.accOffsetNat accs j + 8 + c.toNat)) %
      2 ^ 64 = LeanSVM.Verify.accOffsetNat accs j + c.toNat - 80 := by
    rw [show 2 ^ 64 - ((LeanSVM.Verify.accPtr input accs 0).toNat + 88) +
      ((LeanSVM.Verify.accPtr input accs 0).toNat + LeanSVM.Verify.accOffsetNat accs j + 8 + c.toNat) =
      LeanSVM.Verify.accOffsetNat accs j + c.toNat - 80 + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  rw [mod]
  omega

theorem handleInitBook_eq {s : SvmState} {input : Ptr} {accs : List LeanSVM.Verify.SerializedAccSpec} {ixLen : UInt64}
    (hv : LeanSVM.Verify.ValidSerializedInput s input accs ixLen) :
    handleInitBook input s = Ref.handleInitBook input s := by
  apply handleInitBook_eq_of
  intro ctx owner prog dex ix pid s1 h
  obtain ⟨_, h4, e0, e1, e2, e3, _, _, d0, _⟩ := hv.parseStrict4_ok h
  subst e0 e1 e2 e3
  exact ⟨apart_of_valid hv h4 d0 (by omega) (by omega), apart_of_valid hv h4 d0 (by omega) (by omega),
    apart_of_valid hv h4 d0 (by omega) (by omega)⟩

end Percolator.LimitMatcher.DslEq
