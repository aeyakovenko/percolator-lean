/-
`handleDepositK` (on `Query.CpiUpdate2`) equals its pre-port text for every input and state. The `PortEq` lemmas and
the proof of `handleDepositSeq_eq` were written by ripsolve `port.sh`; the store-order step at the top is by hand.
-/
import Percolator.InsuranceModule
import LeanSVM.Verify.Query
import Percolator.Insurance.Proofs.InsuranceInitPoolRefine
namespace PortEq
private theorem ite_bind_eq {α β : Type} (c : Prop) [Decidable c] (a b : LeanSVM.SolanaM α) (f : α → LeanSVM.SolanaM β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by
    split
    all_goals rfl
private theorem bind_done_eq (m : LeanSVM.SolanaM Unit) : (m >>= fun _ => pure ()) = m := by
  funext s; change LeanSVM.SolanaM.bind m (fun _ => LeanSVM.SolanaM.pure ()) s = m s
  unfold LeanSVM.SolanaM.bind LeanSVM.SolanaM.pure; cases m s
  all_goals rfl

private theorem ge_zero_eq (n : UInt64) : (n ≥ 0) = True := eq_true (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))
private theorem ge_ofNat_zero_eq (n : UInt64) : (n ≥ UInt64.ofNat 0) = True := ge_zero_eq n
private theorem require_true_eq (e : UInt64) : LeanSVM.SolanaM.require true e = pure () := rfl

/-! State by state: a read is a term, so its place among the checks does not matter; a check that is known to hold is dropped. -/
section Run
open LeanSVM
variable {α β : Type} {s : SvmState} {p o e : UInt64}
/-- Program `m` in state `s`. Written `m s`, Lean would put every `have` in front of `m` in at once. -/
abbrev At (m : SolanaM α) (s : SvmState) : SvmStep α := m s
private theorem run_u8 {f : UInt8 → SolanaM β} : At (loadU8 p o >>= f) s = At (f (s.readU8 (p + o))) s := rfl
private theorem run_u16 {f : UInt16 → SolanaM β} : At (loadU16 p o >>= f) s = At (f (s.readU16 (p + o))) s := rfl
private theorem run_u32 {f : UInt32 → SolanaM β} : At (loadU32 p o >>= f) s = At (f (s.readU32 (p + o))) s := rfl
private theorem run_u64 {f : UInt64 → SolanaM β} : At (loadU64 p o >>= f) s = At (f (s.readU64 (p + o))) s := rfl
private theorem run_put8 {v : UInt8} {f : Unit → SolanaM β} : At (storeU8 p o v >>= f) s = At (f ()) (s.writeU8 (p + o) v) := rfl
private theorem run_put16 {v : UInt16} {f : Unit → SolanaM β} : At (storeU16 p o v >>= f) s = At (f ()) (s.writeU16 (p + o) v) := rfl
private theorem run_put32 {v : UInt32} {f : Unit → SolanaM β} : At (storeU32 p o v >>= f) s = At (f ()) (s.writeU32 (p + o) v) := rfl
private theorem run_put64 {v : UInt64} {f : Unit → SolanaM β} : At (storeU64 p o v >>= f) s = At (f ()) (s.writeU64 (p + o) v) := rfl
private theorem run_raw8 {q : UInt64} {f : UInt8 → SolanaM β} : At (rawLoadU8 q >>= f) s = At (f (s.readU8 q)) s := rfl
private theorem run_rawput8 {q : UInt64} {v : UInt8} {f : Unit → SolanaM β} : At (rawStoreU8 q v >>= f) s = At (f ()) (s.writeU8 q v) := rfl
private theorem run_rawlast8 {q : UInt64} {v : UInt8} : At (rawStoreU8 q v) s = .ok () (s.writeU8 q v) := rfl
private theorem run_raw16 {q : UInt64} {f : UInt16 → SolanaM β} : At (rawLoadU16 q >>= f) s = At (f (s.readU16 q)) s := rfl
private theorem run_rawput16 {q : UInt64} {v : UInt16} {f : Unit → SolanaM β} : At (rawStoreU16 q v >>= f) s = At (f ()) (s.writeU16 q v) := rfl
private theorem run_rawlast16 {q : UInt64} {v : UInt16} : At (rawStoreU16 q v) s = .ok () (s.writeU16 q v) := rfl
private theorem run_raw32 {q : UInt64} {f : UInt32 → SolanaM β} : At (rawLoadU32 q >>= f) s = At (f (s.readU32 q)) s := rfl
private theorem run_rawput32 {q : UInt64} {v : UInt32} {f : Unit → SolanaM β} : At (rawStoreU32 q v >>= f) s = At (f ()) (s.writeU32 q v) := rfl
private theorem run_rawlast32 {q : UInt64} {v : UInt32} : At (rawStoreU32 q v) s = .ok () (s.writeU32 q v) := rfl
private theorem run_raw64 {q : UInt64} {f : UInt64 → SolanaM β} : At (rawLoadU64 q >>= f) s = At (f (s.readU64 q)) s := rfl
private theorem run_rawput64 {q : UInt64} {v : UInt64} {f : Unit → SolanaM β} : At (rawStoreU64 q v >>= f) s = At (f ()) (s.writeU64 q v) := rfl
private theorem run_rawlast64 {q : UInt64} {v : UInt64} : At (rawStoreU64 q v) s = .ok () (s.writeU64 q v) := rfl
private theorem run_last8 {v : UInt8} : At (storeU8 p o v) s = .ok () (s.writeU8 (p + o) v) := rfl
private theorem run_last16 {v : UInt16} : At (storeU16 p o v) s = .ok () (s.writeU16 (p + o) v) := rfl
private theorem run_last32 {v : UInt32} : At (storeU32 p o v) s = .ok () (s.writeU32 (p + o) v) := rfl
private theorem run_last64 {v : UInt64} : At (storeU64 p o v) s = .ok () (s.writeU64 (p + o) v) := rfl
private theorem run_check {c : Bool} {f : Unit → SolanaM β} : At (SolanaM.require c e >>= f) s = if c = true then At (f ()) s else .err e s := by
  cases c
  all_goals rfl
private theorem run_ite {c : Prop} [Decidable c] {a b : SolanaM β} : At (if c then a else b) s = if c then At a s else At b s := by
  split
  all_goals rfl
private theorem run_done {a : α} : At (pure a : SolanaM α) s = .ok a s := rfl
private theorem and_ite {a b : Prop} [Decidable a] [Decidable b] {x y : SvmStep β} : (if a ∧ b then x else y) = if a then if b then x else y else y := by
  by_cases h : a
  all_goals simp only [h, true_and, false_and, ite_true, ite_false]
private theorem both_if {c : Prop} [Decidable c] {x y x' y' : SvmStep β} (h : c → x = x') (g : ¬ c → y = y') : (if c then x else y) = if c then x' else y' := by
  split
  · exact h ‹_›
  · exact g ‹_›
private theorem left_if {c : Prop} [Decidable c] {x y z : SvmStep β} (h : c) (g : x = z) : (if c then x else y) = z := (ite_eq_left h).trans g
private theorem right_if {c : Prop} [Decidable c] {x y z : SvmStep β} (h : c) (g : z = x) : z = (if c then x else y) := g.trans (ite_eq_left h).symm
private theorem both_call {m : SolanaM α} {f g : α → SolanaM β} (h : ∀ a t, At (f a) t = At (g a) t) : At (m >>= f) s = At (m >>= g) s := by
  change SolanaM.bind m f s = SolanaM.bind m g s
  unfold SolanaM.bind
  cases m s
  · exact h _ _
  · rfl
private theorem both_ite_call {c : Prop} [Decidable c] {a b a' b' : SolanaM α} {f g : α → SolanaM β} (h : c → At a s = At a' s) (h' : ¬ c → At b s = At b' s)
    (r : ∀ x t, At (f x) t = At (g x) t) : At ((if c then a else b) >>= f) s = At ((if c then a' else b') >>= g) s := by
  change SolanaM.bind _ f s = SolanaM.bind _ g s
  have e : (if c then a else b) s = (if c then a' else b') s := by
    split
    · exact h ‹_›
    · exact h' ‹_›
  unfold SolanaM.bind
  rw [e]
  cases (if c then a' else b') s
  · exact r _ _
  · rfl
private theorem left_ite_call {c : Prop} [Decidable c] {a b : SolanaM α} {f : α → SolanaM β} {z : SvmStep β} (h : c → At (a >>= f) s = z) (h' : ¬ c → At (b >>= f) s = z) :
    At ((if c then a else b) >>= f) s = z := by
  split
  · exact h ‹_›
  · exact h' ‹_›
private theorem right_ite_call {c : Prop} [Decidable c] {a b : SolanaM α} {f : α → SolanaM β} {z : SvmStep β} (h : c → z = At (a >>= f) s) (h' : ¬ c → z = At (b >>= f) s) :
    z = At ((if c then a else b) >>= f) s := (left_ite_call (fun q => (h q).symm) fun q => (h' q).symm).symm
variable {z : SvmStep β}
private theorem to_left {x y : SvmStep β} (e : x = y) (g : y = z) : x = z := e.trans g
private theorem to_right {x y : SvmStep β} (e : x = y) (g : z = y) : z = x := g.trans e.symm
private theorem run_assoc {γ : Type} {m : SolanaM γ} {f : γ → SolanaM α} {g : α → SolanaM β} : At ((m >>= f) >>= g) s = At (m >>= fun x => f x >>= g) s := by
  change SolanaM.bind (SolanaM.bind m f) g s = SolanaM.bind m (fun x => SolanaM.bind (f x) g) s
  unfold SolanaM.bind
  cases m s
  all_goals rfl
private theorem run_pure {a : α} {f : α → SolanaM β} : At ((pure a : SolanaM α) >>= f) s = At (f a) s := rfl
private theorem run_fail {f : α → SolanaM β} : At ((SolanaM.fail e : SolanaM α) >>= f) s = .err e s := rfl
private theorem last_fail : At (SolanaM.fail e : SolanaM β) s = .err e s := rfl
private theorem last_check {c : Bool} : At (SolanaM.require c e) s = if c = true then .ok () s else .err e s := by
  cases c
  all_goals rfl
private theorem last_u8 : At (loadU8 p o) s = .ok (s.readU8 (p + o)) s := rfl
private theorem last_u16 : At (loadU16 p o) s = .ok (s.readU16 (p + o)) s := rfl
private theorem last_u32 : At (loadU32 p o) s = .ok (s.readU32 (p + o)) s := rfl
private theorem last_u64 : At (loadU64 p o) s = .ok (s.readU64 (p + o)) s := rfl
private theorem check_and {a b : Bool} {f : Unit → SolanaM β} : At (SolanaM.require (a && b) e >>= f) s = At (SolanaM.require a e >>= fun _ => SolanaM.require b e >>= f) s := by
  cases a
  all_goals cases b
  all_goals rfl
private theorem check_prop {c : Prop} {d : Decidable c} {f : Unit → SolanaM β} : At (SolanaM.require (@decide c d) e >>= f) s = @ite _ c d (At (f ()) s) (.err e s) := by
  cases d
  all_goals rfl
private theorem head_is {m m' : SolanaM α} {f : α → SolanaM β} (e : m = m') : At (m >>= f) s = At (m' >>= f) s := by rw [e]
private theorem side_is {x y : SvmStep β} (e : x = y) : x = y := e
private theorem state_is {m : SolanaM β} {s' : SvmState} (e : s = s') : At m s = At m s' := by rw [e]
private theorem last_is {m m' : SolanaM β} (e : m = m') : At m s = At m' s := by rw [e]
private theorem ite_is {c c' : Prop} {d : Decidable c} {x y : SvmStep β} (e : c = c') : @ite _ c d x y = @ite _ c' (e ▸ d) x y := by subst e; rfl
private theorem if_yes {c : Prop} {d : Decidable c} {x y : SvmStep β} (h : c) : @ite _ c d x y = x := ite_eq_left h
private theorem if_no {c : Prop} {d : Decidable c} {x y : SvmStep β} (h : ¬ c) : @ite _ c d x y = y := ite_eq_right h
private theorem step_if {c : Prop} {d d' : Decidable c} {x y x' y' : SvmStep β} (h : c → x = x') (g : ¬ c → y = y') : @ite _ c d x y = @ite _ c d' x' y' := by
  by_cases q : c
  · rw [if_yes q, if_yes q]; exact h q
  · rw [if_no q, if_no q]; exact g q
private theorem first_then {p q : Prop} (a : p) (b : p → q) : q := b a
private theorem via_left {γ : Type} (k : α → SolanaM γ) {m : SolanaM α} {f : α → SolanaM γ} {z : SvmStep γ} (h : ∀ a t, At (f a) t = At (k a) t) (g : At (m >>= k) s = z) : At (m >>= f) s = z :=
  (congrArg (fun f => (m >>= f) s) (funext fun a => funext fun t => h a t)).trans g
private theorem via_right {γ : Type} (k : α → SolanaM γ) {m : SolanaM α} {f : α → SolanaM γ} {z : SvmStep γ} (h : ∀ a t, At (k a) t = At (f a) t) (g : z = At (m >>= k) s) : z = At (m >>= f) s :=
  g.trans (congrArg (fun f => (m >>= f) s) (funext fun a => funext fun t => h a t))
private theorem meet_ll (P : Prop) {q : Prop} (a : P) (b : P → q) : q := b a
private theorem meet_bl {γ : Type} (P : (α → SolanaM γ) → Prop) {m : SolanaM α} {f : α → SolanaM γ} {z : SvmStep γ} (a : P f) (b : P f → At (m >>= f) s = z) : At (m >>= f) s = z := b a
private theorem meet_lb {γ : Type} (P : (α → SolanaM γ) → Prop) {m : SolanaM α} {f : α → SolanaM γ} {z : SvmStep γ} (a : P f) (b : P f → z = At (m >>= f) s) : z = At (m >>= f) s := b a
private theorem meet_bb {γ : Type} (P : (α → SolanaM γ) → (β → SolanaM γ) → Prop) {m : SolanaM α} {f : α → SolanaM γ} {n : SolanaM β} {g : β → SolanaM γ}
    (a : P f g) (b : P f g → At (m >>= f) s = At (n >>= g) s) : At (m >>= f) s = At (n >>= g) s := b a
end Run
end PortEq

namespace Percolator.InsuranceModule
open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator
open Percolator.Insurance.Proofs
set_option linter.unusedSimpArgs false

/-! ### The same commit in the historical store order

`handleDepositSeq` is `handleDepositK` with the `u32` bucket stored right after `shares`. `port.sh` proves it equal to
the pre-port handler. `run_depositAction_eq` then moves that one store past three disjoint `u64` stores. -/

@[inline] def depositReceiptWritesSeq (g : DepositPlan) : LeanSVM.Writes :=
  .put InsRecOff.shares g.newRecSh .nil

@[inline] def depositAfterSeq (kind : UInt8) (g : DepositPlan) (curSlot : UInt64)
    (cur : LeanSVM.Verify.Query.Cursor DepositPos) : SolanaM Unit := do
  let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
  storeU32 (AccountView.dataPtr (cur.slot .receipt)) InsRecOff.lastDepositBucket curBucket.toUInt32
  storeU64 (AccountView.dataPtr (cur.slot .receipt)) InsRecOff.lastDepositSlot curSlot
  storeU64 (AccountView.dataPtr (cur.slot .receipt)) InsRecOff.startSlot curSlot
  storeU64 (AccountView.dataPtr (cur.slot .receipt)) InsRecOff.minShares (depositNewMin g)
  depositCpiTail kind g cur

@[inline] def depositActionSeq (kind : UInt8) (g : DepositPlan) :
    LeanSVM.Verify.Query.CpiUpdate2 DepositPos 0 Unit Unit where
  first := .pool
  second := .receipt
  read := Pure.pure ()
  compute := fun _ _ => ⟨Pure.pure (), .ok (), fun _ => rfl⟩
  fields₁ := fun _ _ _ => depositPoolWrites g
  fields₂ := fun _ _ _ => depositReceiptWritesSeq g
  after := fun _ curSlot _ => depositAfterSeq kind g curSlot

def handleDepositSeq (kind : UInt8) (input : Ptr) : SolanaM Unit := do
  let (n, pool, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 10 && (ix.len == 9 || ix.len >= 17)) Err.invalidInstructionData
  let receipt  ← AccountView.nextCursor pool
  let owner    ← AccountView.nextCursor receipt
  let dex      ← AccountView.nextCursor owner
  let mkt      ← AccountView.nextCursor dex
  let srcTok   ← AccountView.nextCursor mkt
  let mint     ← AccountView.nextCursor srcTok
  let vaultPda ← AccountView.nextCursor mint
  let tokProg  ← AccountView.nextCursor vaultPda
  let percProg ← AccountView.nextCursor tokProg

  requireNonDup pool
  requireNonDup receipt
  requireNonDup owner
  requireNonDup dex
  requireNonDup mkt
  requireNonDup srcTok
  requireNonDup mint
  requireNonDup vaultPda
  requireNonDup tokProg
  requireNonDup percProg
  let slot (i : DepositPos) := match i with
    | .pool => pool
    | .receipt => receipt
    | .owner => owner
    | .dex => dex
    | .mkt => mkt
    | .src => srcTok
    | .mint => mint
    | .vault => vaultPda
    | .token => tokProg
    | .core => percProg
  let cur : LeanSVM.Verify.Query.Cursor DepositPos := ⟨slot, ix, progId⟩
  let g ← depositPrefix kind cur
  (depositActionSeq kind g).run getClockSlot cur

/-- The `u32` bucket store commutes with any `u64` store elsewhere in the record. -/
theorem writeU32_bucket_comm (s : SvmState) (d o w : UInt64) (v : UInt32) (lo : 8 ≤ o.toNat) (hi : o.toNat ≤ 160) :
    (s.writeU64 (d + o) w).writeU32 (d + InsRecOff.lastDepositBucket) v =
      (s.writeU32 (d + InsRecOff.lastDepositBucket) v).writeU64 (d + o) w := by
  have ext : ∀ t u : SvmState, MemOnly s t → MemOnly s u → t.mem = u.mem → t = u := by
    intro t u ht hu h
    rw [ht, hu, h]
  apply ext _ _ (MemOnly.w32 (MemOnly.w64 (MemOnly.refl s) _ _) _ _)
    (MemOnly.w64 (MemOnly.w32 (MemOnly.refl s) _ _) _ _)
  funext a
  rw [mem_writeU32_at (s.writeU64 (d + o) w) s, mem_writeU64_at s s (d + o),
    mem_writeU64_at (s.writeU32 (d + InsRecOff.lastDepositBucket) v) s (d + o),
    mem_writeU32_at s s (d + InsRecOff.lastDepositBucket)]
  by_cases h4 : (a - (d + InsRecOff.lastDepositBucket)).toNat < 4
  · have h8 : ¬ (a - (d + o)).toNat < 8 := by
      have e : a - (d + o) = (a - (d + InsRecOff.lastDepositBucket)) - (o - 4) := by
        unfold InsRecOff.lastDepositBucket
        grind
      have le : (4 : UInt64) ≤ o := UInt64.le_iff_toNat_le.mpr (by
        have : (4 : UInt64).toNat = 4 := rfl
        omega)
      have sub : (o - 4).toNat = o.toNat - 4 := UInt64.toNat_sub_of_le _ _ le
      rw [e, UInt64.toNat_sub, sub]
      omega
    simp only [ite_eq_left h4, ite_eq_right h8]
  · simp only [ite_eq_right h4]

/-- Moving the bucket store behind the three later record stores changes nothing. -/
theorem run_depositAction_eq (kind : UInt8) (g : DepositPlan) (clock : SolanaM UInt64)
    (p : LeanSVM.Verify.Query.Cursor DepositPos) :
    (depositAction kind g).run clock p = (depositActionSeq kind g).run clock p := by
  have tail : ∀ curSlot : UInt64,
      (depositPoolWrites g).emit (AccountView.dataPtr (p.slot .pool))
          ((depositReceiptWrites g curSlot).emit (AccountView.dataPtr (p.slot .receipt))
            (depositAfter kind g curSlot p)) =
        (depositPoolWrites g).emit (AccountView.dataPtr (p.slot .pool))
          ((depositReceiptWritesSeq g).emit (AccountView.dataPtr (p.slot .receipt))
            (depositAfterSeq kind g curSlot p)) := by
    intro curSlot
    have r64 : ∀ (q o v : UInt64) (f : Unit → SolanaM Unit) (s : SvmState),
        (storeU64 q o v >>= f) s = f () (s.writeU64 (q + o) v) := fun _ _ _ _ _ => rfl
    have r32 : ∀ (q o : UInt64) (v : UInt32) (f : Unit → SolanaM Unit) (s : SvmState),
        (storeU32 q o v >>= f) s = f () (s.writeU32 (q + o) v) := fun _ _ _ _ _ => rfl
    funext s
    simp only [depositPoolWrites, depositReceiptWrites, depositReceiptWritesSeq, depositAfter, depositAfterSeq,
      LeanSVM.Writes.put, LeanSVM.Writes.nil, r64, r32]
    rw [writeU32_bucket_comm _ (AccountView.dataPtr (p.slot .receipt)) InsRecOff.minShares _ _ (by decide) (by decide),
      writeU32_bucket_comm _ (AccountView.dataPtr (p.slot .receipt)) InsRecOff.startSlot _ _ (by decide) (by decide),
      writeU32_bucket_comm _ (AccountView.dataPtr (p.slot .receipt)) InsRecOff.lastDepositSlot _ _ (by decide) (by decide)]
  have after : ∀ curSlot : UInt64,
      (depositPoolWrites g).emit (AccountView.dataPtr (p.slot (depositAction kind g).first))
          (((depositAction kind g).fields₂ () curSlot ()).emit
            (AccountView.dataPtr (p.slot (depositAction kind g).second)) ((depositAction kind g).after () curSlot () p)) =
        (depositPoolWrites g).emit (AccountView.dataPtr (p.slot (depositActionSeq kind g).first))
          (((depositActionSeq kind g).fields₂ () curSlot ()).emit
            (AccountView.dataPtr (p.slot (depositActionSeq kind g).second))
            ((depositActionSeq kind g).after () curSlot () p)) := tail
  unfold LeanSVM.Verify.Query.CpiUpdate2.run
  refine congrArg _ (funext fun _ => congrArg _ (funext fun a => congrArg _ (funext fun curSlot =>
    congrArg _ (funext fun _ => ?_))))
  exact after curSlot

theorem handleDepositK_eq_seq (kind : UInt8) (input : Ptr) : handleDepositK kind input = handleDepositSeq kind input := by
  unfold handleDepositK handleDepositSeq
  simp only [run_depositAction_eq]
  rfl

/-- `handleDepositSeq` equals the pre-port `handleDepositK` (script written by `port.sh`). -/
theorem handleDepositSeq_eq (kind : UInt8) (input : Ptr) : handleDepositSeq kind input = (do
    let (n, pool, ix, progId) ← parseIxOnly input
    SolanaM.require (n >= 10 && (ix.len == 9 || ix.len >= 17)) Err.invalidInstructionData
    let receipt  ← AccountView.nextCursor pool
    let owner    ← AccountView.nextCursor receipt
    let dex      ← AccountView.nextCursor owner
    let mkt      ← AccountView.nextCursor dex
    let srcTok   ← AccountView.nextCursor mkt
    let mint     ← AccountView.nextCursor srcTok
    let vaultPda ← AccountView.nextCursor mint
    let tokProg  ← AccountView.nextCursor vaultPda
    let percProg ← AccountView.nextCursor tokProg

    requireNonDup pool; requireNonDup receipt; requireNonDup owner; requireNonDup dex; requireNonDup mkt
    requireNonDup srcTok; requireNonDup mint; requireNonDup vaultPda; requireNonDup tokProg; requireNonDup percProg
    SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
    SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
    SolanaM.require (← AccountView.isWritable dex) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable mkt) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable srcTok) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable vaultPda) Err.invalidAccountData
    checkInsPool pool progId
    LeanSVM.Token2022.checkTokenOr2022ProgWithErr tokProg PErr.invalidTokenProg

    let amount ← loadU64 ix.ptr 1
    SolanaM.require (amount > 0) PErr.invalidParams
    -- Optional slippage floor (`0` for the legacy 9-byte ix); only READ here, enforced after pricing.
    let minShares ← if ix.len >= 17 then loadU64 ix.ptr 9 else pure 0

    let pData := AccountView.dataPtr pool
    SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (pData + InsPoolOff.percolatorProg)) IErr.progMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)      (pData + InsPoolOff.dex))            IErr.dexMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt)      (pData + InsPoolOff.market))         IErr.mktMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr mint)     (pData + InsPoolOff.quoteMint))      IErr.mintMismatch

    SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen mkt) >= MktOff.size) Err.invalidAccountData
    let mData := AccountView.dataPtr mkt
    SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
    requireMarketId pData mData
    SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus

    -- Read live NAV BEFORE CPI (`kind = 0` enforces `mkt.insFronted == 0` per Issue `#252`).
    let nav ← depositNav kind mData

    SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen receipt) == InsRecOff.size) Err.invalidAccountData
    let rData := AccountView.dataPtr receipt

    -- Mint shares at live liquid NAV (`I` with `F == 0`, or `B`), permanently locking `DEAD_INS_SHARES`
    -- pre-existing donated `nav`) on the first deposit! Computed (and slippage-checked) BEFORE any write.
    let totSh ← loadU64 pData InsPoolOff.totalShares
    let (minted, newTotSh) ←
      if totSh == 0 then do
        SolanaM.require (amount > DEAD_INS_SHARES) PErr.invalidParams
        let m := amount - DEAD_INS_SHARES
        let nTot ← checkedAdd64 nav amount
        pure (m, nTot)
      else do
        SolanaM.require (nav > 0) IErr.poolWipedOut
        let m ← depositMintShares kind mData amount totSh nav
        SolanaM.require (m > 0) PErr.invalidParams
        let nTot ← checkedAdd64 totSh m
        pure (m, nTot)
    SolanaM.require (minted >= minShares) IErr.minSharesNotMet

    -- Validate or fresh-initialize `InsReceipt` (zero-init on first use; dirty-buffer safe!)
    let rMagic ← loadU32 rData InsRecOff.magic
    if rMagic == 0 then
      SolanaM.require (← AccountView.isSigner receipt) Err.missingRequiredSignature
      zeroWords rData 0 (InsRecOff.size >>> 3)
      storeU32 rData InsRecOff.magic MAGIC_INS_RECPT
      pubkeyCopy (rData + InsRecOff.pool)  (AccountView.keyPtr pool)
      pubkeyCopy (rData + InsRecOff.owner) (AccountView.keyPtr owner)
    else
      SolanaM.require (rMagic == MAGIC_INS_RECPT) PErr.invalidMagic
      SolanaM.require (← pubkeyEq (rData + InsRecOff.pool)  (AccountView.keyPtr pool))  IErr.poolMismatch
      SolanaM.require (← pubkeyEq (rData + InsRecOff.owner) (AccountView.keyPtr owner)) PErr.ownerMismatch

    let oldRecSh ← loadU64 rData InsRecOff.shares
    let oldMin ← loadU64 rData InsRecOff.minShares
    let newRecSh ← checkedAdd64 oldRecSh minted
    let curSlot  ← getClockSlot
    let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
    storeU64 pData InsPoolOff.totalShares newTotSh
    storeU64 rData InsRecOff.shares newRecSh
    storeU32 rData InsRecOff.lastDepositBucket curBucket.toUInt32
    storeU64 rData InsRecOff.lastDepositSlot curSlot
    -- Latest start slot on EVERY deposit; `minShares` tracks the smallest size of the risk period.
    storeU64 rData InsRecOff.startSlot curSlot
    let newMin := if oldRecSh == 0 then newRecSh else if oldMin <= newRecSh then oldMin else newRecSh
    storeU64 rData InsRecOff.minShares newMin

    -- CPI into Core `Op 8 DepositInsurance(amount)` (forwarding `owner` signature)
    let accs7 ← stackAlloc 56
    storeU64 accs7 0  dex
    storeU64 accs7 8  mkt
    storeU64 accs7 16 owner
    storeU64 accs7 24 srcTok
    storeU64 accs7 32 mint
    storeU64 accs7 40 vaultPda
    storeU64 accs7 48 tokProg
    cpiDepositInsurance percProg accs7 amount
      (poolDepositOp kind)
    log64 EVT_INS_DEPOSIT amount minted newTotSh nav) := by
  funext s
  change PortEq.At _ s = PortEq.At _ s
  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [Percolator.InsuranceModule.handleDepositSeq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Writes.nil]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.InsuranceModule.depositActionSeq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Writes.nil]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.InsuranceModule.depositReceiptWritesSeq, Percolator.InsuranceModule.depositPoolWrites, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Writes.nil]; rfl)) ?_
  refine PortEq.both_call (fun _ _ => ?_)
  refine PortEq.to_right (PortEq.last_is (by simp -zeta only; rfl)) ?_
  refine PortEq.to_left PortEq.check_and ?_
  refine PortEq.to_left PortEq.check_prop ?_
  refine PortEq.to_right PortEq.check_and ?_
  refine PortEq.to_right PortEq.check_prop ?_
  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
  ·
    refine PortEq.to_left PortEq.run_check ?_
    refine PortEq.to_right PortEq.run_check ?_
    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
    ·
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      extract_lets +onlyGivenNames -merge j0 j1
      subst j0
      subst j1
      refine PortEq.to_left (PortEq.head_is (by simp -zeta only [Percolator.InsuranceModule.depositPrefix, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Writes.nil]; rfl)) ?_
      extract_lets +onlyGivenNames -merge j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
      subst j2
      subst j3
      subst j4
      subst j5
      subst j6
      subst j7
      subst j8
      subst j9
      subst j10
      subst j11
      subst j12
      subst j13
      refine PortEq.to_left PortEq.run_assoc ?_
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.to_left PortEq.run_assoc ?_
      refine PortEq.to_left PortEq.run_check ?_
      refine PortEq.to_right PortEq.run_check ?_
      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
      ·
        refine PortEq.to_left PortEq.run_assoc ?_
        refine PortEq.both_call (fun _ _ => ?_)
        refine PortEq.to_left PortEq.run_assoc ?_
        refine PortEq.to_left PortEq.run_check ?_
        refine PortEq.to_right PortEq.run_check ?_
        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
        ·
          refine PortEq.to_left PortEq.run_assoc ?_
          refine PortEq.both_call (fun _ _ => ?_)
          refine PortEq.to_left PortEq.run_assoc ?_
          refine PortEq.to_left PortEq.run_check ?_
          refine PortEq.to_right PortEq.run_check ?_
          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
          ·
            refine PortEq.to_left PortEq.run_assoc ?_
            refine PortEq.both_call (fun _ _ => ?_)
            refine PortEq.to_left PortEq.run_assoc ?_
            refine PortEq.to_left PortEq.run_check ?_
            refine PortEq.to_right PortEq.run_check ?_
            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
            ·
              refine PortEq.to_left PortEq.run_assoc ?_
              refine PortEq.both_call (fun _ _ => ?_)
              refine PortEq.to_left PortEq.run_assoc ?_
              refine PortEq.to_left PortEq.run_check ?_
              refine PortEq.to_right PortEq.run_check ?_
              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
              ·
                refine PortEq.to_left PortEq.run_assoc ?_
                refine PortEq.both_call (fun _ _ => ?_)
                refine PortEq.to_left PortEq.run_assoc ?_
                refine PortEq.to_left PortEq.run_check ?_
                refine PortEq.to_right PortEq.run_check ?_
                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                ·
                  refine PortEq.to_left PortEq.run_assoc ?_
                  refine PortEq.both_call (fun _ _ => ?_)
                  refine PortEq.to_left PortEq.run_assoc ?_
                  refine PortEq.to_left PortEq.run_check ?_
                  refine PortEq.to_right PortEq.run_check ?_
                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                  ·
                    refine PortEq.to_left PortEq.run_assoc ?_
                    refine PortEq.both_call (fun _ _ => ?_)
                    refine PortEq.to_left PortEq.run_assoc ?_
                    refine PortEq.both_call (fun _ _ => ?_)
                    refine PortEq.to_left PortEq.run_assoc ?_
                    refine PortEq.to_left PortEq.run_u64 ?_
                    refine PortEq.to_left PortEq.run_assoc ?_
                    refine PortEq.to_left PortEq.check_prop ?_
                    refine PortEq.to_right PortEq.run_u64 ?_
                    refine PortEq.to_right PortEq.check_prop ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      extract_lets +onlyGivenNames -merge j14
                      subst j14
                      refine Eq.symm ?_
                      extract_lets +onlyGivenNames -merge j15
                      refine Eq.symm ?_
                      subst j15
                      extract_lets +onlyGivenNames -merge j16
                      subst j16
                      refine Eq.symm ?_
                      extract_lets +onlyGivenNames -merge j17
                      refine Eq.symm ?_
                      subst j17
                      extract_lets +onlyGivenNames -merge j18
                      subst j18
                      refine Eq.symm ?_
                      extract_lets +onlyGivenNames -merge j19
                      refine Eq.symm ?_
                      subst j19
                      extract_lets +onlyGivenNames -merge j20
                      subst j20
                      refine Eq.symm ?_
                      extract_lets +onlyGivenNames -merge j21
                      refine Eq.symm ?_
                      subst j21
                      extract_lets +onlyGivenNames -merge j22
                      refine Eq.symm ?_
                      extract_lets +onlyGivenNames -merge j23
                      refine Eq.symm ?_
                      refine PortEq.meet_bl (fun f => ∀ x0 t, PortEq.At ((j22 x0 : LeanSVM.SolanaM _) >>= f) t = PortEq.At (j23 x0) t) ?_ (fun same_j22 => ?_)
                      ·
                        intro _ _
                        simp -zeta only [j22, j23]
                        refine PortEq.to_left PortEq.run_assoc ?_
                        refine PortEq.both_call (fun _ _ => ?_)
                        refine PortEq.to_left PortEq.run_assoc ?_
                        refine PortEq.to_left PortEq.run_check ?_
                        refine PortEq.to_right PortEq.run_check ?_
                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                        ·
                          refine PortEq.to_left PortEq.run_assoc ?_
                          refine PortEq.both_call (fun _ _ => ?_)
                          refine PortEq.to_left PortEq.run_assoc ?_
                          refine PortEq.to_left PortEq.run_check ?_
                          refine PortEq.to_right PortEq.run_check ?_
                          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                          ·
                            refine PortEq.to_left PortEq.run_assoc ?_
                            refine PortEq.both_call (fun _ _ => ?_)
                            refine PortEq.to_left PortEq.run_assoc ?_
                            refine PortEq.to_left PortEq.run_check ?_
                            refine PortEq.to_right PortEq.run_check ?_
                            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                            ·
                              refine PortEq.to_left PortEq.run_assoc ?_
                              refine PortEq.both_call (fun _ _ => ?_)
                              refine PortEq.to_left PortEq.run_assoc ?_
                              refine PortEq.to_left PortEq.run_check ?_
                              refine PortEq.to_right PortEq.run_check ?_
                              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                              ·
                                refine PortEq.to_left PortEq.run_assoc ?_
                                refine PortEq.both_call (fun _ _ => ?_)
                                refine PortEq.to_left PortEq.run_assoc ?_
                                refine PortEq.to_left PortEq.run_check ?_
                                refine PortEq.to_right PortEq.run_check ?_
                                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                ·
                                  refine PortEq.to_left PortEq.run_assoc ?_
                                  refine PortEq.both_call (fun _ _ => ?_)
                                  refine PortEq.to_left PortEq.run_assoc ?_
                                  refine PortEq.to_left PortEq.check_prop ?_
                                  refine PortEq.to_right PortEq.check_prop ?_
                                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                  ·
                                    refine PortEq.to_left PortEq.run_assoc ?_
                                    refine PortEq.to_left PortEq.run_u32 ?_
                                    refine PortEq.to_left PortEq.run_assoc ?_
                                    refine PortEq.to_left PortEq.run_check ?_
                                    refine PortEq.to_right PortEq.run_u32 ?_
                                    refine PortEq.to_right PortEq.run_check ?_
                                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                    ·
                                      refine PortEq.to_left PortEq.run_assoc ?_
                                      refine PortEq.both_call (fun _ _ => ?_)
                                      refine PortEq.to_left PortEq.run_assoc ?_
                                      refine PortEq.to_left PortEq.run_u8 ?_
                                      refine PortEq.to_left PortEq.run_assoc ?_
                                      refine PortEq.to_left PortEq.run_check ?_
                                      refine PortEq.to_right PortEq.run_u8 ?_
                                      refine PortEq.to_right PortEq.run_check ?_
                                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                      ·
                                        refine PortEq.to_left PortEq.run_assoc ?_
                                        refine PortEq.both_call (fun _ _ => ?_)
                                        refine PortEq.to_left PortEq.run_assoc ?_
                                        refine PortEq.both_call (fun _ _ => ?_)
                                        refine PortEq.to_left PortEq.run_assoc ?_
                                        refine PortEq.to_left PortEq.run_check ?_
                                        refine PortEq.to_right PortEq.run_check ?_
                                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                        ·
                                          refine PortEq.to_left PortEq.run_assoc ?_
                                          refine PortEq.both_call (fun _ _ => ?_)
                                          refine PortEq.to_left PortEq.run_assoc ?_
                                          refine PortEq.to_left PortEq.run_check ?_
                                          refine PortEq.to_right PortEq.run_check ?_
                                          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                          ·
                                            refine PortEq.to_left PortEq.run_assoc ?_
                                            refine PortEq.to_left PortEq.run_u64 ?_
                                            refine PortEq.to_right PortEq.run_u64 ?_
                                            extract_lets +onlyGivenNames -merge j24
                                            refine Eq.symm ?_
                                            extract_lets +onlyGivenNames -merge j25
                                            refine Eq.symm ?_
                                            refine PortEq.meet_bl (fun f => ∀ x0 t, PortEq.At ((j24 x0 : LeanSVM.SolanaM _) >>= f) t = PortEq.At (j25 x0) t) ?_ (fun same_j24 => ?_)
                                            ·
                                              intro _ _
                                              simp -zeta only [j24, j25]
                                              refine PortEq.to_left PortEq.run_assoc ?_
                                              refine PortEq.to_left PortEq.check_prop ?_
                                              refine PortEq.to_right PortEq.check_prop ?_
                                              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                              ·
                                                refine PortEq.to_left PortEq.run_assoc ?_
                                                refine PortEq.to_left PortEq.run_u32 ?_
                                                refine PortEq.to_right PortEq.run_u32 ?_
                                                extract_lets +onlyGivenNames -merge j26
                                                refine Eq.symm ?_
                                                extract_lets +onlyGivenNames -merge j27
                                                refine Eq.symm ?_
                                                refine PortEq.meet_bl (fun f => ∀ x0 t, PortEq.At ((j26 x0 : LeanSVM.SolanaM _) >>= f) t = PortEq.At (j27 x0) t) ?_ (fun same_j26 => ?_)
                                                ·
                                                  intro _ _
                                                  simp -zeta only [j26, j27]
                                                  refine PortEq.to_left PortEq.run_assoc ?_
                                                  refine PortEq.to_left PortEq.run_u64 ?_
                                                  refine PortEq.to_left PortEq.run_assoc ?_
                                                  refine PortEq.to_left PortEq.run_u64 ?_
                                                  refine PortEq.to_left PortEq.run_assoc ?_
                                                  refine PortEq.to_right PortEq.run_u64 ?_
                                                  refine PortEq.to_right PortEq.run_u64 ?_
                                                  refine PortEq.both_call (fun _ _ => ?_)
                                                  refine PortEq.to_left PortEq.run_pure ?_
                                                  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Writes.nil]; rfl)) ?_
                                                  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [LeanSVM.Verify.Query.CpiUpdate2.run, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Writes.nil]; rfl)) ?_
                                                  refine PortEq.both_call (fun _ _ => ?_)
                                                  refine Eq.symm ?_
                                                  extract_lets +onlyGivenNames -merge j28
                                                  refine Eq.symm ?_
                                                  subst j28
                                                  refine PortEq.to_right PortEq.run_put64 ?_
                                                  refine PortEq.to_right PortEq.run_put64 ?_
                                                  refine PortEq.to_right PortEq.run_put32 ?_
                                                  refine PortEq.to_right PortEq.run_put64 ?_
                                                  refine PortEq.to_right PortEq.run_put64 ?_
                                                  refine Eq.symm ?_
                                                  extract_lets +onlyGivenNames -merge j29
                                                  refine Eq.symm ?_
                                                  subst j29
                                                  refine PortEq.to_right PortEq.run_put64 ?_
                                                  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [LeanSVM.Writes.put, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Writes.nil]; rfl)) ?_
                                                  refine PortEq.to_left PortEq.run_put64 ?_
                                                  refine PortEq.to_left PortEq.run_put64 ?_
                                                  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [Percolator.InsuranceModule.depositAfterSeq, Percolator.InsuranceModule.depositCpiTail, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Writes.nil]; rfl)) ?_
                                                  extract_lets +onlyGivenNames -merge j30
                                                  subst j30
                                                  refine PortEq.to_left PortEq.run_put32 ?_
                                                  refine PortEq.to_left PortEq.run_put64 ?_
                                                  refine PortEq.to_left PortEq.run_put64 ?_
                                                  refine PortEq.to_left PortEq.run_put64 ?_
                                                  refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.stackAlloc, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Writes.nil]; rfl)) ?_
                                                  refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.stackAlloc, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Writes.nil]; rfl)) ?_
                                                  refine PortEq.to_left (PortEq.state_is (by simp -zeta only [Percolator.InsuranceModule.depositNewMin, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Writes.nil]; rfl)) ?_
                                                  rfl
                                                clear_value j26 j27
                                                refine PortEq.to_right PortEq.run_ite ?_
                                                refine PortEq.left_ite_call (fun _ => ?_) (fun _ => ?_)
                                                ·
                                                  refine PortEq.to_left PortEq.run_assoc ?_
                                                  refine PortEq.to_right (PortEq.if_yes (by assumption)) ?_
                                                  refine PortEq.both_call (fun _ _ => ?_)
                                                  refine PortEq.to_left PortEq.run_assoc ?_
                                                  refine PortEq.to_left PortEq.run_check ?_
                                                  refine PortEq.to_right PortEq.run_check ?_
                                                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                  ·
                                                    refine PortEq.to_left PortEq.run_assoc ?_
                                                    refine PortEq.both_call (fun _ _ => ?_)
                                                    refine PortEq.to_left PortEq.run_assoc ?_
                                                    refine PortEq.to_left PortEq.run_put32 ?_
                                                    refine PortEq.to_left PortEq.run_assoc ?_
                                                    refine PortEq.to_right PortEq.run_put32 ?_
                                                    refine PortEq.both_call (fun _ _ => ?_)
                                                    refine PortEq.to_left PortEq.run_assoc ?_
                                                    refine PortEq.both_call (fun _ _ => ?_)
                                                    refine (same_j26 _ _).trans ?_
                                                    rfl
                                                  ·
                                                    rfl
                                                ·
                                                  refine PortEq.to_left PortEq.run_assoc ?_
                                                  refine PortEq.to_left PortEq.run_check ?_
                                                  refine PortEq.to_right (PortEq.if_no (by assumption)) ?_
                                                  refine PortEq.to_right PortEq.run_check ?_
                                                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                  ·
                                                    refine PortEq.to_left PortEq.run_assoc ?_
                                                    refine PortEq.both_call (fun _ _ => ?_)
                                                    refine PortEq.to_left PortEq.run_assoc ?_
                                                    refine PortEq.to_left PortEq.run_check ?_
                                                    refine PortEq.to_right PortEq.run_check ?_
                                                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                    ·
                                                      refine PortEq.to_left PortEq.run_assoc ?_
                                                      refine PortEq.both_call (fun _ _ => ?_)
                                                      refine PortEq.to_left PortEq.run_assoc ?_
                                                      refine PortEq.to_left PortEq.run_check ?_
                                                      refine PortEq.to_right PortEq.run_check ?_
                                                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                      ·
                                                        refine (same_j26 _ _).trans ?_
                                                        rfl
                                                      ·
                                                        rfl
                                                    ·
                                                      rfl
                                                  ·
                                                    rfl
                                              ·
                                                rfl
                                            clear_value j24 j25
                                            refine PortEq.to_right PortEq.run_ite ?_
                                            refine PortEq.left_ite_call (fun _ => ?_) (fun _ => ?_)
                                            ·
                                              refine PortEq.to_left PortEq.run_assoc ?_
                                              refine PortEq.to_left PortEq.check_prop ?_
                                              refine PortEq.to_right (PortEq.if_yes (by assumption)) ?_
                                              refine PortEq.to_right PortEq.check_prop ?_
                                              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                              ·
                                                refine PortEq.to_left PortEq.run_assoc ?_
                                                refine PortEq.both_call (fun _ _ => ?_)
                                                refine (same_j24 _ _).trans ?_
                                                refine PortEq.to_right PortEq.run_pure ?_
                                                rfl
                                              ·
                                                rfl
                                            ·
                                              refine PortEq.to_left PortEq.run_assoc ?_
                                              refine PortEq.to_left PortEq.check_prop ?_
                                              refine PortEq.to_right (PortEq.if_no (by assumption)) ?_
                                              refine PortEq.to_right PortEq.check_prop ?_
                                              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                              ·
                                                refine PortEq.to_left PortEq.run_assoc ?_
                                                refine PortEq.both_call (fun _ _ => ?_)
                                                refine PortEq.to_left PortEq.run_assoc ?_
                                                refine PortEq.to_left PortEq.check_prop ?_
                                                refine PortEq.to_right PortEq.check_prop ?_
                                                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                ·
                                                  refine PortEq.to_left PortEq.run_assoc ?_
                                                  refine PortEq.both_call (fun _ _ => ?_)
                                                  refine (same_j24 _ _).trans ?_
                                                  refine PortEq.to_right PortEq.run_pure ?_
                                                  rfl
                                                ·
                                                  rfl
                                              ·
                                                rfl
                                          ·
                                            rfl
                                        ·
                                          rfl
                                      ·
                                        rfl
                                    ·
                                      rfl
                                  ·
                                    rfl
                                ·
                                  rfl
                              ·
                                rfl
                            ·
                              rfl
                          ·
                            rfl
                        ·
                          rfl
                      clear_value j22 j23
                      refine PortEq.to_right PortEq.run_ite ?_
                      refine PortEq.left_ite_call (fun _ => ?_) (fun _ => ?_)
                      ·
                        refine PortEq.to_left PortEq.run_assoc ?_
                        refine PortEq.to_left PortEq.run_u64 ?_
                        refine (same_j22 _ _).trans ?_
                        refine PortEq.to_right (PortEq.if_yes (by assumption)) ?_
                        refine PortEq.to_right PortEq.run_u64 ?_
                        rfl
                      ·
                        refine (same_j22 _ _).trans ?_
                        refine PortEq.to_right (PortEq.if_no (by assumption)) ?_
                        refine PortEq.to_right PortEq.run_pure ?_
                        rfl
                    ·
                      rfl
                  ·
                    rfl
                ·
                  rfl
              ·
                rfl
            ·
              rfl
          ·
            rfl
        ·
          rfl
      ·
        rfl
    ·
      rfl
  ·
    rfl

/-- `handleDepositK` equals its text before the port, for every input and state. -/
theorem handleDepositK_eq (kind : UInt8) (input : Ptr) : handleDepositK kind input = (do
    let (n, pool, ix, progId) ← parseIxOnly input
    SolanaM.require (n >= 10 && (ix.len == 9 || ix.len >= 17)) Err.invalidInstructionData
    let receipt  ← AccountView.nextCursor pool
    let owner    ← AccountView.nextCursor receipt
    let dex      ← AccountView.nextCursor owner
    let mkt      ← AccountView.nextCursor dex
    let srcTok   ← AccountView.nextCursor mkt
    let mint     ← AccountView.nextCursor srcTok
    let vaultPda ← AccountView.nextCursor mint
    let tokProg  ← AccountView.nextCursor vaultPda
    let percProg ← AccountView.nextCursor tokProg

    requireNonDup pool; requireNonDup receipt; requireNonDup owner; requireNonDup dex; requireNonDup mkt
    requireNonDup srcTok; requireNonDup mint; requireNonDup vaultPda; requireNonDup tokProg; requireNonDup percProg
    SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
    SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
    SolanaM.require (← AccountView.isWritable dex) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable mkt) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable srcTok) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable vaultPda) Err.invalidAccountData
    checkInsPool pool progId
    LeanSVM.Token2022.checkTokenOr2022ProgWithErr tokProg PErr.invalidTokenProg

    let amount ← loadU64 ix.ptr 1
    SolanaM.require (amount > 0) PErr.invalidParams
    -- Optional slippage floor (`0` for the legacy 9-byte ix); only READ here, enforced after pricing.
    let minShares ← if ix.len >= 17 then loadU64 ix.ptr 9 else pure 0

    let pData := AccountView.dataPtr pool
    SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (pData + InsPoolOff.percolatorProg)) IErr.progMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)      (pData + InsPoolOff.dex))            IErr.dexMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt)      (pData + InsPoolOff.market))         IErr.mktMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr mint)     (pData + InsPoolOff.quoteMint))      IErr.mintMismatch

    SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen mkt) >= MktOff.size) Err.invalidAccountData
    let mData := AccountView.dataPtr mkt
    SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
    requireMarketId pData mData
    SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus

    -- Read live NAV BEFORE CPI (`kind = 0` enforces `mkt.insFronted == 0` per Issue `#252`).
    let nav ← depositNav kind mData

    SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen receipt) == InsRecOff.size) Err.invalidAccountData
    let rData := AccountView.dataPtr receipt

    -- Mint shares at live liquid NAV (`I` with `F == 0`, or `B`), permanently locking `DEAD_INS_SHARES`
    -- pre-existing donated `nav`) on the first deposit! Computed (and slippage-checked) BEFORE any write.
    let totSh ← loadU64 pData InsPoolOff.totalShares
    let (minted, newTotSh) ←
      if totSh == 0 then do
        SolanaM.require (amount > DEAD_INS_SHARES) PErr.invalidParams
        let m := amount - DEAD_INS_SHARES
        let nTot ← checkedAdd64 nav amount
        pure (m, nTot)
      else do
        SolanaM.require (nav > 0) IErr.poolWipedOut
        let m ← depositMintShares kind mData amount totSh nav
        SolanaM.require (m > 0) PErr.invalidParams
        let nTot ← checkedAdd64 totSh m
        pure (m, nTot)
    SolanaM.require (minted >= minShares) IErr.minSharesNotMet

    -- Validate or fresh-initialize `InsReceipt` (zero-init on first use; dirty-buffer safe!)
    let rMagic ← loadU32 rData InsRecOff.magic
    if rMagic == 0 then
      SolanaM.require (← AccountView.isSigner receipt) Err.missingRequiredSignature
      zeroWords rData 0 (InsRecOff.size >>> 3)
      storeU32 rData InsRecOff.magic MAGIC_INS_RECPT
      pubkeyCopy (rData + InsRecOff.pool)  (AccountView.keyPtr pool)
      pubkeyCopy (rData + InsRecOff.owner) (AccountView.keyPtr owner)
    else
      SolanaM.require (rMagic == MAGIC_INS_RECPT) PErr.invalidMagic
      SolanaM.require (← pubkeyEq (rData + InsRecOff.pool)  (AccountView.keyPtr pool))  IErr.poolMismatch
      SolanaM.require (← pubkeyEq (rData + InsRecOff.owner) (AccountView.keyPtr owner)) PErr.ownerMismatch

    let oldRecSh ← loadU64 rData InsRecOff.shares
    let oldMin ← loadU64 rData InsRecOff.minShares
    let newRecSh ← checkedAdd64 oldRecSh minted
    let curSlot  ← getClockSlot
    let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
    storeU64 pData InsPoolOff.totalShares newTotSh
    storeU64 rData InsRecOff.shares newRecSh
    storeU32 rData InsRecOff.lastDepositBucket curBucket.toUInt32
    storeU64 rData InsRecOff.lastDepositSlot curSlot
    -- Latest start slot on EVERY deposit; `minShares` tracks the smallest size of the risk period.
    storeU64 rData InsRecOff.startSlot curSlot
    let newMin := if oldRecSh == 0 then newRecSh else if oldMin <= newRecSh then oldMin else newRecSh
    storeU64 rData InsRecOff.minShares newMin

    -- CPI into Core `Op 8 DepositInsurance(amount)` (forwarding `owner` signature)
    let accs7 ← stackAlloc 56
    storeU64 accs7 0  dex
    storeU64 accs7 8  mkt
    storeU64 accs7 16 owner
    storeU64 accs7 24 srcTok
    storeU64 accs7 32 mint
    storeU64 accs7 40 vaultPda
    storeU64 accs7 48 tokProg
    cpiDepositInsurance percProg accs7 amount
      (poolDepositOp kind)
    log64 EVT_INS_DEPOSIT amount minted newTotSh nav) := by
  rw [handleDepositK_eq_seq]
  exact handleDepositSeq_eq kind input

end Percolator.InsuranceModule
