/- Written by ripsolve port.sh: ported handlers equal their text before the port. -/
import Percolator.Core.Impl.LiquidateDsl
import LeanSVM.Verify.Query
namespace PortEq
private theorem ite_bind_eq {α β : Type} (c : Prop) [Decidable c] (a b : LeanSVM.SolanaM α) (f : α → LeanSVM.SolanaM β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by split <;> rfl
private theorem bind_done_eq (m : LeanSVM.SolanaM Unit) : (m >>= fun _ => pure ()) = m := by
  funext s; change LeanSVM.SolanaM.bind m (fun _ => LeanSVM.SolanaM.pure ()) s = m s
  unfold LeanSVM.SolanaM.bind LeanSVM.SolanaM.pure; cases m s <;> rfl

private theorem ge_zero_eq (n : UInt64) : (n ≥ 0) = True := eq_true (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))
private theorem ge_ofNat_zero_eq (n : UInt64) : (n ≥ UInt64.ofNat 0) = True := ge_zero_eq n
private theorem require_true_eq (e : UInt64) : LeanSVM.SolanaM.require true e = pure () := rfl

/-! State by state: a read is a term, so its place among the checks does not matter; a check that is known to hold is dropped. -/
section Run
open LeanSVM
variable {α β : Type} {s : SvmState} {p o e : UInt64}
/-- Program `m` in state `s`. Written `m s`, Lean would put every `have` in front of `m` in at once. -/
private abbrev At (m : SolanaM α) (s : SvmState) : SvmStep α := m s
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
-- `p + 0` and `p` are one address, and only one of them may stand in what is known
private theorem run_u8_0 {f : UInt8 → SolanaM β} (h : o = 0) : At (loadU8 p o >>= f) s = At (f (s.readU8 p)) s := by rw [run_u8, h, UInt64.add_zero]
private theorem run_raw8_0 {f : UInt8 → SolanaM β} (h : o = 0) : At (rawLoadU8 (p + o) >>= f) s = At (f (s.readU8 p)) s := by rw [run_raw8, h, UInt64.add_zero]
private theorem run_u16_0 {f : UInt16 → SolanaM β} (h : o = 0) : At (loadU16 p o >>= f) s = At (f (s.readU16 p)) s := by rw [run_u16, h, UInt64.add_zero]
private theorem run_raw16_0 {f : UInt16 → SolanaM β} (h : o = 0) : At (rawLoadU16 (p + o) >>= f) s = At (f (s.readU16 p)) s := by rw [run_raw16, h, UInt64.add_zero]
private theorem run_u32_0 {f : UInt32 → SolanaM β} (h : o = 0) : At (loadU32 p o >>= f) s = At (f (s.readU32 p)) s := by rw [run_u32, h, UInt64.add_zero]
private theorem run_raw32_0 {f : UInt32 → SolanaM β} (h : o = 0) : At (rawLoadU32 (p + o) >>= f) s = At (f (s.readU32 p)) s := by rw [run_raw32, h, UInt64.add_zero]
private theorem run_u64_0 {f : UInt64 → SolanaM β} (h : o = 0) : At (loadU64 p o >>= f) s = At (f (s.readU64 p)) s := by rw [run_u64, h, UInt64.add_zero]
private theorem run_raw64_0 {f : UInt64 → SolanaM β} (h : o = 0) : At (rawLoadU64 (p + o) >>= f) s = At (f (s.readU64 p)) s := by rw [run_raw64, h, UInt64.add_zero]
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
/-- As `both_call`, and what follows knows where its values come from. -/
private theorem both_call_of {m : SolanaM α} {f g : α → SolanaM β} (h : ∀ a t, m s = .ok a t → At (f a) t = At (g a) t) : At (m >>= f) s = At (m >>= g) s := by
  change SolanaM.bind m f s = SolanaM.bind m g s
  unfold SolanaM.bind
  cases e : m s
  · exact h _ _ e
  · rfl
/-- Two different actions that do the same here. -/
private theorem both_run {s' : SvmState} {m m' : SolanaM α} {f g : α → SolanaM β} (e : m s = m' s') (h : ∀ a t, m' s' = .ok a t → At (f a) t = At (g a) t) :
    At (m >>= f) s = At (m' >>= g) s' := by
  change SolanaM.bind m f s = SolanaM.bind m' g s'
  unfold SolanaM.bind
  rw [e]
  cases q : m' s'
  · exact h _ _ q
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
/-! Account loading only reads: a cursor is a value of the state, so it blocks nothing and may be read earlier, later or not at all. The checks keep their places. -/
private theorem reads_cursor {p : Ptr} {s : SvmState} : ∃ x, AccountView.nextCursor p s = .ok x s := by
  refine ⟨if s.readU8 p == ABI.nonDupMarker then p + ((s.readU64 (p + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask) else p + 8, ?_⟩
  unfold AccountView.nextCursor
  simp only [Bind.bind, SolanaM.bind, rawLoadU8, Pure.pure]
  split <;> rfl
private theorem reads_skip {p : Ptr} {n : UInt64} {s : SvmState} : ∃ x, Input.skipAccounts p n s = .ok x s := by
  induction p, n using Input.skipAccounts.induct with
  | case1 p => exact ⟨p, by rw [Input.skipAccounts]; rfl⟩
  | case2 p n h ih =>
    obtain ⟨q, e⟩ := reads_cursor (p := p) (s := s)
    obtain ⟨x, g⟩ := ih q
    refine ⟨x, ?_⟩
    rw [Input.skipAccounts, dite_eq_right h]
    change SolanaM.bind _ _ s = _
    unfold SolanaM.bind
    rw [e]; exact g
private theorem run_read {m : SolanaM α} {x : α} {f : α → SolanaM β} (h : m s = .ok x s) : At (m >>= f) s = At (f x) s := by
  change SolanaM.bind m f s = f x s
  unfold SolanaM.bind
  rw [h]
private theorem run_nondup {m : SolanaM Unit} {q : Ptr} {c : UInt64} {f : Unit → SolanaM β} (h : m = AccountView.requireNonDup q c) :
    At (m >>= f) s = if (s.readU8 q == ABI.nonDupMarker) = true then At (f ()) s else .err c s := by
  subst h
  change SolanaM.bind (AccountView.requireNonDup q c) f s = _
  unfold SolanaM.bind AccountView.requireNonDup
  cases h : s.readU8 q == ABI.nonDupMarker <;>
    simp only [Bind.bind, SolanaM.bind, rawLoadU8, SolanaM.require, h, Bool.false_eq_true, ite_false, ite_true] <;> rfl
variable {z : SvmStep β}
private theorem left_read {m : SolanaM α} {f : α → SolanaM β} (r : ∃ x, m s = .ok x s) (h : ∀ x, m s = .ok x s → At (f x) s = z) : At (m >>= f) s = z := by
  obtain ⟨x, e⟩ := r; exact (run_read e).trans (h x e)
private theorem right_read {m : SolanaM α} {f : α → SolanaM β} (r : ∃ x, m s = .ok x s) (h : ∀ x, m s = .ok x s → z = At (f x) s) : z = At (m >>= f) s :=
  (left_read r fun x e => (h x e).symm).symm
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
/-- A condition that is an `if` itself. -/
private theorem if_bool {c : Prop} {d : Decidable c} {a b : Bool} {e : Decidable (@ite _ c d a b = true)} {x y : SvmStep β} :
    @ite _ _ e x y = if c then (if a = true then x else y) else (if b = true then x else y) := by
  by_cases h : c
  · rw [if_yes h]; by_cases k : a = true
    · rw [if_yes k]; exact if_yes ((ite_eq_left h).trans k)
    · rw [if_no k]; exact if_no fun q => k ((ite_eq_left h).symm.trans q)
  · rw [if_no h]; by_cases k : b = true
    · rw [if_yes k]; exact if_yes ((ite_eq_right h).trans k)
    · rw [if_no k]; exact if_no fun q => k ((ite_eq_right h).symm.trans q)
private theorem if_prop {c a b : Prop} {d : Decidable c} {_ : Decidable a} {_ : Decidable b} {e : Decidable (@ite _ c d a b)} {x y : SvmStep β} :
    @ite _ _ e x y = if c then (if a then x else y) else (if b then x else y) := by
  by_cases h : c
  · rw [if_yes h]; by_cases k : a
    · rw [if_yes k]; exact if_yes ((ite_eq_left (α := Prop) (t := a) (e := b) h).mpr k)
    · rw [if_no k]; exact if_no fun q => k ((ite_eq_left h).mp q)
  · rw [if_no h]; by_cases k : b
    · rw [if_yes k]; exact if_yes ((ite_eq_right (α := Prop) (t := a) (e := b) h).mpr k)
    · rw [if_no k]; exact if_no fun q => k ((ite_eq_right h).mp q)
private theorem if_decide {c : Prop} {d : Decidable c} {e : Decidable (@decide c d = true)} {x y : SvmStep β} : @ite _ _ e x y = if c then x else y := by
  by_cases h : c
  · rw [if_yes h]; exact if_yes (decide_eq_true h)
  · rw [if_no h]; exact if_no fun q => h (of_decide_eq_true q)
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

namespace Percolator.Core.Impl
open LeanSVM LeanSVM.CPI LeanSVM.Math LeanSVM.Svm.Decl
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslGenericEntry
open Percolator Percolator.Core.Kernels
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- `handleLiquidateDsl` equals its text before the port. -/
theorem handleLiquidateDsl_eq (input : Ptr) : handleLiquidateDsl input = (do
    let (dex, mkt, pfl, liqTok, mint, vault, tokProg, ix, pid) ← unpackLiq7Flat input
    let n ← Input.numAccounts input
    let mode ← loadOptU8 ix.ptr ix.len 1
    SolanaM.require (mode <= 1) PErr.invalidParams
    let reqQty ← loadOptU64 ix.ptr ix.len 2
    let mid ← checkLiqStateDsl dex mkt pfl pid
    checkLiqCustodyDsl dex liqTok mint vault tokProg
    let dData := AccountView.dataPtr dex
    let mData := AccountView.dataPtr mkt
    let fData := AccountView.dataPtr pfl
    let curSlot ← Kernels.getClockSlot
    checkOracleFresh mData curSlot
    let slotIdx ← findLegLoop fData mid 0
    SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
    let lp := legPtrAt fData slotIdx
    Leg.require_market lp (AccountView.keyPtr mkt) PErr.marketMismatch
    let side ← Leg.get_side lp
    let rawB ← Leg.get_rawBasis lp
    SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.invalidSide
    let oiSide0 ← loadU64 mData (if side == SIDE_LONG then Market.oiLongOff else Market.oiShortOff)
    SolanaM.require (oiSide0 > 0) PErr.adlHaircutActive
    let shortfall ← settleAndRefreshLeg dData mData fData slotIdx curSlot (mode == 0)
    let freeCap ← PortfolioHeader.get_capital fData
    let legLock ← Leg.get_lockedMm lp
    let posPnl ← Leg.get_posPnl lp
    let rawClose :=
      if shortfall > 0 || (freeCap == 0 && legLock == 0) || reqQty == 0 || reqQty >= rawB then rawB
      else reqQty
    let remRaw := rawB - rawClose
    let mktArr ← stackAlloc 8
    storeU64 mktArr 0 mkt
    let (trailStart, trailCnt) ← if mode == 1 then do
        SolanaM.require (n >= 9) Err.notEnoughAccountKeys
        let lpTmp ← AccountView.nextCursor tokProg
        let loTmp ← AccountView.nextCursor lpTmp
        let tc := if n > 9 then n - 9 else 0
        let ts ← if tc > 0 then AccountView.nextCursor loTmp else Pure.pure 0
        Pure.pure (ts, tc)
      else do
        let tc := if n > 7 then n - 7 else 0
        let ts ← if tc > 0 then AccountView.nextCursor tokProg else Pure.pure 0
        Pure.pure (ts, tc)
    let freshCtx ← stackAlloc 40
    storeU64 freshCtx 0 pid
    storeU64 freshCtx 8 mktArr
    storeU64 freshCtx 16 1
    storeU64 freshCtx 24 trailStart
    storeU64 freshCtx 32 trailCnt
    checkAllLegsFreshLoop fData freshCtx curSlot 0 false
    let availCap ← checkedAdd64 freeCap legLock
    if shortfall == 0 then
      let totMm ← sumPortfolioMmLoop fData 0 0
      let portEq ← sumPortfolioEqLoop fData freshCtx curSlot 0 freeCap
      let tgtMm ← Leg.get_cachedMm lp
      let tgtEq := Kernels.satAdd64 availCap posPnl
      -- `#366`: Mode 1 may also take a leg whose own equity is below half its own maintenance margin.
      SolanaM.require (portEq < totMm || (mode == 1 && tgtEq < tgtMm / 2)) PErr.positionHealthy
      if tgtEq >= tgtMm then
        let hasSick ← hasUnderMmLegLoop fData freshCtx curSlot 0 0
        SolanaM.require (hasSick == 0) PErr.positionHealthy
    SolanaM.require (mode == 1 || shortfall > 0) PErr.invalidParams
    let markP ← Market.get_markPrice mData
    let closeEff ← sideEffQty mData side rawClose
    let notional ← mulDiv64Ceil closeEff markP POS_SCALE
    let maxFee ← mulDiv64 notional (← Market.get_liqFeeBps mData) BPS_DEN
    let liqFee := if maxFee < availCap then maxFee else availCap
    if remRaw > 0 then
      let minMm ← Market.get_minMm mData
      let mmBps ← Market.get_mmBps mData
      let isLong := side == SIDE_LONG
      let oiSide ← loadU64 mData (if isLong then Market.oiLongOff else Market.oiShortOff)
      let rawSide ← loadU64 mData (if isLong then Market.rawBasisLongOff else Market.rawBasisShortOff)
      let remEff ← effQtyCeil remRaw oiSide rawSide
      let remCap ← legCloseCap remRaw oiSide rawSide
      let remMm ← computeMarginWithAdlFloor remEff oiSide rawSide markP mmBps minMm
      let postAvail := availCap - liqFee
      let postEq ← checkedAdd64 postAvail posPnl
      SolanaM.require (remCap > 0 && remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm)
        PErr.invalidParams
    if liqFee > 0 then
      let feeFree := if liqFee < freeCap then liqFee else freeCap
      let feeLock := liqFee - feeFree
      if feeFree > 0 then PortfolioHeader.set_capital fData (freeCap - feeFree)
      if feeLock > 0 then
        Leg.set_lockedMm lp (legLock - feeLock)
        let _ ← PortfolioHeader.sub_totalLockedMm fData feeLock
      let _ ← Dex.sub_totalCapital dData liqFee
      let _ ← Dex.sub_vaultBalance dData liqFee
      let dec ← Dex.get_decimals dData
      let bump ← Dex.get_vaultBump dData
      runLiqFeeCpi dex liqTok mint vault tokProg dec bump liqFee
    if mode == 1 then
      SolanaM.require (shortfall == 0) PErr.insufficientMargin
      SolanaM.require (n >= 9) Err.notEnoughAccountKeys
      let liqPfl ← AccountView.nextCursor tokProg
      let liqOwner ← AccountView.nextCursor liqPfl
      AccountView.requireNonDup liqPfl PErr.aliasedAccounts
      AccountView.requireNonDup liqOwner PErr.aliasedAccounts
      AccountView.requireSigner liqOwner
      AccountView.requireWritable liqPfl
      requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
      checkOwnedMagic liqPfl pid PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
      let lData := AccountView.dataPtr liqPfl
      PortfolioHeader.require_dex lData (AccountView.keyPtr dex) PErr.dexMismatch
      PortfolioHeader.require_owner lData (AccountView.keyPtr liqOwner) PErr.ownerMismatch
      let oiSide ← if side == SIDE_LONG then Market.get_oiLong mData else Market.get_oiShort mData
      SolanaM.require (oiSide > 0) PErr.adlHaircutActive
      let liqSlot ← findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid
      let liqSide ← Leg.get_side (legPtrAt lData liqSlot)
      SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
      let _ ← settleAndRefreshLeg dData mData lData liqSlot curSlot false
      creditLegRaw mData lData liqSlot side rawClose curSlot
      requirePortfolioIm lData freshCtx curSlot
    else
      if (← Market.get_status mData) == STATUS_WINDDOWN then
        if side == SIDE_LONG then
          closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
        else
          closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
      else
        let oiL ← Market.get_oiLong mData
        let oiS ← Market.get_oiShort mData
        let rL ← Market.get_rawBasisLong mData
        let rS ← Market.get_rawBasisShort mData
        let minOi := if oiL < oiS then oiL else oiS
        let oiSide := if side == SIDE_LONG then oiL else oiS
        let rawSide := if side == SIDE_LONG then rL else rS
        let effProp ← proportionalOiForRawU64 rawClose oiSide rawSide
        let eff := if effProp < minOi then effProp else minOi
        let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
        let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
        let remOi := minOi - eff
        let sameSideRem := if side == SIDE_LONG then rL' else rS'
        let belowFloor :=
          (eff == minOi && sameSideRem > 0) ||
          (eff < minOi &&
           ((rL' > 0 && (← deriveAdlU64 remOi rL') < ADL_MIN) ||
            (rS' > 0 && (← deriveAdlU64 remOi rS') < ADL_MIN)))
        if belowFloor then
          Market.set_status mData STATUS_WINDDOWN
          if side == SIDE_LONG then
            closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
          else
            closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
        else
          let oiL' := oiL - eff
          let oiS' := oiS - eff
          SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
          Market.set_oiLong mData oiL'
          Market.set_oiShort mData oiS'
          Market.set_rawBasisLong mData rL'
          Market.set_rawBasisShort mData rS'
          Market.set_adlLong mData (← deriveAdlU64 oiL' rL')
          Market.set_adlShort mData (← deriveAdlU64 oiS' rS')
    debitLegRaw mData fData slotIdx rawClose curSlot
    freeLegIfEmpty fData slotIdx) := by
  funext s
  change PortEq.At _ s = PortEq.At _ s
  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [Percolator.Core.Impl.handleLiquidateDsl, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
  refine PortEq.to_right (PortEq.last_is (by simp -zeta only; rfl)) ?_
  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
  refine PortEq.to_left PortEq.check_prop ?_
  refine PortEq.to_right PortEq.check_prop ?_
  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
  ·
    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
    extract_lets +onlyGivenNames -merge j0 j1 j2
    subst j0
    subst j1
    subst j2
    refine Eq.symm ?_
    extract_lets +onlyGivenNames -merge j3 j4 j5
    refine Eq.symm ?_
    subst j3
    subst j4
    subst j5
    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
    refine PortEq.to_left PortEq.check_prop ?_
    refine PortEq.to_right PortEq.check_prop ?_
    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
    ·
      extract_lets +onlyGivenNames -merge j6
      subst j6
      refine Eq.symm ?_
      extract_lets +onlyGivenNames -merge j7
      refine Eq.symm ?_
      subst j7
      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
      refine PortEq.to_left PortEq.check_and ?_
      refine PortEq.to_left PortEq.run_check ?_
      refine PortEq.to_right PortEq.check_and ?_
      refine PortEq.to_right PortEq.run_check ?_
      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
      ·
        refine PortEq.to_left PortEq.check_prop ?_
        refine PortEq.to_right PortEq.check_prop ?_
        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
        ·
          refine PortEq.to_left PortEq.run_u64 ?_
          refine PortEq.to_left PortEq.check_prop ?_
          refine PortEq.to_right PortEq.run_u64 ?_
          refine PortEq.to_right PortEq.check_prop ?_
          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
          ·
            with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
            with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
            with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
            with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
            extract_lets +onlyGivenNames -merge j8 j9
            subst j8
            subst j9
            refine Eq.symm ?_
            extract_lets +onlyGivenNames -merge j10 j11
            refine Eq.symm ?_
            subst j10
            subst j11
            with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
            refine PortEq.to_left PortEq.run_put64 ?_
            refine PortEq.to_right PortEq.run_put64 ?_
            extract_lets +onlyGivenNames -merge j12
            refine Eq.symm ?_
            extract_lets +onlyGivenNames -merge j13
            refine Eq.symm ?_
            refine PortEq.meet_ll (∀ x0 t, PortEq.At (j12 x0) t = PortEq.At (j13 x0) t) ?_ (fun same_j12 => ?_)
            ·
              intro _ _
              simp -zeta only [j12, j13]
            clear_value j12 j13
            extract_lets +onlyGivenNames -merge j14
            subst j14
            refine Eq.symm ?_
            extract_lets +onlyGivenNames -merge j15
            refine Eq.symm ?_
            subst j15
            extract_lets +onlyGivenNames -merge j16
            refine Eq.symm ?_
            extract_lets +onlyGivenNames -merge j17
            refine Eq.symm ?_
            refine PortEq.meet_ll (∀ x0 t, PortEq.At (j16 x0) t = PortEq.At (j17 x0) t) ?_ (fun same_j16 => ?_)
            ·
              intro _ _
              simp -zeta only [j16, j17]
              with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
              refine PortEq.to_left PortEq.run_put64 ?_
              refine PortEq.to_left PortEq.run_put64 ?_
              refine PortEq.to_left PortEq.run_put64 ?_
              refine PortEq.to_left PortEq.run_put64 ?_
              refine PortEq.to_left PortEq.run_put64 ?_
              refine PortEq.to_right PortEq.run_put64 ?_
              refine PortEq.to_right PortEq.run_put64 ?_
              refine PortEq.to_right PortEq.run_put64 ?_
              refine PortEq.to_right PortEq.run_put64 ?_
              refine PortEq.to_right PortEq.run_put64 ?_
              with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
              with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
              extract_lets +onlyGivenNames -merge j18
              refine Eq.symm ?_
              extract_lets +onlyGivenNames -merge j19
              refine Eq.symm ?_
              refine PortEq.meet_ll (∀ x0 t, PortEq.At (j18 x0) t = PortEq.At (j19 x0) t) ?_ (fun same_j18 => ?_)
              ·
                intro _ _
                simp -zeta only [j18, j19]
                refine PortEq.to_left PortEq.run_ite ?_
                refine PortEq.to_right PortEq.run_ite ?_
                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                ·
                  refine PortEq.to_left PortEq.run_check ?_
                  refine PortEq.to_right PortEq.run_check ?_
                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                  ·
                    refine PortEq.to_left PortEq.check_prop ?_
                    refine PortEq.to_right PortEq.check_prop ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
                      refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
                      refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                      refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
                      refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
                      refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                      ·
                        refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                        refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                        ·
                          refine PortEq.to_left (PortEq.head_is (by simp -zeta only [Percolator.Core.Impl.checkLiqMode1Dsl, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                          refine PortEq.to_left PortEq.run_assoc ?_
                          refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.AccountView.isSigner, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                          refine PortEq.to_left PortEq.run_assoc ?_
                          refine PortEq.to_left PortEq.run_raw8 ?_
                          refine PortEq.to_left PortEq.run_pure ?_
                          refine PortEq.to_left PortEq.run_assoc ?_
                          refine PortEq.to_left PortEq.run_check ?_
                          refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.AccountView.requireSigner, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                          refine PortEq.to_right PortEq.run_assoc ?_
                          refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.AccountView.isSigner, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                          refine PortEq.to_right PortEq.run_assoc ?_
                          refine PortEq.to_right PortEq.run_raw8 ?_
                          refine PortEq.to_right PortEq.run_pure ?_
                          refine PortEq.to_right PortEq.run_check ?_
                          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                          ·
                            refine PortEq.to_left PortEq.run_assoc ?_
                            refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.AccountView.isWritable, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                            refine PortEq.to_left PortEq.run_assoc ?_
                            refine PortEq.to_left PortEq.run_raw8 ?_
                            refine PortEq.to_left PortEq.run_pure ?_
                            refine PortEq.to_left PortEq.run_assoc ?_
                            refine PortEq.to_left PortEq.run_check ?_
                            refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.AccountView.requireWritable, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                            refine PortEq.to_right PortEq.run_assoc ?_
                            refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.AccountView.isWritable, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                            refine PortEq.to_right PortEq.run_assoc ?_
                            refine PortEq.to_right PortEq.run_raw8 ?_
                            refine PortEq.to_right PortEq.run_pure ?_
                            refine PortEq.to_right PortEq.run_check ?_
                            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                            ·
                              refine PortEq.to_left PortEq.run_assoc ?_
                              refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.pubkeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                              refine PortEq.to_left PortEq.run_assoc ?_
                              refine PortEq.to_left PortEq.run_raw64 ?_
                              refine PortEq.to_left PortEq.run_assoc ?_
                              refine PortEq.to_left PortEq.run_raw64 ?_
                              refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyNe, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                              refine PortEq.to_right PortEq.run_assoc ?_
                              refine PortEq.both_call_of (fun _ _ _ => ?_)
                              refine PortEq.to_left PortEq.run_assoc ?_
                              refine PortEq.to_left PortEq.run_check ?_
                              refine PortEq.to_right PortEq.run_check ?_
                              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                              ·
                                refine PortEq.to_left PortEq.run_assoc ?_
                                refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.pubkeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                refine PortEq.to_left PortEq.run_assoc ?_
                                refine PortEq.to_left PortEq.run_raw64 ?_
                                refine PortEq.to_left PortEq.run_assoc ?_
                                refine PortEq.to_left PortEq.run_raw64 ?_
                                refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.checkOwnedMagic, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                refine PortEq.to_right PortEq.run_assoc ?_
                                refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.checkOwned, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                refine PortEq.to_right PortEq.run_assoc ?_
                                refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                refine PortEq.to_right PortEq.run_assoc ?_
                                refine PortEq.both_call_of (fun _ _ _ => ?_)
                                refine PortEq.to_left PortEq.run_assoc ?_
                                refine PortEq.to_left PortEq.run_check ?_
                                refine PortEq.to_right PortEq.run_check ?_
                                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                ·
                                  refine PortEq.to_left PortEq.run_assoc ?_
                                  refine PortEq.to_right PortEq.run_assoc ?_
                                  refine PortEq.both_call_of (fun _ _ _ => ?_)
                                  refine PortEq.to_left PortEq.run_assoc ?_
                                  refine PortEq.to_left PortEq.run_check ?_
                                  refine PortEq.to_right PortEq.run_check ?_
                                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                  ·
                                    refine PortEq.to_left PortEq.run_assoc ?_
                                    refine PortEq.to_left (PortEq.run_u32_0 (by decide)) ?_
                                    refine PortEq.to_left PortEq.run_assoc ?_
                                    refine PortEq.to_left PortEq.run_check ?_
                                    refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.checkMagic, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                    refine PortEq.to_right PortEq.run_assoc ?_
                                    refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.AccountView.readDataU32, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                    refine PortEq.to_right (PortEq.head_is (by simp -zeta only [UInt64.add_zero]; rfl)) ?_
                                    refine PortEq.to_right PortEq.run_raw32 ?_
                                    refine PortEq.to_right PortEq.run_check ?_
                                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                    ·
                                      refine Eq.symm ?_
                                      extract_lets +onlyGivenNames -merge j20
                                      refine Eq.symm ?_
                                      subst j20
                                      refine PortEq.to_left PortEq.run_assoc ?_
                                      refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.pubkeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                      refine PortEq.to_left PortEq.run_assoc ?_
                                      refine PortEq.to_left PortEq.run_raw64 ?_
                                      refine PortEq.to_left PortEq.run_assoc ?_
                                      refine PortEq.to_left PortEq.run_raw64 ?_
                                      refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.PortfolioHeader.require_dex, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                      refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                      refine PortEq.to_right PortEq.run_assoc ?_
                                      refine PortEq.both_call_of (fun _ _ _ => ?_)
                                      refine PortEq.to_left PortEq.run_assoc ?_
                                      refine PortEq.to_left PortEq.run_check ?_
                                      refine PortEq.to_right PortEq.run_check ?_
                                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                      ·
                                        refine PortEq.to_left PortEq.run_assoc ?_
                                        refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.pubkeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                        refine PortEq.to_left PortEq.run_assoc ?_
                                        refine PortEq.to_left PortEq.run_raw64 ?_
                                        refine PortEq.to_left PortEq.run_assoc ?_
                                        refine PortEq.to_left PortEq.run_raw64 ?_
                                        refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.PortfolioHeader.require_owner, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                        refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                        refine PortEq.to_right PortEq.run_assoc ?_
                                        refine PortEq.both_call_of (fun _ _ _ => ?_)
                                        refine PortEq.to_left PortEq.run_check ?_
                                        refine PortEq.to_right PortEq.run_check ?_
                                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                        ·
                                          extract_lets +onlyGivenNames -merge j21
                                          subst j21
                                          extract_lets +onlyGivenNames -merge j22
                                          refine Eq.symm ?_
                                          extract_lets +onlyGivenNames -merge j23
                                          refine Eq.symm ?_
                                          refine PortEq.meet_ll (∀ x0 t, PortEq.At (j22 x0) t = PortEq.At (j23 x0) t) ?_ (fun same_j22 => ?_)
                                          ·
                                            intro _ _
                                            simp -zeta only [j22, j23]
                                            refine PortEq.to_left PortEq.check_prop ?_
                                            refine PortEq.to_right PortEq.check_prop ?_
                                            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                            ·
                                              with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                              with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                              refine PortEq.to_left PortEq.run_check ?_
                                              refine PortEq.to_right PortEq.run_check ?_
                                              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                              ·
                                                with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                refine (same_j12 _ _).trans ?_
                                                rfl
                                              ·
                                                rfl
                                            ·
                                              rfl
                                          clear_value j22 j23
                                          refine PortEq.to_left PortEq.run_ite ?_
                                          refine PortEq.to_right PortEq.run_ite ?_
                                          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                          ·
                                            with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                            refine (same_j22 _ _).trans ?_
                                            rfl
                                          ·
                                            with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                            refine (same_j22 _ _).trans ?_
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
                ·
                  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                  refine PortEq.to_left PortEq.run_ite ?_
                  refine PortEq.to_right PortEq.run_ite ?_
                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                  ·
                    refine PortEq.to_left PortEq.run_ite ?_
                    refine PortEq.to_right PortEq.run_ite ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                      refine (same_j12 _ _).trans ?_
                      rfl
                    ·
                      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                      refine (same_j12 _ _).trans ?_
                      rfl
                  ·
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    extract_lets +onlyGivenNames -merge j24 j25 j26
                    subst j24
                    subst j25
                    subst j26
                    refine Eq.symm ?_
                    extract_lets +onlyGivenNames -merge j27 j28 j29
                    refine Eq.symm ?_
                    subst j27
                    subst j28
                    subst j29
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    extract_lets +onlyGivenNames -merge j30
                    subst j30
                    refine Eq.symm ?_
                    extract_lets +onlyGivenNames -merge j31
                    refine Eq.symm ?_
                    subst j31
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    extract_lets +onlyGivenNames -merge j32 j33
                    subst j32
                    subst j33
                    refine Eq.symm ?_
                    extract_lets +onlyGivenNames -merge j34 j35
                    refine Eq.symm ?_
                    subst j34
                    subst j35
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    extract_lets +onlyGivenNames -merge j36
                    subst j36
                    refine Eq.symm ?_
                    extract_lets +onlyGivenNames -merge j37
                    refine Eq.symm ?_
                    subst j37
                    refine PortEq.to_left PortEq.run_ite ?_
                    refine PortEq.to_right PortEq.run_ite ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                      refine PortEq.to_left PortEq.run_ite ?_
                      refine PortEq.to_right PortEq.run_ite ?_
                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                      ·
                        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                        refine (same_j12 _ _).trans ?_
                        rfl
                      ·
                        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                        refine (same_j12 _ _).trans ?_
                        rfl
                    ·
                      extract_lets +onlyGivenNames -merge j38 j39
                      subst j38
                      subst j39
                      refine Eq.symm ?_
                      extract_lets +onlyGivenNames -merge j40 j41
                      refine Eq.symm ?_
                      subst j40
                      subst j41
                      refine PortEq.to_left PortEq.check_and ?_
                      refine PortEq.to_left PortEq.check_prop ?_
                      refine PortEq.to_right PortEq.check_and ?_
                      refine PortEq.to_right PortEq.check_prop ?_
                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                      ·
                        refine PortEq.to_left PortEq.check_prop ?_
                        refine PortEq.to_right PortEq.check_prop ?_
                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                        ·
                          with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                          with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                          with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                          with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                          with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                          with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                          with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                          with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                          refine (same_j12 _ _).trans ?_
                          rfl
                        ·
                          rfl
                      ·
                        rfl
              clear_value j18 j19
              extract_lets +onlyGivenNames -merge j42
              refine Eq.symm ?_
              extract_lets +onlyGivenNames -merge j43
              refine Eq.symm ?_
              refine PortEq.meet_ll (∀ x0 t, PortEq.At (j42 x0) t = PortEq.At (j43 x0) t) ?_ (fun same_j42 => ?_)
              ·
                intro _ _
                simp -zeta only [j42, j43]
                refine PortEq.to_left PortEq.run_check ?_
                refine PortEq.to_right PortEq.run_check ?_
                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                ·
                  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                  extract_lets +onlyGivenNames -merge j44
                  subst j44
                  refine Eq.symm ?_
                  extract_lets +onlyGivenNames -merge j45
                  refine Eq.symm ?_
                  subst j45
                  extract_lets +onlyGivenNames -merge j46
                  subst j46
                  refine Eq.symm ?_
                  extract_lets +onlyGivenNames -merge j47
                  refine Eq.symm ?_
                  subst j47
                  extract_lets +onlyGivenNames -merge j48
                  subst j48
                  refine Eq.symm ?_
                  extract_lets +onlyGivenNames -merge j49
                  refine Eq.symm ?_
                  subst j49
                  extract_lets +onlyGivenNames -merge j50
                  refine Eq.symm ?_
                  extract_lets +onlyGivenNames -merge j51
                  refine Eq.symm ?_
                  refine PortEq.meet_ll (∀ x0 t, PortEq.At (j50 x0) t = PortEq.At (j51 x0) t) ?_ (fun same_j50 => ?_)
                  ·
                    intro _ _
                    simp -zeta only [j50, j51]
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    refine (same_j18 _ _).trans ?_
                    rfl
                  clear_value j50 j51
                  extract_lets +onlyGivenNames -merge j52
                  refine Eq.symm ?_
                  extract_lets +onlyGivenNames -merge j53
                  refine Eq.symm ?_
                  refine PortEq.meet_ll (∀ x0 t, PortEq.At (j52 x0) t = PortEq.At (j53 x0) t) ?_ (fun same_j52 => ?_)
                  ·
                    intro _ _
                    simp -zeta only [j52, j53]
                    refine PortEq.to_left PortEq.run_ite ?_
                    refine PortEq.to_right PortEq.run_ite ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                      refine (same_j50 _ _).trans ?_
                      rfl
                    ·
                      refine (same_j50 _ _).trans ?_
                      rfl
                  clear_value j52 j53
                  extract_lets +onlyGivenNames -merge j54
                  refine Eq.symm ?_
                  extract_lets +onlyGivenNames -merge j55
                  refine Eq.symm ?_
                  refine PortEq.meet_ll (∀ x0 t, PortEq.At (j54 x0) t = PortEq.At (j55 x0) t) ?_ (fun same_j54 => ?_)
                  ·
                    intro _ _
                    simp -zeta only [j54, j55]
                    refine PortEq.to_left PortEq.run_ite ?_
                    refine PortEq.to_right PortEq.run_ite ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      refine PortEq.to_left PortEq.run_ite ?_
                      refine PortEq.to_right PortEq.run_ite ?_
                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                      ·
                        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                        refine (same_j52 _ _).trans ?_
                        rfl
                      ·
                        refine (same_j52 _ _).trans ?_
                        rfl
                    ·
                      refine (same_j18 _ _).trans ?_
                      rfl
                  clear_value j54 j55
                  refine PortEq.to_left PortEq.run_ite ?_
                  refine PortEq.to_right PortEq.run_ite ?_
                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                  ·
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    refine PortEq.to_left PortEq.run_u64 ?_
                    refine PortEq.to_left PortEq.run_u64 ?_
                    refine PortEq.to_right PortEq.run_u64 ?_
                    refine PortEq.to_right PortEq.run_u64 ?_
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    extract_lets +onlyGivenNames -merge j56
                    subst j56
                    refine Eq.symm ?_
                    extract_lets +onlyGivenNames -merge j57
                    refine Eq.symm ?_
                    subst j57
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    refine PortEq.to_left PortEq.check_and ?_
                    refine PortEq.to_left PortEq.check_and ?_
                    refine PortEq.to_left PortEq.check_and ?_
                    refine PortEq.to_left PortEq.check_and ?_
                    refine PortEq.to_left PortEq.check_prop ?_
                    refine PortEq.to_right PortEq.check_and ?_
                    refine PortEq.to_right PortEq.check_and ?_
                    refine PortEq.to_right PortEq.check_and ?_
                    refine PortEq.to_right PortEq.check_and ?_
                    refine PortEq.to_right PortEq.check_prop ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      refine PortEq.to_left PortEq.check_prop ?_
                      refine PortEq.to_right PortEq.check_prop ?_
                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                      ·
                        refine PortEq.to_left PortEq.check_prop ?_
                        refine PortEq.to_right PortEq.check_prop ?_
                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                        ·
                          refine PortEq.to_left PortEq.check_prop ?_
                          refine PortEq.to_right PortEq.check_prop ?_
                          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                          ·
                            refine PortEq.to_left PortEq.check_prop ?_
                            refine PortEq.to_right PortEq.check_prop ?_
                            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                            ·
                              refine (same_j54 _ _).trans ?_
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
                    refine (same_j54 _ _).trans ?_
                    rfl
                ·
                  rfl
              clear_value j42 j43
              refine PortEq.to_left PortEq.run_ite ?_
              refine PortEq.to_right PortEq.run_ite ?_
              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
              ·
                with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                extract_lets +onlyGivenNames -merge j58
                subst j58
                refine Eq.symm ?_
                extract_lets +onlyGivenNames -merge j59
                refine Eq.symm ?_
                subst j59
                refine PortEq.to_left PortEq.run_check ?_
                refine PortEq.to_right PortEq.run_check ?_
                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                ·
                  refine PortEq.to_left PortEq.run_ite ?_
                  refine PortEq.to_right PortEq.run_ite ?_
                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                  ·
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    refine PortEq.to_left PortEq.run_check ?_
                    refine PortEq.to_right PortEq.run_check ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      refine (same_j42 _ _).trans ?_
                      rfl
                    ·
                      rfl
                  ·
                    refine (same_j42 _ _).trans ?_
                    rfl
                ·
                  rfl
              ·
                refine (same_j42 _ _).trans ?_
                rfl
            clear_value j16 j17
            refine PortEq.to_left PortEq.run_ite ?_
            refine PortEq.to_right PortEq.run_ite ?_
            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
            ·
              refine PortEq.to_left PortEq.check_prop ?_
              refine PortEq.to_right PortEq.check_prop ?_
              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
              ·
                refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
                refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
                extract_lets +onlyGivenNames -merge j60
                subst j60
                refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
                refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
                refine Eq.symm ?_
                extract_lets +onlyGivenNames -merge j61
                refine Eq.symm ?_
                subst j61
                extract_lets +onlyGivenNames -merge j62
                refine Eq.symm ?_
                extract_lets +onlyGivenNames -merge j63
                refine Eq.symm ?_
                refine PortEq.meet_ll (∀ x0 t, PortEq.At (j62 x0) t = PortEq.At (j63 x0) t) ?_ (fun same_j62 => ?_)
                ·
                  intro _ _
                  simp -zeta only [j62, j63]
                  refine (same_j16 _ _).trans ?_
                  refine PortEq.to_right PortEq.run_pure ?_
                  rfl
                clear_value j62 j63
                refine PortEq.to_left PortEq.run_ite ?_
                refine PortEq.to_right PortEq.run_ite ?_
                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                ·
                  refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
                  refine (same_j62 _ _).trans ?_
                  refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
                  rfl
                ·
                  refine (same_j62 _ _).trans ?_
                  refine PortEq.to_right PortEq.run_pure ?_
                  rfl
              ·
                rfl
            ·
              extract_lets +onlyGivenNames -merge j64
              subst j64
              refine Eq.symm ?_
              extract_lets +onlyGivenNames -merge j65
              refine Eq.symm ?_
              subst j65
              extract_lets +onlyGivenNames -merge j66
              refine Eq.symm ?_
              extract_lets +onlyGivenNames -merge j67
              refine Eq.symm ?_
              refine PortEq.meet_ll (∀ x0 t, PortEq.At (j66 x0) t = PortEq.At (j67 x0) t) ?_ (fun same_j66 => ?_)
              ·
                intro _ _
                simp -zeta only [j66, j67]
                refine (same_j16 _ _).trans ?_
                refine PortEq.to_right PortEq.run_pure ?_
                rfl
              clear_value j66 j67
              refine PortEq.to_left PortEq.run_ite ?_
              refine PortEq.to_right PortEq.run_ite ?_
              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
              ·
                refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
                refine (same_j66 _ _).trans ?_
                refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
                rfl
              ·
                refine (same_j66 _ _).trans ?_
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

end Percolator.Core.Impl
