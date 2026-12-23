/- Written by ripsolve port.sh: ported handlers equal their text before the port. -/
import Percolator.GovernanceModule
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

namespace Percolator.GovernanceModule
open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Verify
open LeanSVM.Verify.DslGenericEntry
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- `handleInitGovRealm` equals its text before the port. -/
theorem handleInitGovRealm_eq (input : Ptr) : handleInitGovRealm input = (do
    let (n, realm, ix, progId) ← parseIxOnly input
    SolanaM.require (n >= 4 && ix.len >= 9) Err.invalidInstructionData
    let mint ← AccountView.nextCursor realm
    let vault ← AccountView.nextCursor mint
    let tokProg ← AccountView.nextCursor vault
    checkRec realm progId GovRealm.size 0
    SolanaM.require (← AccountView.isSigner realm) Err.missingRequiredSignature
    SolanaM.require (← AccountView.isWritable realm) Err.invalidAccountData
    AccountView.requireNonDup tokProg GErr.aliased
    checkTokenProg tokProg
    checkSplMint mint tokProg
    let period ← loadU64 ix.ptr 1
    SolanaM.require (period > 0) GErr.badParams
    let buf ← derivePda TAG_GOV_ESCROW (AccountView.keyPtr realm) (AccountView.keyPtr realm) 0 progId
    checkSplAccount vault tokProg (AccountView.keyPtr mint) (buf + 72)
    let bump ← loadU8 buf 4
    let rData := AccountView.dataPtr realm
    GovRealm.set_magic rData GOV_REALM_MAGIC
    GovRealm.set_version rData 1
    GovRealm.set_escAuthBump rData bump
    GovRealm.copy_mint rData (AccountView.keyPtr mint)
    GovRealm.set_votingPeriodSlots rData period
    GovRealm.set_nextProposalId rData 0
    GovRealm.copy_escrowVault rData (AccountView.keyPtr vault)) := by
  funext s
  change PortEq.At _ s = PortEq.At _ s
  refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.Input.parseIxOnly, LeanSVM.Input.numAccounts, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.to_right PortEq.run_raw64 ?_
  refine Eq.symm ?_
  extract_lets +onlyGivenNames -merge j0
  refine Eq.symm ?_
  subst j0
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.right_read PortEq.reads_skip (fun _ _ => ?_)
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.to_right PortEq.run_raw64 ?_
  refine Eq.symm ?_
  extract_lets +onlyGivenNames -merge j1
  refine Eq.symm ?_
  subst j1
  refine PortEq.to_right PortEq.run_pure ?_
  refine PortEq.to_right (PortEq.last_is (by simp -zeta only; rfl)) ?_
  refine PortEq.to_right PortEq.check_and ?_
  refine PortEq.to_right PortEq.check_prop ?_
  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.handleInitGovRealm, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.userSplAccountQ, Percolator.GovernanceModule.Dsl.initRealmQ, Percolator.GovernanceModule.Dsl.initCursor, Percolator.GovernanceModule.Dsl.initMintPeriodQ, Percolator.GovernanceModule.Dsl.splVaultNoAuthQ, Percolator.GovernanceModule.Dsl.initRealmWrites, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.recQ, Percolator.GovernanceModule.Dsl.splMintQ, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Input.parseIxOnly, LeanSVM.Input.numAccounts, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left PortEq.run_raw64 ?_
  extract_lets +onlyGivenNames -merge j2
  subst j2
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left (PortEq.run_read (by with_reducible assumption)) ?_
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left PortEq.run_raw64 ?_
  extract_lets +onlyGivenNames -merge j3
  subst j3
  refine PortEq.to_left PortEq.run_pure ?_
  refine PortEq.to_left PortEq.check_and ?_
  refine PortEq.to_left PortEq.check_prop ?_
  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
  ·
    refine PortEq.to_left PortEq.check_prop ?_
    refine PortEq.to_right PortEq.check_prop ?_
    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
    ·
      refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
      refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
      refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
      extract_lets +onlyGivenNames -merge j4
      subst j4
      refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
      refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
      refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
      refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
      refine PortEq.to_left (PortEq.ite_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
      refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkRec, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
      ·
        refine PortEq.to_right PortEq.run_assoc ?_
        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
        refine PortEq.to_left PortEq.run_check ?_
        refine PortEq.to_right PortEq.run_assoc ?_
        refine PortEq.to_right PortEq.run_check ?_
        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
        ·
          refine PortEq.to_right PortEq.run_assoc ?_
          refine PortEq.both_call_of (fun _ _ _ => ?_)
          refine PortEq.to_left PortEq.run_check ?_
          refine PortEq.to_right PortEq.run_assoc ?_
          refine PortEq.to_right PortEq.run_check ?_
          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
          ·
            refine PortEq.to_right PortEq.run_assoc ?_
            with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
            refine PortEq.to_left PortEq.run_check ?_
            refine PortEq.to_right PortEq.run_assoc ?_
            refine PortEq.to_right PortEq.run_check ?_
            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
            ·
              refine PortEq.to_left (PortEq.run_u32_0 (by decide)) ?_
              refine PortEq.to_left PortEq.run_check ?_
              refine PortEq.to_right PortEq.run_assoc ?_
              refine PortEq.to_right (PortEq.run_u32_0 (by decide)) ?_
              refine PortEq.to_right PortEq.run_check ?_
              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
              ·
                with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                refine PortEq.to_left PortEq.run_check ?_
                refine PortEq.to_right PortEq.run_check ?_
                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                ·
                  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                  refine PortEq.to_left PortEq.run_check ?_
                  refine PortEq.to_right PortEq.run_check ?_
                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                  ·
                    refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                    refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                      refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                      refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkSplMint, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                      refine PortEq.to_right PortEq.run_assoc ?_
                      refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                      ·
                        refine PortEq.to_right PortEq.run_assoc ?_
                        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                        refine PortEq.to_left PortEq.run_check ?_
                        refine PortEq.to_right PortEq.run_assoc ?_
                        refine PortEq.to_right PortEq.run_check ?_
                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                        ·
                          refine PortEq.to_right PortEq.run_assoc ?_
                          with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                          refine PortEq.to_left PortEq.run_check ?_
                          refine PortEq.to_right PortEq.run_assoc ?_
                          refine PortEq.to_right PortEq.run_check ?_
                          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                          ·
                            refine PortEq.to_left PortEq.run_u8 ?_
                            refine PortEq.to_left PortEq.run_check ?_
                            refine PortEq.to_right PortEq.run_assoc ?_
                            refine PortEq.to_right PortEq.run_u8 ?_
                            refine PortEq.to_right PortEq.run_assoc ?_
                            refine PortEq.to_right PortEq.run_check ?_
                            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                            ·
                              refine PortEq.to_left PortEq.run_u32 ?_
                              refine PortEq.to_left PortEq.run_check ?_
                              refine PortEq.to_right PortEq.run_assoc ?_
                              refine PortEq.to_right PortEq.run_u32 ?_
                              refine PortEq.to_right PortEq.run_check ?_
                              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                              ·
                                refine PortEq.to_right PortEq.run_u64 ?_
                                refine PortEq.to_right PortEq.check_prop ?_
                                refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.arg, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                refine PortEq.to_left PortEq.run_u64 ?_
                                refine PortEq.to_left PortEq.check_prop ?_
                                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                ·
                                  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                  refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                                  refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkSplAccount, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                  refine PortEq.to_right PortEq.run_assoc ?_
                                  refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkUserSplAccount, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                  refine PortEq.to_right PortEq.run_assoc ?_
                                  refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                  ·
                                    refine PortEq.to_right PortEq.run_assoc ?_
                                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                    refine PortEq.to_left PortEq.run_check ?_
                                    refine PortEq.to_right PortEq.run_assoc ?_
                                    refine PortEq.to_right PortEq.run_check ?_
                                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                    ·
                                      refine PortEq.to_right PortEq.run_assoc ?_
                                      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                      refine PortEq.to_left PortEq.run_check ?_
                                      refine PortEq.to_right PortEq.run_assoc ?_
                                      refine PortEq.to_right PortEq.run_check ?_
                                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                      ·
                                        refine Eq.symm ?_
                                        extract_lets +onlyGivenNames -merge j5
                                        refine Eq.symm ?_
                                        subst j5
                                        refine PortEq.to_left (PortEq.head_is (by simp -zeta only [UInt64.add_zero]; rfl)) ?_
                                        refine PortEq.to_right PortEq.run_assoc ?_
                                        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                        refine PortEq.to_left PortEq.run_check ?_
                                        refine PortEq.to_right PortEq.run_assoc ?_
                                        refine PortEq.to_right PortEq.run_check ?_
                                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                        ·
                                          refine PortEq.to_left PortEq.run_u8 ?_
                                          refine PortEq.to_left PortEq.run_check ?_
                                          refine PortEq.to_right PortEq.run_assoc ?_
                                          refine PortEq.to_right PortEq.run_u8 ?_
                                          refine PortEq.to_right PortEq.run_check ?_
                                          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                          ·
                                            refine Eq.symm ?_
                                            extract_lets +onlyGivenNames -merge j6
                                            refine Eq.symm ?_
                                            subst j6
                                            refine PortEq.to_right PortEq.run_assoc ?_
                                            with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                            refine PortEq.to_left PortEq.run_check ?_
                                            refine PortEq.to_right PortEq.run_assoc ?_
                                            refine PortEq.to_right PortEq.run_check ?_
                                            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                            ·
                                              refine PortEq.to_left PortEq.run_u32 ?_
                                              refine PortEq.to_left PortEq.run_check ?_
                                              refine PortEq.to_right PortEq.run_assoc ?_
                                              refine PortEq.to_right PortEq.run_u32 ?_
                                              refine PortEq.to_right PortEq.run_assoc ?_
                                              refine PortEq.to_right PortEq.run_check ?_
                                              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                              ·
                                                refine PortEq.to_left PortEq.run_u32 ?_
                                                refine PortEq.to_left PortEq.run_check ?_
                                                refine PortEq.to_right PortEq.run_assoc ?_
                                                refine PortEq.to_right PortEq.run_u32 ?_
                                                refine PortEq.to_right PortEq.run_check ?_
                                                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                ·
                                                  refine PortEq.to_left PortEq.run_u8 ?_
                                                  extract_lets +onlyGivenNames -merge j7
                                                  subst j7
                                                  refine PortEq.to_right PortEq.run_u8 ?_
                                                  refine Eq.symm ?_
                                                  extract_lets +onlyGivenNames -merge j8
                                                  refine Eq.symm ?_
                                                  subst j8
                                                  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                  refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                  refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Writes.put, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                  refine PortEq.to_left PortEq.run_assoc ?_
                                                  refine PortEq.to_left PortEq.run_put64 ?_
                                                  refine PortEq.to_left PortEq.run_put64 ?_
                                                  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                  refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.GovRealm.set_votingPeriodSlots, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                  refine PortEq.to_right PortEq.run_put64 ?_
                                                  refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.GovRealm.set_nextProposalId, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                  refine PortEq.to_right PortEq.run_put64 ?_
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

/-- `handleLockVoteCoins` equals its text before the port. -/
theorem handleLockVoteCoins_eq (input : Ptr) : handleLockVoteCoins input = (do
    let (tokProg, voterTok, mint, vault, voter, amount, decimals) ← lockPrefix input
    tokenTransferChecked tokProg voterTok mint vault voter amount decimals) := by
  rfl

/-- `handleUnlockVoteCoins` equals its text before the port. -/
theorem handleUnlockVoteCoins_eq (input : Ptr) : handleUnlockVoteCoins input = (do
    let (tokProg, vault, mint, ownerTok, escAuth, amount, decimals, realmKey, bump) ← unlockPrefix input
    tokenTransferCheckedSigned tokProg vault mint ownerTok escAuth amount decimals TAG_GOV_ESCROW realmKey bump) := by
  rfl

/-- `handleCreateProposal` equals its text before the port. -/
theorem handleCreateProposal_eq (input : Ptr) : handleCreateProposal input = (do
    let (n, realm, ix, progId) ← parseIxOnly input
    SolanaM.require (n >= 3 && ix.len >= 75) Err.invalidInstructionData
    let prop ← AccountView.nextCursor realm
    let mint ← AccountView.nextCursor prop
    checkRec realm progId GovRealm.size GOV_REALM_MAGIC
    checkSized prop progId GovProposal.size
    SolanaM.require (← AccountView.isSigner prop) Err.missingRequiredSignature
    AccountView.requireNonDup mint GErr.aliased
    SolanaM.require (← AccountView.isWritable realm) Err.invalidAccountData
    let rData := AccountView.dataPtr realm
    let pData := AccountView.dataPtr prop
    SolanaM.require ((← GovProposal.get_magic pData) == 0) Err.accountAlreadyInitialized
    GovRealm.require_mint rData (AccountView.keyPtr mint) GErr.mintMismatch
    SolanaM.require ((← AccountView.dataLen mint) >= 82) GErr.mintMismatch
    let liveSupply ← loadU64 (AccountView.dataPtr mint) 36
    SolanaM.require (liveSupply > 0) GErr.badParams
    let proposalId ← GovRealm.get_nextProposalId rData
    let period ← GovRealm.get_votingPeriodSlots rData
    let actionKind ← loadU8 ix.ptr 1
    let targetKind ← loadU8 ix.ptr 2
    let newValue ← loadU64 ix.ptr 3
    let nowSlot ← getClockSlot
    let endSlot ← checkedAdd64 nowSlot period
    let nextId ← checkedAdd64 proposalId 1
    GovRealm.set_nextProposalId rData nextId
    GovProposal.set_magic pData GOV_PROP_MAGIC
    GovProposal.set_passed pData 0
    GovProposal.set_actionKind pData actionKind
    GovProposal.set_targetKind pData targetKind
    GovProposal.copy_realm pData (AccountView.keyPtr realm)
    GovProposal.set_proposalId pData proposalId
    GovProposal.copy_targetKey pData (ix.ptr + 11)
    GovProposal.copy_receiptProgram pData (ix.ptr + 43)
    GovProposal.set_newValue pData newValue
    GovProposal.set_votingEndSlot pData endSlot
    GovProposal.set_snapshotSupply pData liveSupply
    GovProposal.set_yesVotes pData 0) := by
  funext s
  change PortEq.At _ s = PortEq.At _ s
  refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.Input.parseIxOnly, LeanSVM.Input.numAccounts, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.to_right PortEq.run_raw64 ?_
  refine Eq.symm ?_
  extract_lets +onlyGivenNames -merge j0
  refine Eq.symm ?_
  subst j0
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.right_read PortEq.reads_skip (fun _ _ => ?_)
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.to_right PortEq.run_raw64 ?_
  refine Eq.symm ?_
  extract_lets +onlyGivenNames -merge j1
  refine Eq.symm ?_
  subst j1
  refine PortEq.to_right PortEq.run_pure ?_
  refine PortEq.to_right (PortEq.last_is (by simp -zeta only; rfl)) ?_
  refine PortEq.to_right PortEq.check_and ?_
  refine PortEq.to_right PortEq.check_prop ?_
  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.handleCreateProposal, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.createComputeS, Percolator.GovernanceModule.Dsl.recQ, Percolator.GovernanceModule.Dsl.createPropWrites, Percolator.GovernanceModule.Dsl.createRealmWrites, Percolator.GovernanceModule.Dsl.createCursor, Percolator.GovernanceModule.Dsl.createArgsQ, Percolator.GovernanceModule.Dsl.createPropQ, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.sizedQ, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Input.parseIxOnly, LeanSVM.Input.numAccounts, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left PortEq.run_raw64 ?_
  extract_lets +onlyGivenNames -merge j2
  subst j2
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left (PortEq.run_read (by with_reducible assumption)) ?_
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left PortEq.run_raw64 ?_
  extract_lets +onlyGivenNames -merge j3
  subst j3
  refine PortEq.to_left PortEq.run_pure ?_
  refine PortEq.to_left PortEq.check_and ?_
  refine PortEq.to_left PortEq.check_prop ?_
  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
  ·
    refine PortEq.to_left PortEq.check_prop ?_
    refine PortEq.to_right PortEq.check_prop ?_
    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
    ·
      refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
      refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
      extract_lets +onlyGivenNames -merge j4
      subst j4
      refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
      refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
      refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
      refine PortEq.to_left (PortEq.ite_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
      refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkRec, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
      ·
        refine PortEq.to_right PortEq.run_assoc ?_
        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
        refine PortEq.to_left PortEq.run_check ?_
        refine PortEq.to_right PortEq.run_assoc ?_
        refine PortEq.to_right PortEq.run_check ?_
        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
        ·
          refine PortEq.to_right PortEq.run_assoc ?_
          refine PortEq.both_call_of (fun _ _ _ => ?_)
          refine PortEq.to_left PortEq.run_check ?_
          refine PortEq.to_right PortEq.run_assoc ?_
          refine PortEq.to_right PortEq.run_check ?_
          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
          ·
            refine PortEq.to_right PortEq.run_assoc ?_
            with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
            refine PortEq.to_left PortEq.run_check ?_
            refine PortEq.to_right PortEq.run_assoc ?_
            refine PortEq.to_right PortEq.run_check ?_
            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
            ·
              refine PortEq.to_left (PortEq.run_u32_0 (by decide)) ?_
              refine PortEq.to_left PortEq.run_check ?_
              refine PortEq.to_right PortEq.run_assoc ?_
              refine PortEq.to_right (PortEq.run_u32_0 (by decide)) ?_
              refine PortEq.to_right PortEq.run_check ?_
              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
              ·
                refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkSized, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                refine PortEq.to_right PortEq.run_assoc ?_
                refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                ·
                  refine PortEq.to_right PortEq.run_assoc ?_
                  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                  refine PortEq.to_left PortEq.run_check ?_
                  refine PortEq.to_right PortEq.run_assoc ?_
                  refine PortEq.to_right PortEq.run_check ?_
                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                  ·
                    refine PortEq.to_right PortEq.run_assoc ?_
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    refine PortEq.to_left PortEq.run_check ?_
                    refine PortEq.to_right PortEq.run_assoc ?_
                    refine PortEq.to_right PortEq.run_check ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      refine PortEq.to_right PortEq.run_assoc ?_
                      refine PortEq.both_call_of (fun _ _ _ => ?_)
                      refine PortEq.to_left PortEq.run_check ?_
                      refine PortEq.to_right PortEq.run_assoc ?_
                      refine PortEq.to_right PortEq.run_check ?_
                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                      ·
                        refine PortEq.to_right PortEq.run_assoc ?_
                        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                        refine PortEq.to_left PortEq.run_check ?_
                        refine PortEq.to_right PortEq.run_check ?_
                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                        ·
                          with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                          refine PortEq.to_left PortEq.run_check ?_
                          refine PortEq.to_right PortEq.run_check ?_
                          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                          ·
                            refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                            refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                            ·
                              with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                              refine PortEq.to_left PortEq.run_check ?_
                              refine PortEq.to_right PortEq.run_check ?_
                              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                              ·
                                refine Eq.symm ?_
                                extract_lets +onlyGivenNames -merge j5 j6
                                refine Eq.symm ?_
                                subst j5
                                subst j6
                                refine PortEq.to_left (PortEq.run_u32_0 (by decide)) ?_
                                refine PortEq.to_left PortEq.run_check ?_
                                refine PortEq.to_left (PortEq.ite_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.GovProposal.get_magic, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                refine PortEq.to_right (PortEq.run_u32_0 (by decide)) ?_
                                refine PortEq.to_right PortEq.run_check ?_
                                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                ·
                                  refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                  refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.pubkeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                  refine PortEq.to_left PortEq.run_assoc ?_
                                  refine PortEq.to_left PortEq.run_raw64 ?_
                                  refine PortEq.to_left PortEq.run_assoc ?_
                                  refine PortEq.to_left PortEq.run_raw64 ?_
                                  refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.GovRealm.require_mint, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                  refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                  refine PortEq.to_right PortEq.run_assoc ?_
                                  refine PortEq.both_call_of (fun _ _ _ => ?_)
                                  refine PortEq.to_left PortEq.run_check ?_
                                  refine PortEq.to_right PortEq.run_check ?_
                                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                  ·
                                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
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
                                        refine PortEq.to_left PortEq.run_u64 ?_
                                        refine PortEq.to_left PortEq.run_u64 ?_
                                        refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                        refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.argByteAt, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                        refine PortEq.to_left PortEq.run_u8 ?_
                                        refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                        refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.argByteAt, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                        refine PortEq.to_left PortEq.run_u8 ?_
                                        refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                        refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.arg, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                        refine PortEq.to_left PortEq.run_u64 ?_
                                        refine PortEq.both_call_of (fun _ _ _ => ?_)
                                        refine PortEq.both_call_of (fun _ _ _ => ?_)
                                        refine PortEq.both_call_of (fun _ _ _ => ?_)
                                        refine PortEq.both_call_of (fun _ _ _ => ?_)
                                        extract_lets +onlyGivenNames -merge j7
                                        subst j7
                                        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                        refine PortEq.to_left (PortEq.last_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                        refine PortEq.to_left (PortEq.last_is (by simp -zeta only [LeanSVM.Writes.put, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                        refine PortEq.to_left PortEq.run_put64 ?_
                                        refine PortEq.to_left PortEq.run_put64 ?_
                                        refine PortEq.to_left PortEq.run_put64 ?_
                                        refine PortEq.to_left PortEq.run_last64 ?_
                                        refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.GovProposal.set_newValue, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                        refine PortEq.to_right PortEq.run_put64 ?_
                                        refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.GovProposal.set_votingEndSlot, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                        refine PortEq.to_right PortEq.run_put64 ?_
                                        refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.GovProposal.set_snapshotSupply, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                        refine PortEq.to_right PortEq.run_put64 ?_
                                        refine PortEq.to_right (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.GovProposal.set_yesVotes, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                        refine PortEq.to_right PortEq.run_last64 ?_
                                        with_reducible rfl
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

/-- `handleCastVote` equals its text before the port. -/
theorem handleCastVote_eq (input : Ptr) : handleCastVote input = (do
    let (n, prop, _, progId) ← parseIxOnly input
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    let escrow ← AccountView.nextCursor prop
    let voteRec ← AccountView.nextCursor escrow
    let voter ← AccountView.nextCursor voteRec
    checkRec prop progId GovProposal.size GOV_PROP_MAGIC
    checkRec escrow progId VoteEscrow.size GOV_ESCROW_MAGIC
    AccountView.requireNonDup voter GErr.aliased
    SolanaM.require (← AccountView.isSigner voter) Err.missingRequiredSignature
    SolanaM.require (← AccountView.isWritable prop) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable escrow) Err.invalidAccountData
    let pData := AccountView.dataPtr prop
    let eData := AccountView.dataPtr escrow
    let vData := AccountView.dataPtr voteRec
    checkSized voteRec progId VoteRecord.size
    SolanaM.require (← pubkeyEq (eData + VoteEscrow.realmOff) (pData + GovProposal.realmOff)) GErr.realmMismatch
    VoteEscrow.require_owner eData (AccountView.keyPtr voter) GErr.notOwner
    let endSlot ← GovProposal.get_votingEndSlot pData
    let proposalId ← GovProposal.get_proposalId pData
    let yes ← GovProposal.get_yesVotes pData
    let amount ← VoteEscrow.get_amount eData
    let unlockSlot ← VoteEscrow.get_unlockSlot eData
    let vMagic ← VoteRecord.get_magic vData
    let vId ← VoteRecord.get_proposalId vData
    let voted ← VoteRecord.get_voted vData
    let sameRealm ← pubkeyEq (vData + VoteRecord.realmOff) (pData + GovProposal.realmOff)
    checkPdaKey voteRec progId TAG_GOV_VOTE (AccountView.keyPtr prop) (AccountView.keyPtr voter) 32
    let nowSlot ← getClockSlot
    SolanaM.require (vMagic == 0 || vMagic == GOV_VOTE_MAGIC) GErr.badMagic
    let sameProp := vMagic == GOV_VOTE_MAGIC && sameRealm && vId == proposalId
    SolanaM.require (!sameProp || voted == 0) GErr.alreadyVoted
    SolanaM.require (nowSlot < endSlot) GErr.votingClosed
    SolanaM.require (amount > 0) GErr.insufficient
    let newYes ← checkedAdd64 yes amount
    VoteRecord.set_magic vData GOV_VOTE_MAGIC
    VoteRecord.set_voted vData 1
    VoteRecord.copy_realm vData (pData + GovProposal.realmOff)
    VoteRecord.set_proposalId vData proposalId
    VoteRecord.copy_voter vData (AccountView.keyPtr voter)
    VoteEscrow.set_unlockSlot eData (maxU64 unlockSlot endSlot)
    GovProposal.set_yesVotes pData newYes) := by
  funext s
  change PortEq.At _ s = PortEq.At _ s
  refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.Input.parseIxOnly, LeanSVM.Input.numAccounts, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.to_right PortEq.run_raw64 ?_
  refine Eq.symm ?_
  extract_lets +onlyGivenNames -merge j0
  refine Eq.symm ?_
  subst j0
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.right_read PortEq.reads_skip (fun _ _ => ?_)
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.to_right PortEq.run_raw64 ?_
  refine Eq.symm ?_
  extract_lets +onlyGivenNames -merge j1
  refine Eq.symm ?_
  subst j1
  refine PortEq.to_right PortEq.run_pure ?_
  refine PortEq.to_right (PortEq.last_is (by simp -zeta only; rfl)) ?_
  refine PortEq.to_right PortEq.check_prop ?_
  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.handleCastVote, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.votePropWrites, Percolator.GovernanceModule.Dsl.recQ, Percolator.GovernanceModule.Dsl.voteSignerQ, Percolator.GovernanceModule.Dsl.voteArgsQ, Percolator.GovernanceModule.Dsl.voteCursor, Percolator.GovernanceModule.Dsl.voteTallyS, Percolator.GovernanceModule.Dsl.sizedQ, Percolator.GovernanceModule.Dsl.voteEscrowWrites, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Input.parseIxOnly, LeanSVM.Input.numAccounts, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left PortEq.run_raw64 ?_
  extract_lets +onlyGivenNames -merge j2
  subst j2
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left (PortEq.run_read (by with_reducible assumption)) ?_
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left PortEq.run_raw64 ?_
  extract_lets +onlyGivenNames -merge j3
  subst j3
  refine PortEq.to_left PortEq.run_pure ?_
  refine PortEq.to_left PortEq.check_prop ?_
  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
  ·
    refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
    refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
    refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
    extract_lets +onlyGivenNames -merge j4
    subst j4
    refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
    refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
    refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
    refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
    refine PortEq.to_left (PortEq.ite_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
    refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkRec, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
    refine PortEq.to_right PortEq.run_assoc ?_
    refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
    ·
      refine PortEq.to_right PortEq.run_assoc ?_
      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
      refine PortEq.to_left PortEq.run_check ?_
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.to_right PortEq.run_check ?_
      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
      ·
        refine PortEq.to_right PortEq.run_assoc ?_
        refine PortEq.both_call_of (fun _ _ _ => ?_)
        refine PortEq.to_left PortEq.run_check ?_
        refine PortEq.to_right PortEq.run_assoc ?_
        refine PortEq.to_right PortEq.run_check ?_
        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
        ·
          refine PortEq.to_right PortEq.run_assoc ?_
          with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
          refine PortEq.to_left PortEq.run_check ?_
          refine PortEq.to_right PortEq.run_assoc ?_
          refine PortEq.to_right PortEq.run_check ?_
          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
          ·
            refine PortEq.to_left (PortEq.run_u32_0 (by decide)) ?_
            refine PortEq.to_left PortEq.run_check ?_
            refine PortEq.to_right PortEq.run_assoc ?_
            refine PortEq.to_right (PortEq.run_u32_0 (by decide)) ?_
            refine PortEq.to_right PortEq.run_check ?_
            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
            ·
              refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
              refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkRec, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
              refine PortEq.to_right PortEq.run_assoc ?_
              refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
              ·
                refine PortEq.to_right PortEq.run_assoc ?_
                with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                refine PortEq.to_left PortEq.run_check ?_
                refine PortEq.to_right PortEq.run_assoc ?_
                refine PortEq.to_right PortEq.run_check ?_
                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                ·
                  refine PortEq.to_right PortEq.run_assoc ?_
                  refine PortEq.both_call_of (fun _ _ _ => ?_)
                  refine PortEq.to_left PortEq.run_check ?_
                  refine PortEq.to_right PortEq.run_assoc ?_
                  refine PortEq.to_right PortEq.run_check ?_
                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                  ·
                    refine PortEq.to_right PortEq.run_assoc ?_
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    refine PortEq.to_left PortEq.run_check ?_
                    refine PortEq.to_right PortEq.run_assoc ?_
                    refine PortEq.to_right PortEq.run_check ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      refine PortEq.to_left (PortEq.run_u32_0 (by decide)) ?_
                      refine PortEq.to_left PortEq.run_check ?_
                      refine PortEq.to_right PortEq.run_assoc ?_
                      refine PortEq.to_right (PortEq.run_u32_0 (by decide)) ?_
                      refine PortEq.to_right PortEq.run_check ?_
                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                      ·
                        refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                        refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                        ·
                          with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                          refine PortEq.to_left PortEq.run_check ?_
                          refine PortEq.to_right PortEq.run_check ?_
                          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                          ·
                            with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                            refine PortEq.to_left PortEq.run_check ?_
                            refine PortEq.to_right PortEq.run_check ?_
                            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                            ·
                              with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                              refine PortEq.to_left PortEq.run_check ?_
                              refine PortEq.to_right PortEq.run_check ?_
                              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                              ·
                                refine Eq.symm ?_
                                extract_lets +onlyGivenNames -merge j5 j6 j7
                                refine Eq.symm ?_
                                subst j5
                                subst j6
                                subst j7
                                refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                                refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkSized, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                refine PortEq.to_right PortEq.run_assoc ?_
                                refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                ·
                                  refine PortEq.to_right PortEq.run_assoc ?_
                                  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                  refine PortEq.to_left PortEq.run_check ?_
                                  refine PortEq.to_right PortEq.run_assoc ?_
                                  refine PortEq.to_right PortEq.run_check ?_
                                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                  ·
                                    refine PortEq.to_right PortEq.run_assoc ?_
                                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                    refine PortEq.to_left PortEq.run_check ?_
                                    refine PortEq.to_right PortEq.run_assoc ?_
                                    refine PortEq.to_right PortEq.run_check ?_
                                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                    ·
                                      refine PortEq.to_right PortEq.run_assoc ?_
                                      refine PortEq.both_call_of (fun _ _ _ => ?_)
                                      refine PortEq.to_left PortEq.run_check ?_
                                      refine PortEq.to_right PortEq.run_assoc ?_
                                      refine PortEq.to_right PortEq.run_check ?_
                                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                      ·
                                        refine PortEq.to_right PortEq.run_assoc ?_
                                        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                        refine PortEq.to_left PortEq.run_check ?_
                                        refine PortEq.to_right PortEq.run_check ?_
                                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                        ·
                                          with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                          refine PortEq.to_left PortEq.run_check ?_
                                          refine PortEq.to_right PortEq.run_check ?_
                                          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                          ·
                                            refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                            refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.require_owner, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                            refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                            refine PortEq.to_right PortEq.run_assoc ?_
                                            with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                            refine PortEq.to_left PortEq.run_check ?_
                                            refine PortEq.to_right PortEq.run_check ?_
                                            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                            ·
                                              refine PortEq.to_left PortEq.run_u64 ?_
                                              refine PortEq.to_left PortEq.run_u64 ?_
                                              refine PortEq.to_left PortEq.run_u64 ?_
                                              refine PortEq.to_left PortEq.run_u64 ?_
                                              refine PortEq.to_left PortEq.run_u64 ?_
                                              refine PortEq.to_left (PortEq.run_u32_0 (by decide)) ?_
                                              refine PortEq.to_left PortEq.run_u64 ?_
                                              refine PortEq.to_left PortEq.run_u8 ?_
                                              refine PortEq.both_call_of (fun _ _ _ => ?_)
                                              with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                              with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                              refine PortEq.to_right PortEq.run_check ?_
                                              refine PortEq.to_right (PortEq.ite_is (by simp -zeta only [Percolator.GovernanceModule.VoteRecord.magicOff, UInt64.add_zero]; rfl)) ?_
                                              refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                              refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.Scalar.require, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                              refine PortEq.to_left PortEq.run_check ?_
                                              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                              ·
                                                extract_lets +onlyGivenNames -merge j8
                                                subst j8
                                                refine Eq.symm ?_
                                                extract_lets +onlyGivenNames -merge j9
                                                refine Eq.symm ?_
                                                subst j9
                                                refine PortEq.to_right PortEq.run_check ?_
                                                refine PortEq.to_right (PortEq.ite_is (by simp -zeta only [Percolator.GovernanceModule.VoteRecord.magicOff, UInt64.add_zero]; rfl)) ?_
                                                refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                refine PortEq.to_left PortEq.run_assoc ?_
                                                refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.Scalar.require, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                refine PortEq.to_left PortEq.run_check ?_
                                                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                ·
                                                  refine PortEq.to_left PortEq.run_assoc ?_
                                                  refine PortEq.to_right PortEq.check_prop ?_
                                                  refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.Scalar.require, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                  refine PortEq.to_left PortEq.check_prop ?_
                                                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                  ·
                                                    refine PortEq.to_left PortEq.run_assoc ?_
                                                    refine PortEq.to_right PortEq.check_prop ?_
                                                    refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.Scalar.require, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                    refine PortEq.to_left PortEq.check_prop ?_
                                                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                    ·
                                                      refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                      extract_lets +onlyGivenNames -merge j10 j11
                                                      subst j10
                                                      subst j11
                                                      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                      refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                      refine PortEq.to_left (PortEq.last_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                      refine PortEq.to_left (PortEq.last_is (by simp -zeta only [LeanSVM.Writes.put, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                      refine PortEq.to_left PortEq.run_last64 ?_
                                                      refine PortEq.to_right (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.GovProposal.set_yesVotes, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                      refine PortEq.to_right PortEq.run_last64 ?_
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
    rfl

/-- `handleAllocVoteRecord` equals its text before the port. -/
theorem handleAllocVoteRecord_eq (input : Ptr) : handleAllocVoteRecord input = (do
    let (payer, voteRec, sysProg, progId, lamports, buf) ← allocVotePrefix input
    allocTail payer voteRec sysProg progId VoteRecord.size lamports buf) := by
  rfl

/-- `handleCloseVoteEscrow` equals its text before the port. -/
theorem handleCloseVoteEscrow_eq (input : Ptr) : handleCloseVoteEscrow input = (do
    let (n, escrow, _, progId) ← parseIxOnly input
    SolanaM.require (n >= 3) Err.notEnoughAccountKeys
    let owner ← AccountView.nextCursor escrow
    let dest ← AccountView.nextCursor owner
    checkRec escrow progId VoteEscrow.size GOV_ESCROW_MAGIC
    AccountView.requireNonDup owner GErr.aliased
    SolanaM.require (← AccountView.isWritable escrow) Err.invalidAccountData
    SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
    let eData := AccountView.dataPtr escrow
    VoteEscrow.require_owner eData (AccountView.keyPtr owner) GErr.notOwner
    let amount ← VoteEscrow.get_amount eData
    let unlockSlot ← VoteEscrow.get_unlockSlot eData
    let nowSlot ← getClockSlot
    SolanaM.require (amount == 0) GErr.insufficient
    SolanaM.require (nowSlot >= unlockSlot) GErr.stillLocked
    VoteEscrow.set_amount eData 0
    VoteEscrow.set_unlockSlot eData 0
    let target ← resolveDrainDest owner dest 1 GErr.aliased
    drainClosedAccount escrow target) := by
  funext s
  change PortEq.At _ s = PortEq.At _ s
  refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.Input.parseIxOnly, LeanSVM.Input.numAccounts, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.to_right PortEq.run_raw64 ?_
  refine Eq.symm ?_
  extract_lets +onlyGivenNames -merge j0
  refine Eq.symm ?_
  subst j0
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.right_read PortEq.reads_skip (fun _ _ => ?_)
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.to_right PortEq.run_raw64 ?_
  refine Eq.symm ?_
  extract_lets +onlyGivenNames -merge j1
  refine Eq.symm ?_
  subst j1
  refine PortEq.to_right PortEq.run_pure ?_
  refine PortEq.to_right (PortEq.last_is (by simp -zeta only; rfl)) ?_
  refine PortEq.to_right PortEq.check_prop ?_
  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.handleCloseVoteEscrow, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.escrowCloseCursor, Percolator.GovernanceModule.Dsl.recQ, Percolator.GovernanceModule.Dsl.escrowCloseWrites, Percolator.GovernanceModule.Dsl.escrowCloseQ, Percolator.GovernanceModule.Dsl.escrowCloseComputeS, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Input.parseIxOnly, LeanSVM.Input.numAccounts, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left PortEq.run_raw64 ?_
  extract_lets +onlyGivenNames -merge j2
  subst j2
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left (PortEq.run_read (by with_reducible assumption)) ?_
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left PortEq.run_raw64 ?_
  extract_lets +onlyGivenNames -merge j3
  subst j3
  refine PortEq.to_left PortEq.run_pure ?_
  refine PortEq.to_left PortEq.check_prop ?_
  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
  ·
    refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
    refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
    extract_lets +onlyGivenNames -merge j4
    subst j4
    refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
    refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
    refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
    refine PortEq.to_left (PortEq.ite_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
    refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkRec, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
    refine PortEq.to_right PortEq.run_assoc ?_
    refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
    ·
      refine PortEq.to_right PortEq.run_assoc ?_
      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
      refine PortEq.to_left PortEq.run_check ?_
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.to_right PortEq.run_check ?_
      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
      ·
        refine PortEq.to_right PortEq.run_assoc ?_
        refine PortEq.both_call_of (fun _ _ _ => ?_)
        refine PortEq.to_left PortEq.run_check ?_
        refine PortEq.to_right PortEq.run_assoc ?_
        refine PortEq.to_right PortEq.run_check ?_
        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
        ·
          refine PortEq.to_right PortEq.run_assoc ?_
          with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
          refine PortEq.to_left PortEq.run_check ?_
          refine PortEq.to_right PortEq.run_assoc ?_
          refine PortEq.to_right PortEq.run_check ?_
          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
          ·
            refine PortEq.to_left (PortEq.run_u32_0 (by decide)) ?_
            refine PortEq.to_left PortEq.run_check ?_
            refine PortEq.to_right PortEq.run_assoc ?_
            refine PortEq.to_right (PortEq.run_u32_0 (by decide)) ?_
            refine PortEq.to_right PortEq.run_check ?_
            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
            ·
              refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
              refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
              ·
                with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                refine PortEq.to_left PortEq.run_check ?_
                refine PortEq.to_right PortEq.run_check ?_
                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                ·
                  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                  refine PortEq.to_left PortEq.run_check ?_
                  refine PortEq.to_right PortEq.run_check ?_
                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                  ·
                    refine Eq.symm ?_
                    extract_lets +onlyGivenNames -merge j5
                    refine Eq.symm ?_
                    subst j5
                    refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                    refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.pubkeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                    refine PortEq.to_left PortEq.run_assoc ?_
                    refine PortEq.to_left PortEq.run_raw64 ?_
                    refine PortEq.to_left PortEq.run_assoc ?_
                    refine PortEq.to_left PortEq.run_raw64 ?_
                    refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.require_owner, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                    refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                    refine PortEq.to_right PortEq.run_assoc ?_
                    refine PortEq.both_call_of (fun _ _ _ => ?_)
                    refine PortEq.to_left PortEq.run_check ?_
                    refine PortEq.to_right PortEq.run_check ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      refine PortEq.to_left PortEq.run_u64 ?_
                      refine PortEq.to_left PortEq.run_u64 ?_
                      refine PortEq.both_call_of (fun _ _ _ => ?_)
                      refine PortEq.to_right PortEq.run_check ?_
                      refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                      refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.Scalar.require, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                      refine PortEq.to_left PortEq.run_check ?_
                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                      ·
                        refine PortEq.to_right PortEq.check_prop ?_
                        refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                        refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.Scalar.require, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                        refine PortEq.to_left PortEq.check_prop ?_
                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                        ·
                          refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                          refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Writes.put, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                          refine PortEq.to_left PortEq.run_assoc ?_
                          refine PortEq.to_left PortEq.run_put64 ?_
                          refine PortEq.to_left PortEq.run_put64 ?_
                          refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.set_amount, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                          refine PortEq.to_right PortEq.run_put64 ?_
                          refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.set_unlockSlot, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                          refine PortEq.to_right PortEq.run_put64 ?_
                          with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                          with_reducible rfl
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

/-- `handleCloseVoteRecord` equals its text before the port. -/
theorem handleCloseVoteRecord_eq (input : Ptr) : handleCloseVoteRecord input = (do
    let (n, voteRec, _, progId) ← parseIxOnly input
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    let prop ← AccountView.nextCursor voteRec
    let voter ← AccountView.nextCursor prop
    let dest ← AccountView.nextCursor voter
    checkRec voteRec progId VoteRecord.size GOV_VOTE_MAGIC
    checkPdaKey voteRec progId TAG_GOV_VOTE (AccountView.keyPtr prop) (AccountView.keyPtr voter) 32
    AccountView.requireNonDup prop GErr.aliased
    AccountView.requireNonDup voter GErr.aliased
    SolanaM.require (← AccountView.isWritable voteRec) Err.invalidAccountData
    SolanaM.require (← AccountView.isSigner voter) Err.missingRequiredSignature
    let vData := AccountView.dataPtr voteRec
    let pData := AccountView.dataPtr prop
    let propOwnerMatches ← pubkeyEq (AccountView.ownerPtr prop) progId
    let propLen ← AccountView.dataLen prop
    let propMagic ← if propLen == GovProposal.size then loadU32 pData 0 else pure 0
    let propLive := propOwnerMatches && propLen == GovProposal.size && propMagic == GOV_PROP_MAGIC
    let propGc := !propOwnerMatches
    let propClosed :=
      (propOwnerMatches && propLen == GovProposal.size && propMagic == DEAD_MAGIC) || propGc
    let voteVoterMatches ← pubkeyEq (vData + VoteRecord.voterOff) (AccountView.keyPtr voter)
    SolanaM.require voteVoterMatches GErr.notOwner
    if propLive then
      let voteRealmMatches ← pubkeyEq (vData + VoteRecord.realmOff) (pData + GovProposal.realmOff)
      let proposalId ← GovProposal.get_proposalId pData
      let voteProposalId ← VoteRecord.get_proposalId vData
      let endSlot ← GovProposal.get_votingEndSlot pData
      let nowSlot ← getClockSlot
      let sameProp := voteRealmMatches && voteProposalId == proposalId
      SolanaM.require (!sameProp || nowSlot >= endSlot) GErr.badParams
    else
      SolanaM.require propClosed GErr.badParams
    VoteRecord.set_voted vData 0
    let target ← resolveDrainDest voter dest 2 GErr.aliased
    drainClosedAccount voteRec target) := by
  funext s
  change PortEq.At _ s = PortEq.At _ s
  refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.Input.parseIxOnly, LeanSVM.Input.numAccounts, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.to_right PortEq.run_raw64 ?_
  refine Eq.symm ?_
  extract_lets +onlyGivenNames -merge j0
  refine Eq.symm ?_
  subst j0
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.right_read PortEq.reads_skip (fun _ _ => ?_)
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.to_right PortEq.run_raw64 ?_
  refine Eq.symm ?_
  extract_lets +onlyGivenNames -merge j1
  refine Eq.symm ?_
  subst j1
  refine PortEq.to_right PortEq.run_pure ?_
  refine PortEq.to_right (PortEq.last_is (by simp -zeta only; rfl)) ?_
  refine PortEq.to_right PortEq.check_prop ?_
  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.handleCloseVoteRecord, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.recQ, Percolator.GovernanceModule.Dsl.recordCloseLiveS, Percolator.GovernanceModule.Dsl.recordCloseDeadS, Percolator.GovernanceModule.Dsl.propStateQ, Percolator.GovernanceModule.Dsl.recordSignerQ, Percolator.GovernanceModule.Dsl.liveVoteQ, Percolator.GovernanceModule.Dsl.recordCloseCursor, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Input.parseIxOnly, LeanSVM.Input.numAccounts, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left PortEq.run_raw64 ?_
  extract_lets +onlyGivenNames -merge j2
  subst j2
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left (PortEq.run_read (by with_reducible assumption)) ?_
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left PortEq.run_raw64 ?_
  extract_lets +onlyGivenNames -merge j3
  subst j3
  refine PortEq.to_left PortEq.run_pure ?_
  refine PortEq.to_left PortEq.check_prop ?_
  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
  ·
    refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
    refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
    refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
    extract_lets +onlyGivenNames -merge j4
    subst j4
    refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
    refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
    refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
    refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
    refine PortEq.to_left (PortEq.ite_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
    refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkRec, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
    refine PortEq.to_right PortEq.run_assoc ?_
    refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
    ·
      refine PortEq.to_right PortEq.run_assoc ?_
      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
      refine PortEq.to_left PortEq.run_check ?_
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.to_right PortEq.run_check ?_
      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
      ·
        refine PortEq.to_right PortEq.run_assoc ?_
        refine PortEq.both_call_of (fun _ _ _ => ?_)
        refine PortEq.to_left PortEq.run_check ?_
        refine PortEq.to_right PortEq.run_assoc ?_
        refine PortEq.to_right PortEq.run_check ?_
        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
        ·
          refine PortEq.to_right PortEq.run_assoc ?_
          with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
          refine PortEq.to_left PortEq.run_check ?_
          refine PortEq.to_right PortEq.run_assoc ?_
          refine PortEq.to_right PortEq.run_check ?_
          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
          ·
            refine PortEq.to_left (PortEq.run_u32_0 (by decide)) ?_
            refine PortEq.to_left PortEq.run_check ?_
            refine PortEq.to_right PortEq.run_assoc ?_
            refine PortEq.to_right (PortEq.run_u32_0 (by decide)) ?_
            refine PortEq.to_right PortEq.run_check ?_
            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
            ·
              with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
              refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
              refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
              ·
                refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                ·
                  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                  refine PortEq.to_left PortEq.run_check ?_
                  refine PortEq.to_right PortEq.run_check ?_
                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                  ·
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    refine PortEq.to_left PortEq.run_check ?_
                    refine PortEq.to_right PortEq.run_check ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      refine Eq.symm ?_
                      extract_lets +onlyGivenNames -merge j5 j6
                      refine Eq.symm ?_
                      subst j5
                      subst j6
                      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                      refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                      refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.branch, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                      refine Eq.symm ?_
                      extract_lets +onlyGivenNames -merge j7
                      refine Eq.symm ?_
                      subst j7
                      refine Eq.symm ?_
                      extract_lets +onlyGivenNames -merge j8
                      refine Eq.symm ?_
                      subst j8
                      refine Eq.symm ?_
                      extract_lets +onlyGivenNames -merge j9
                      refine Eq.symm ?_
                      refine PortEq.via_left (k := j9) (fun _ _ => ?_) ?_
                      ·
                        simp -zeta only [j9]
                        extract_lets +onlyGivenNames -merge j10 j11 j12
                        subst j10
                        subst j11
                        subst j12
                        refine Eq.symm ?_
                        extract_lets +onlyGivenNames -merge j13 j14
                        refine Eq.symm ?_
                        subst j13
                        subst j14
                        refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                        refine PortEq.to_left PortEq.run_assoc ?_
                        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                        refine PortEq.to_left PortEq.run_assoc ?_
                        refine PortEq.to_left PortEq.run_check ?_
                        refine PortEq.to_right PortEq.run_check ?_
                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                        ·
                          refine PortEq.to_left PortEq.run_pure ?_
                          refine PortEq.to_right PortEq.run_ite ?_
                          extract_lets +onlyGivenNames -merge j15
                          subst j15
                          refine PortEq.to_left PortEq.run_ite ?_
                          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                          ·
                            with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                            refine PortEq.to_left PortEq.run_u64 ?_
                            refine PortEq.to_left PortEq.run_u64 ?_
                            refine PortEq.to_left PortEq.run_u64 ?_
                            refine PortEq.both_call_of (fun _ _ _ => ?_)
                            refine Eq.symm ?_
                            extract_lets +onlyGivenNames -merge j16
                            refine Eq.symm ?_
                            subst j16
                            refine PortEq.to_right PortEq.run_check ?_
                            refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.Scalar.require, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                            refine PortEq.to_left PortEq.run_check ?_
                            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                            ·
                              with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                              rfl
                            ·
                              rfl
                          ·
                            refine PortEq.to_right PortEq.run_check ?_
                            refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                            refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.Scalar.require, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                            refine PortEq.to_left PortEq.run_check ?_
                            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                            ·
                              with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                              rfl
                            ·
                              rfl
                        ·
                          rfl
                      clear_value j9
                      refine PortEq.to_right PortEq.run_ite ?_
                      refine PortEq.left_ite_call (fun _ => ?_) (fun _ => ?_)
                      ·
                        refine PortEq.to_left (PortEq.run_u32_0 (by decide)) ?_
                        refine PortEq.to_right (PortEq.if_yes (by assumption)) ?_
                        refine PortEq.to_right (PortEq.run_u32_0 (by decide)) ?_
                        rfl
                      ·
                        refine PortEq.to_left PortEq.run_pure ?_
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

/-- `handleCloseProposal` equals its text before the port. -/
theorem handleCloseProposal_eq (input : Ptr) : handleCloseProposal input = (do
    let (n, prop, _, progId) ← parseIxOnly input
    SolanaM.require (n >= 3) Err.notEnoughAccountKeys
    let realm ← AccountView.nextCursor prop
    let dest ← AccountView.nextCursor realm
    checkRec prop progId GovProposal.size GOV_PROP_MAGIC
    checkRec realm progId GovRealm.size GOV_REALM_MAGIC
    SolanaM.require (← AccountView.isWritable prop) Err.invalidAccountData
    let pData := AccountView.dataPtr prop
    let rData := AccountView.dataPtr realm
    GovProposal.require_realm pData (AccountView.keyPtr realm) GErr.realmMismatch
    let passed ← GovProposal.get_passed pData
    let actionKind ← GovProposal.get_actionKind pData
    let endSlot ← GovProposal.get_votingEndSlot pData
    let period ← GovRealm.get_votingPeriodSlots rData
    let nowSlot ← getClockSlot
    let finalSlot ← finalizeEndSlot endSlot period
    SolanaM.require (passed == 0 || actionKind == 3) GErr.alreadyPassed
    SolanaM.require (nowSlot >= finalSlot) GErr.badParams
    drainClosedAccount prop dest) := by
  funext s
  change PortEq.At _ s = PortEq.At _ s
  refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.Input.parseIxOnly, LeanSVM.Input.numAccounts, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.to_right PortEq.run_raw64 ?_
  refine Eq.symm ?_
  extract_lets +onlyGivenNames -merge j0
  refine Eq.symm ?_
  subst j0
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.right_read PortEq.reads_skip (fun _ _ => ?_)
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.to_right PortEq.run_raw64 ?_
  refine Eq.symm ?_
  extract_lets +onlyGivenNames -merge j1
  refine Eq.symm ?_
  subst j1
  refine PortEq.to_right PortEq.run_pure ?_
  refine PortEq.to_right (PortEq.last_is (by simp -zeta only; rfl)) ?_
  refine PortEq.to_right PortEq.check_prop ?_
  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.handleCloseProposal, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.recQ, Percolator.GovernanceModule.Dsl.propCloseCursor, Percolator.GovernanceModule.Dsl.propCloseComputeS, Percolator.GovernanceModule.Dsl.propCloseQ, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Input.parseIxOnly, LeanSVM.Input.numAccounts, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left PortEq.run_raw64 ?_
  extract_lets +onlyGivenNames -merge j2
  subst j2
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left (PortEq.run_read (by with_reducible assumption)) ?_
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left PortEq.run_raw64 ?_
  extract_lets +onlyGivenNames -merge j3
  subst j3
  refine PortEq.to_left PortEq.run_pure ?_
  refine PortEq.to_left PortEq.check_prop ?_
  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
  ·
    refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
    refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
    extract_lets +onlyGivenNames -merge j4
    subst j4
    refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
    refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
    refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
    refine PortEq.to_left (PortEq.ite_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
    refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkRec, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
    refine PortEq.to_right PortEq.run_assoc ?_
    refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
    ·
      refine PortEq.to_right PortEq.run_assoc ?_
      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
      refine PortEq.to_left PortEq.run_check ?_
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.to_right PortEq.run_check ?_
      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
      ·
        refine PortEq.to_right PortEq.run_assoc ?_
        refine PortEq.both_call_of (fun _ _ _ => ?_)
        refine PortEq.to_left PortEq.run_check ?_
        refine PortEq.to_right PortEq.run_assoc ?_
        refine PortEq.to_right PortEq.run_check ?_
        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
        ·
          refine PortEq.to_right PortEq.run_assoc ?_
          with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
          refine PortEq.to_left PortEq.run_check ?_
          refine PortEq.to_right PortEq.run_assoc ?_
          refine PortEq.to_right PortEq.run_check ?_
          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
          ·
            refine PortEq.to_left (PortEq.run_u32_0 (by decide)) ?_
            refine PortEq.to_left PortEq.run_check ?_
            refine PortEq.to_right PortEq.run_assoc ?_
            refine PortEq.to_right (PortEq.run_u32_0 (by decide)) ?_
            refine PortEq.to_right PortEq.run_check ?_
            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
            ·
              refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
              refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkRec, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
              refine PortEq.to_right PortEq.run_assoc ?_
              refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
              ·
                refine PortEq.to_right PortEq.run_assoc ?_
                with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                refine PortEq.to_left PortEq.run_check ?_
                refine PortEq.to_right PortEq.run_assoc ?_
                refine PortEq.to_right PortEq.run_check ?_
                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                ·
                  refine PortEq.to_right PortEq.run_assoc ?_
                  refine PortEq.both_call_of (fun _ _ _ => ?_)
                  refine PortEq.to_left PortEq.run_check ?_
                  refine PortEq.to_right PortEq.run_assoc ?_
                  refine PortEq.to_right PortEq.run_check ?_
                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                  ·
                    refine PortEq.to_right PortEq.run_assoc ?_
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    refine PortEq.to_left PortEq.run_check ?_
                    refine PortEq.to_right PortEq.run_assoc ?_
                    refine PortEq.to_right PortEq.run_check ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      refine PortEq.to_left (PortEq.run_u32_0 (by decide)) ?_
                      refine PortEq.to_left PortEq.run_check ?_
                      refine PortEq.to_right PortEq.run_assoc ?_
                      refine PortEq.to_right (PortEq.run_u32_0 (by decide)) ?_
                      refine PortEq.to_right PortEq.run_check ?_
                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                      ·
                        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                        refine PortEq.to_left PortEq.run_check ?_
                        refine PortEq.to_right PortEq.run_check ?_
                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                        ·
                          refine Eq.symm ?_
                          extract_lets +onlyGivenNames -merge j5 j6
                          refine Eq.symm ?_
                          subst j5
                          subst j6
                          refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                          refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.pubkeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                          refine PortEq.to_left PortEq.run_assoc ?_
                          refine PortEq.to_left PortEq.run_raw64 ?_
                          refine PortEq.to_left PortEq.run_assoc ?_
                          refine PortEq.to_left PortEq.run_raw64 ?_
                          refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.GovProposal.require_realm, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                          refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                          refine PortEq.to_right PortEq.run_assoc ?_
                          refine PortEq.both_call_of (fun _ _ _ => ?_)
                          refine PortEq.to_left PortEq.run_check ?_
                          refine PortEq.to_right PortEq.run_check ?_
                          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                          ·
                            refine PortEq.to_left PortEq.run_u8 ?_
                            refine PortEq.to_left PortEq.run_u8 ?_
                            refine PortEq.to_left PortEq.run_u64 ?_
                            refine PortEq.to_left PortEq.run_u64 ?_
                            refine PortEq.both_call_of (fun _ _ _ => ?_)
                            refine PortEq.both_call_of (fun _ _ _ => ?_)
                            refine PortEq.to_right PortEq.run_check ?_
                            refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                            refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.Scalar.require, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                            refine PortEq.to_left PortEq.run_check ?_
                            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                            ·
                              refine PortEq.to_right PortEq.check_prop ?_
                              refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.Scalar.require, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                              refine PortEq.to_left PortEq.check_prop ?_
                              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                              ·
                                with_reducible rfl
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
        rfl
    ·
      rfl
  ·
    rfl

end Percolator.GovernanceModule

namespace Percolator.GovernanceModule
open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Verify
open LeanSVM.Verify.DslGenericEntry
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
/-- `lockPrefix` equals its text before the port. -/
theorem lockPrefix_eq (input : Ptr) : lockPrefix input = ((do
    let (n, realm, ix, progId) ← parseIxOnly input
    SolanaM.require (n >= 7 && ix.len >= 9) Err.invalidInstructionData
    let escrow ← AccountView.nextCursor realm
    let voter ← AccountView.nextCursor escrow
    let voterTok ← AccountView.nextCursor voter
    let mint ← AccountView.nextCursor voterTok
    let vault ← AccountView.nextCursor mint
    let tokProg ← AccountView.nextCursor vault
    checkRec realm progId GovRealm.size GOV_REALM_MAGIC
    checkSized escrow progId VoteEscrow.size
    AccountView.requireNonDup voter GErr.aliased
    AccountView.requireNonDup voterTok GErr.aliased
    AccountView.requireNonDup tokProg GErr.aliased
    SolanaM.require (← AccountView.isSigner voter) Err.missingRequiredSignature
    checkTokenProg tokProg
    checkSplMint mint tokProg
    GovRealm.require_mint (AccountView.dataPtr realm) (AccountView.keyPtr mint) GErr.mintMismatch
    GovRealm.require_escrowVault (AccountView.dataPtr realm) (AccountView.keyPtr vault) GErr.vaultMismatch
    let amount ← loadU64 ix.ptr 1
    SolanaM.require (amount > 0) GErr.badParams
    let decimals ← loadU8 (AccountView.dataPtr mint) 44
    let eData := AccountView.dataPtr escrow
    let magic ← VoteEscrow.get_magic eData
    let held ← VoteEscrow.get_amount eData
    let sameRealm ← VoteEscrow.eq_realm eData (AccountView.keyPtr realm)
    let sameOwner ← VoteEscrow.eq_owner eData (AccountView.keyPtr voter)
    SolanaM.require (magic == 0 || magic == GOV_ESCROW_MAGIC) GErr.badMagic
    if magic == 0 then
      SolanaM.require (← AccountView.isSigner escrow) Err.missingRequiredSignature
    SolanaM.require (magic == 0 || sameRealm) GErr.realmMismatch
    SolanaM.require (magic == 0 || sameOwner) GErr.notOwner
    let total ← checkedAdd64 (if magic == 0 then 0 else held) amount
    let buf ← derivePda TAG_GOV_ESCROW (AccountView.keyPtr realm) (AccountView.keyPtr realm) 0 progId
    checkSplAccount vault tokProg (AccountView.keyPtr mint) (buf + 72)
    if magic == 0 then
      VoteEscrow.set_magic eData GOV_ESCROW_MAGIC
      VoteEscrow.copy_realm eData (AccountView.keyPtr realm)
      VoteEscrow.copy_owner eData (AccountView.keyPtr voter)
      VoteEscrow.set_unlockSlot eData 0
    VoteEscrow.set_amount eData total
    return (tokProg, voterTok, mint, vault, voter, amount, decimals)) : SolanaM (AccountView × AccountView × AccountView × AccountView × AccountView × UInt64 × UInt8)) := by
  funext s
  change PortEq.At _ s = PortEq.At _ s
  refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.Input.parseIxOnly, LeanSVM.Input.numAccounts, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.to_right PortEq.run_raw64 ?_
  refine Eq.symm ?_
  extract_lets +onlyGivenNames -merge j0
  refine Eq.symm ?_
  subst j0
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.right_read PortEq.reads_skip (fun _ _ => ?_)
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.to_right PortEq.run_raw64 ?_
  refine Eq.symm ?_
  extract_lets +onlyGivenNames -merge j1
  refine Eq.symm ?_
  subst j1
  refine PortEq.to_right PortEq.run_pure ?_
  refine PortEq.to_right (PortEq.last_is (by simp -zeta only; rfl)) ?_
  refine PortEq.to_right PortEq.check_and ?_
  refine PortEq.to_right PortEq.check_prop ?_
  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.lockPrefix, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.userSplAccountQ, Percolator.GovernanceModule.Dsl.recQ, Percolator.GovernanceModule.Dsl.lockCursor, Percolator.GovernanceModule.Dsl.lockArgsQ, Percolator.GovernanceModule.Dsl.lockVoterQ, Percolator.GovernanceModule.Dsl.lockFreshEscrowWrites, Percolator.GovernanceModule.Dsl.splVaultNoAuthQ, Percolator.GovernanceModule.Dsl.sizedQ, Percolator.GovernanceModule.Dsl.lockExistingEscrowWrites, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.addQ, Percolator.GovernanceModule.Dsl.splMintQ, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Input.parseIxOnly, LeanSVM.Input.numAccounts, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left PortEq.run_raw64 ?_
  extract_lets +onlyGivenNames -merge j2
  subst j2
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left (PortEq.run_read (by with_reducible assumption)) ?_
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left PortEq.run_raw64 ?_
  extract_lets +onlyGivenNames -merge j3
  subst j3
  refine PortEq.to_left PortEq.run_pure ?_
  refine PortEq.to_left PortEq.check_and ?_
  refine PortEq.to_left PortEq.check_prop ?_
  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
  ·
    refine PortEq.to_left PortEq.check_prop ?_
    refine PortEq.to_right PortEq.check_prop ?_
    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
    ·
      refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
      refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
      refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
      refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
      refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
      refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
      extract_lets +onlyGivenNames -merge j4
      subst j4
      refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
      refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
      refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
      refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
      refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
      refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
      refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
      refine PortEq.to_left (PortEq.ite_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
      refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkRec, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
      ·
        refine PortEq.to_right PortEq.run_assoc ?_
        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
        refine PortEq.to_left PortEq.run_check ?_
        refine PortEq.to_right PortEq.run_assoc ?_
        refine PortEq.to_right PortEq.run_check ?_
        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
        ·
          refine PortEq.to_right PortEq.run_assoc ?_
          refine PortEq.both_call_of (fun _ _ _ => ?_)
          refine PortEq.to_left PortEq.run_check ?_
          refine PortEq.to_right PortEq.run_assoc ?_
          refine PortEq.to_right PortEq.run_check ?_
          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
          ·
            refine PortEq.to_right PortEq.run_assoc ?_
            with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
            refine PortEq.to_left PortEq.run_check ?_
            refine PortEq.to_right PortEq.run_assoc ?_
            refine PortEq.to_right PortEq.run_check ?_
            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
            ·
              refine PortEq.to_left (PortEq.run_u32_0 (by decide)) ?_
              refine PortEq.to_left PortEq.run_check ?_
              refine PortEq.to_right PortEq.run_assoc ?_
              refine PortEq.to_right (PortEq.run_u32_0 (by decide)) ?_
              refine PortEq.to_right PortEq.run_check ?_
              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
              ·
                refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkSized, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                refine PortEq.to_right PortEq.run_assoc ?_
                refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                ·
                  refine PortEq.to_right PortEq.run_assoc ?_
                  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                  refine PortEq.to_left PortEq.run_check ?_
                  refine PortEq.to_right PortEq.run_assoc ?_
                  refine PortEq.to_right PortEq.run_check ?_
                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                  ·
                    refine PortEq.to_right PortEq.run_assoc ?_
                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                    refine PortEq.to_left PortEq.run_check ?_
                    refine PortEq.to_right PortEq.run_assoc ?_
                    refine PortEq.to_right PortEq.run_check ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      refine PortEq.to_right PortEq.run_assoc ?_
                      refine PortEq.both_call_of (fun _ _ _ => ?_)
                      refine PortEq.to_left PortEq.run_check ?_
                      refine PortEq.to_right PortEq.run_assoc ?_
                      refine PortEq.to_right PortEq.run_check ?_
                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                      ·
                        refine PortEq.to_right PortEq.run_assoc ?_
                        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                        refine PortEq.to_left PortEq.run_check ?_
                        refine PortEq.to_right PortEq.run_check ?_
                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                        ·
                          refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                          refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                          ·
                            refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                            refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                            ·
                              refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                              refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                              ·
                                with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                refine PortEq.to_left PortEq.run_check ?_
                                refine PortEq.to_right PortEq.run_check ?_
                                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                ·
                                  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                  refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                                  refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkSplMint, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                  refine PortEq.to_right PortEq.run_assoc ?_
                                  refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                  ·
                                    refine PortEq.to_right PortEq.run_assoc ?_
                                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                    refine PortEq.to_left PortEq.run_check ?_
                                    refine PortEq.to_right PortEq.run_assoc ?_
                                    refine PortEq.to_right PortEq.run_check ?_
                                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                    ·
                                      refine PortEq.to_right PortEq.run_assoc ?_
                                      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                      refine PortEq.to_left PortEq.run_check ?_
                                      refine PortEq.to_right PortEq.run_assoc ?_
                                      refine PortEq.to_right PortEq.run_check ?_
                                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                      ·
                                        refine PortEq.to_left PortEq.run_u8 ?_
                                        refine PortEq.to_left PortEq.run_check ?_
                                        refine PortEq.to_right PortEq.run_assoc ?_
                                        refine PortEq.to_right PortEq.run_u8 ?_
                                        refine PortEq.to_right PortEq.run_assoc ?_
                                        refine PortEq.to_right PortEq.run_check ?_
                                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                        ·
                                          refine PortEq.to_left PortEq.run_u32 ?_
                                          refine PortEq.to_left PortEq.run_check ?_
                                          refine PortEq.to_right PortEq.run_assoc ?_
                                          refine PortEq.to_right PortEq.run_u32 ?_
                                          refine PortEq.to_right PortEq.run_check ?_
                                          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                          ·
                                            refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                            refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.pubkeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                            refine PortEq.to_left PortEq.run_assoc ?_
                                            refine PortEq.to_left PortEq.run_raw64 ?_
                                            refine PortEq.to_left PortEq.run_assoc ?_
                                            refine PortEq.to_left PortEq.run_raw64 ?_
                                            refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.GovRealm.require_mint, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                            refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                            refine PortEq.to_right PortEq.run_assoc ?_
                                            refine PortEq.both_call_of (fun _ _ _ => ?_)
                                            refine PortEq.to_left PortEq.run_check ?_
                                            refine PortEq.to_right PortEq.run_check ?_
                                            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                            ·
                                              refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                              refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.pubkeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                              refine PortEq.to_left PortEq.run_assoc ?_
                                              refine PortEq.to_left PortEq.run_raw64 ?_
                                              refine PortEq.to_left PortEq.run_assoc ?_
                                              refine PortEq.to_left PortEq.run_raw64 ?_
                                              refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.GovRealm.require_escrowVault, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                              refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                              refine PortEq.to_right PortEq.run_assoc ?_
                                              refine PortEq.both_call_of (fun _ _ _ => ?_)
                                              refine PortEq.to_left PortEq.run_check ?_
                                              refine PortEq.to_right PortEq.run_check ?_
                                              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                              ·
                                                refine PortEq.to_right PortEq.run_u64 ?_
                                                refine PortEq.to_right PortEq.check_prop ?_
                                                refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.arg, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                refine PortEq.to_left PortEq.run_u64 ?_
                                                refine PortEq.to_left PortEq.check_prop ?_
                                                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                ·
                                                  refine PortEq.to_left PortEq.run_u8 ?_
                                                  refine PortEq.to_left (PortEq.run_u32_0 (by decide)) ?_
                                                  refine PortEq.to_left PortEq.run_u64 ?_
                                                  refine PortEq.to_right PortEq.run_u8 ?_
                                                  refine Eq.symm ?_
                                                  extract_lets +onlyGivenNames -merge j5
                                                  refine Eq.symm ?_
                                                  subst j5
                                                  refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                  refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                  refine PortEq.to_left PortEq.run_check ?_
                                                  refine PortEq.to_right PortEq.run_check ?_
                                                  refine PortEq.to_right (PortEq.ite_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.magicOff, UInt64.add_zero]; rfl)) ?_
                                                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                  ·
                                                    refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                    refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.branch, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                    refine Eq.symm ?_
                                                    extract_lets +onlyGivenNames -merge j6
                                                    refine Eq.symm ?_
                                                    refine PortEq.via_left (k := j6) (fun _ _ => ?_) ?_
                                                    ·
                                                      simp -zeta only [j6]
                                                      refine PortEq.to_left PortEq.run_check ?_
                                                      refine PortEq.to_right PortEq.run_check ?_
                                                      refine PortEq.to_right (PortEq.ite_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.magicOff, UInt64.add_zero]; rfl)) ?_
                                                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                      ·
                                                        refine PortEq.to_left PortEq.run_check ?_
                                                        refine PortEq.to_right PortEq.run_check ?_
                                                        refine PortEq.to_right (PortEq.ite_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.magicOff, UInt64.add_zero]; rfl)) ?_
                                                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                        ·
                                                          refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.checkedAdd64, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                          extract_lets +onlyGivenNames -merge j7
                                                          subst j7
                                                          refine PortEq.to_left PortEq.run_assoc ?_
                                                          refine PortEq.to_left PortEq.check_prop ?_
                                                          refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.checkedAdd64, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                          refine Eq.symm ?_
                                                          extract_lets +onlyGivenNames -merge j8
                                                          refine Eq.symm ?_
                                                          subst j8
                                                          refine PortEq.to_right PortEq.run_assoc ?_
                                                          refine PortEq.to_right PortEq.check_prop ?_
                                                          refine PortEq.to_right (PortEq.ite_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.magicOff, UInt64.add_zero]; rfl)) ?_
                                                          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                          ·
                                                            refine PortEq.to_left PortEq.run_pure ?_
                                                            extract_lets +onlyGivenNames -merge j9
                                                            subst j9
                                                            refine PortEq.to_right PortEq.run_pure ?_
                                                            with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                            refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                                                            refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkSplAccount, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                            refine PortEq.to_right PortEq.run_assoc ?_
                                                            refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkUserSplAccount, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                            refine PortEq.to_right PortEq.run_assoc ?_
                                                            refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                                                            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                            ·
                                                              refine PortEq.to_right PortEq.run_assoc ?_
                                                              with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                              refine PortEq.to_left PortEq.run_check ?_
                                                              refine PortEq.to_right PortEq.run_assoc ?_
                                                              refine PortEq.to_right PortEq.run_check ?_
                                                              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                              ·
                                                                refine PortEq.to_right PortEq.run_assoc ?_
                                                                with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                                refine PortEq.to_left PortEq.run_check ?_
                                                                refine PortEq.to_right PortEq.run_assoc ?_
                                                                refine PortEq.to_right PortEq.run_check ?_
                                                                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                                ·
                                                                  refine Eq.symm ?_
                                                                  extract_lets +onlyGivenNames -merge j10
                                                                  refine Eq.symm ?_
                                                                  subst j10
                                                                  refine PortEq.to_left (PortEq.head_is (by simp -zeta only [UInt64.add_zero]; rfl)) ?_
                                                                  refine PortEq.to_right PortEq.run_assoc ?_
                                                                  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                                  refine PortEq.to_left PortEq.run_check ?_
                                                                  refine PortEq.to_right PortEq.run_assoc ?_
                                                                  refine PortEq.to_right PortEq.run_check ?_
                                                                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                                  ·
                                                                    refine PortEq.to_left PortEq.run_u8 ?_
                                                                    refine PortEq.to_left PortEq.run_check ?_
                                                                    refine PortEq.to_right PortEq.run_assoc ?_
                                                                    refine PortEq.to_right PortEq.run_u8 ?_
                                                                    refine PortEq.to_right PortEq.run_check ?_
                                                                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                                    ·
                                                                      refine Eq.symm ?_
                                                                      extract_lets +onlyGivenNames -merge j11
                                                                      refine Eq.symm ?_
                                                                      subst j11
                                                                      refine PortEq.to_right PortEq.run_assoc ?_
                                                                      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                                      refine PortEq.to_left PortEq.run_check ?_
                                                                      refine PortEq.to_right PortEq.run_assoc ?_
                                                                      refine PortEq.to_right PortEq.run_check ?_
                                                                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                                      ·
                                                                        refine PortEq.to_left PortEq.run_u32 ?_
                                                                        refine PortEq.to_left PortEq.run_check ?_
                                                                        refine PortEq.to_right PortEq.run_assoc ?_
                                                                        refine PortEq.to_right PortEq.run_u32 ?_
                                                                        refine PortEq.to_right PortEq.run_assoc ?_
                                                                        refine PortEq.to_right PortEq.run_check ?_
                                                                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                                        ·
                                                                          refine PortEq.to_left PortEq.run_u32 ?_
                                                                          refine PortEq.to_left PortEq.run_check ?_
                                                                          refine PortEq.to_right PortEq.run_assoc ?_
                                                                          refine PortEq.to_right PortEq.run_u32 ?_
                                                                          refine PortEq.to_right PortEq.run_check ?_
                                                                          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                                          ·
                                                                            extract_lets +onlyGivenNames -merge j12
                                                                            refine Eq.symm ?_
                                                                            extract_lets +onlyGivenNames -merge j13
                                                                            refine Eq.symm ?_
                                                                            subst j12
                                                                            subst j13
                                                                            refine PortEq.to_left PortEq.run_ite ?_
                                                                            refine PortEq.to_right (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.magicOff, UInt64.add_zero]; rfl)) ?_
                                                                            refine PortEq.to_right PortEq.run_ite ?_
                                                                            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                                            ·
                                                                              with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                                              with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                                              with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                                              refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Writes.put, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                                              refine PortEq.to_left PortEq.run_assoc ?_
                                                                              refine PortEq.to_left PortEq.run_put64 ?_
                                                                              refine PortEq.to_left PortEq.run_put64 ?_
                                                                              refine PortEq.to_left PortEq.run_done ?_
                                                                              refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.set_unlockSlot, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                                              refine PortEq.to_right PortEq.run_put64 ?_
                                                                              refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.set_amount, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                                              refine PortEq.to_right PortEq.run_put64 ?_
                                                                              refine PortEq.to_right PortEq.run_done ?_
                                                                              with_reducible rfl
                                                                            ·
                                                                              refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                                              refine PortEq.to_left PortEq.run_done ?_
                                                                              refine PortEq.to_right PortEq.run_done ?_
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
                                                    clear_value j6
                                                    refine PortEq.to_right (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.magicOff, UInt64.add_zero]; rfl)) ?_
                                                    refine PortEq.to_right PortEq.run_ite ?_
                                                    refine PortEq.left_ite_call (fun _ => ?_) (fun _ => ?_)
                                                    ·
                                                      refine PortEq.to_left PortEq.run_assoc ?_
                                                      refine PortEq.to_right (PortEq.if_yes (by assumption)) ?_
                                                      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                      refine PortEq.to_left PortEq.run_check ?_
                                                      refine PortEq.to_right PortEq.run_check ?_
                                                      rfl
                                                    ·
                                                      refine PortEq.to_left PortEq.run_pure ?_
                                                      refine PortEq.to_right (PortEq.if_no (by assumption)) ?_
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
end Percolator.GovernanceModule

namespace Percolator.GovernanceModule
open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Verify
open LeanSVM.Verify.DslGenericEntry
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
/-- `unlockPrefix` equals its text before the port. -/
theorem unlockPrefix_eq (input : Ptr) : unlockPrefix input = ((do
    let (n, realm, ix, progId) ← parseIxOnly input
    SolanaM.require (n >= 8 && ix.len >= 9) Err.invalidInstructionData
    let escrow ← AccountView.nextCursor realm
    let owner ← AccountView.nextCursor escrow
    let ownerTok ← AccountView.nextCursor owner
    let mint ← AccountView.nextCursor ownerTok
    let vault ← AccountView.nextCursor mint
    let escAuth ← AccountView.nextCursor vault
    let tokProg ← AccountView.nextCursor escAuth
    checkRec realm progId GovRealm.size GOV_REALM_MAGIC
    checkRec escrow progId VoteEscrow.size GOV_ESCROW_MAGIC
    AccountView.requireNonDup owner GErr.aliased
    AccountView.requireNonDup mint GErr.aliased
    AccountView.requireNonDup vault GErr.aliased
    AccountView.requireNonDup escAuth GErr.aliased
    AccountView.requireNonDup tokProg GErr.aliased
    SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
    SolanaM.require (← AccountView.isWritable escrow) Err.invalidAccountData
    checkTokenProg tokProg
    let rData := AccountView.dataPtr realm
    let eData := AccountView.dataPtr escrow
    VoteEscrow.require_realm eData (AccountView.keyPtr realm) GErr.realmMismatch
    VoteEscrow.require_owner eData (AccountView.keyPtr owner) GErr.notOwner
    GovRealm.require_mint rData (AccountView.keyPtr mint) GErr.mintMismatch
    GovRealm.require_escrowVault rData (AccountView.keyPtr vault) GErr.vaultMismatch
    SolanaM.require (!(← pubkeyEq (AccountView.keyPtr vault) (AccountView.keyPtr ownerTok))) GErr.vaultMismatch
    checkUserSplAccount ownerTok tokProg (AccountView.keyPtr mint)
    let amount ← loadU64 ix.ptr 1
    SolanaM.require (amount > 0) GErr.badParams
    let unlockSlot ← VoteEscrow.get_unlockSlot eData
    let escrowed ← VoteEscrow.get_amount eData
    let bump ← GovRealm.get_escAuthBump rData
    let decimals ← loadU8 (AccountView.dataPtr mint) 44
    let nowSlot ← getClockSlot
    SolanaM.require (nowSlot >= unlockSlot) GErr.stillLocked
    let rest ← checkedSub64 escrowed amount GErr.insufficient
    VoteEscrow.set_amount eData rest
    return (tokProg, vault, mint, ownerTok, escAuth, amount, decimals, AccountView.keyPtr realm, bump)) : SolanaM (AccountView × AccountView × AccountView × AccountView × AccountView × UInt64 × UInt8 × Ptr × UInt8)) := by
  funext s
  change PortEq.At _ s = PortEq.At _ s
  refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.Input.parseIxOnly, LeanSVM.Input.numAccounts, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.to_right PortEq.run_raw64 ?_
  refine Eq.symm ?_
  extract_lets +onlyGivenNames -merge j0
  refine Eq.symm ?_
  subst j0
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.right_read PortEq.reads_skip (fun _ _ => ?_)
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.to_right PortEq.run_raw64 ?_
  refine Eq.symm ?_
  extract_lets +onlyGivenNames -merge j1
  refine Eq.symm ?_
  subst j1
  refine PortEq.to_right PortEq.run_pure ?_
  refine PortEq.to_right (PortEq.last_is (by simp -zeta only; rfl)) ?_
  refine PortEq.to_right PortEq.check_and ?_
  refine PortEq.to_right PortEq.check_prop ?_
  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.unlockPrefix, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.recQ, Percolator.GovernanceModule.Dsl.unlockEscrowWrites, Percolator.GovernanceModule.Dsl.unlockAuthQ, Percolator.GovernanceModule.Dsl.unlockPinsQ, Percolator.GovernanceModule.Dsl.unlockComputeS, Percolator.GovernanceModule.Dsl.unlockArgsQ, Percolator.GovernanceModule.Dsl.unlockCursor, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.userSplAccountQ, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Input.parseIxOnly, LeanSVM.Input.numAccounts, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left PortEq.run_raw64 ?_
  extract_lets +onlyGivenNames -merge j2
  subst j2
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left (PortEq.run_read (by with_reducible assumption)) ?_
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left PortEq.run_raw64 ?_
  extract_lets +onlyGivenNames -merge j3
  subst j3
  refine PortEq.to_left PortEq.run_pure ?_
  refine PortEq.to_left PortEq.check_and ?_
  refine PortEq.to_left PortEq.check_prop ?_
  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
  ·
    refine PortEq.to_left PortEq.check_prop ?_
    refine PortEq.to_right PortEq.check_prop ?_
    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
    ·
      refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
      refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
      refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
      refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
      refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
      refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
      refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
      extract_lets +onlyGivenNames -merge j4
      subst j4
      refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
      refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
      refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
      refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
      refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
      refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
      refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
      refine PortEq.to_right (PortEq.run_read (by with_reducible assumption)) ?_
      refine PortEq.to_left (PortEq.ite_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
      refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkRec, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
      ·
        refine PortEq.to_right PortEq.run_assoc ?_
        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
        refine PortEq.to_left PortEq.run_check ?_
        refine PortEq.to_right PortEq.run_assoc ?_
        refine PortEq.to_right PortEq.run_check ?_
        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
        ·
          refine PortEq.to_right PortEq.run_assoc ?_
          refine PortEq.both_call_of (fun _ _ _ => ?_)
          refine PortEq.to_left PortEq.run_check ?_
          refine PortEq.to_right PortEq.run_assoc ?_
          refine PortEq.to_right PortEq.run_check ?_
          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
          ·
            refine PortEq.to_right PortEq.run_assoc ?_
            with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
            refine PortEq.to_left PortEq.run_check ?_
            refine PortEq.to_right PortEq.run_assoc ?_
            refine PortEq.to_right PortEq.run_check ?_
            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
            ·
              refine PortEq.to_left (PortEq.run_u32_0 (by decide)) ?_
              refine PortEq.to_left PortEq.run_check ?_
              refine PortEq.to_right PortEq.run_assoc ?_
              refine PortEq.to_right (PortEq.run_u32_0 (by decide)) ?_
              refine PortEq.to_right PortEq.run_check ?_
              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
              ·
                refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkRec, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                refine PortEq.to_right PortEq.run_assoc ?_
                refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                ·
                  refine PortEq.to_right PortEq.run_assoc ?_
                  with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                  refine PortEq.to_left PortEq.run_check ?_
                  refine PortEq.to_right PortEq.run_assoc ?_
                  refine PortEq.to_right PortEq.run_check ?_
                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                  ·
                    refine PortEq.to_right PortEq.run_assoc ?_
                    refine PortEq.both_call_of (fun _ _ _ => ?_)
                    refine PortEq.to_left PortEq.run_check ?_
                    refine PortEq.to_right PortEq.run_assoc ?_
                    refine PortEq.to_right PortEq.run_check ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      refine PortEq.to_right PortEq.run_assoc ?_
                      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                      refine PortEq.to_left PortEq.run_check ?_
                      refine PortEq.to_right PortEq.run_assoc ?_
                      refine PortEq.to_right PortEq.run_check ?_
                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                      ·
                        refine PortEq.to_left (PortEq.run_u32_0 (by decide)) ?_
                        refine PortEq.to_left PortEq.run_check ?_
                        refine PortEq.to_right PortEq.run_assoc ?_
                        refine PortEq.to_right (PortEq.run_u32_0 (by decide)) ?_
                        refine PortEq.to_right PortEq.run_check ?_
                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                        ·
                          refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                          refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                          ·
                            refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                            refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                            ·
                              refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                              refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                              ·
                                refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                                refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                ·
                                  refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                                  refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                  ·
                                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                    refine PortEq.to_left PortEq.run_check ?_
                                    refine PortEq.to_right PortEq.run_check ?_
                                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                    ·
                                      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                      refine PortEq.to_left PortEq.run_check ?_
                                      refine PortEq.to_right PortEq.run_check ?_
                                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                      ·
                                        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                        refine Eq.symm ?_
                                        extract_lets +onlyGivenNames -merge j5 j6
                                        refine Eq.symm ?_
                                        subst j5
                                        subst j6
                                        refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                        refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.require_realm, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                        refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                        refine PortEq.to_right PortEq.run_assoc ?_
                                        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                        refine PortEq.to_left PortEq.run_check ?_
                                        refine PortEq.to_right PortEq.run_check ?_
                                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                        ·
                                          refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                          refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.require_owner, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                          refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                          refine PortEq.to_right PortEq.run_assoc ?_
                                          with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                          refine PortEq.to_left PortEq.run_check ?_
                                          refine PortEq.to_right PortEq.run_check ?_
                                          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                          ·
                                            refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                            refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.GovRealm.require_mint, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                            refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                            refine PortEq.to_right PortEq.run_assoc ?_
                                            with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                            refine PortEq.to_left PortEq.run_check ?_
                                            refine PortEq.to_right PortEq.run_check ?_
                                            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                            ·
                                              refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                              refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.GovRealm.require_escrowVault, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                              refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                              refine PortEq.to_right PortEq.run_assoc ?_
                                              with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                              refine PortEq.to_left PortEq.run_check ?_
                                              refine PortEq.to_right PortEq.run_check ?_
                                              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                              ·
                                                with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                refine PortEq.to_left PortEq.run_check ?_
                                                refine PortEq.to_right PortEq.run_check ?_
                                                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                ·
                                                  refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
                                                  refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkUserSplAccount, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                  refine PortEq.to_right PortEq.run_assoc ?_
                                                  refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
                                                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                  ·
                                                    refine PortEq.to_right PortEq.run_assoc ?_
                                                    with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                    refine PortEq.to_left PortEq.run_check ?_
                                                    refine PortEq.to_right PortEq.run_assoc ?_
                                                    refine PortEq.to_right PortEq.run_check ?_
                                                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                    ·
                                                      refine PortEq.to_right PortEq.run_assoc ?_
                                                      with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                      refine PortEq.to_left PortEq.run_check ?_
                                                      refine PortEq.to_right PortEq.run_assoc ?_
                                                      refine PortEq.to_right PortEq.run_check ?_
                                                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                      ·
                                                        refine Eq.symm ?_
                                                        extract_lets +onlyGivenNames -merge j7
                                                        refine Eq.symm ?_
                                                        subst j7
                                                        refine PortEq.to_left (PortEq.head_is (by simp -zeta only [UInt64.add_zero]; rfl)) ?_
                                                        refine PortEq.to_right PortEq.run_assoc ?_
                                                        with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                        refine PortEq.to_left PortEq.run_check ?_
                                                        refine PortEq.to_right PortEq.run_assoc ?_
                                                        refine PortEq.to_right PortEq.run_check ?_
                                                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                        ·
                                                          refine PortEq.to_left PortEq.run_u8 ?_
                                                          refine PortEq.to_left PortEq.run_check ?_
                                                          refine PortEq.to_right PortEq.run_assoc ?_
                                                          refine PortEq.to_right PortEq.run_u8 ?_
                                                          refine PortEq.to_right PortEq.run_check ?_
                                                          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                          ·
                                                            refine PortEq.to_right PortEq.run_u64 ?_
                                                            refine PortEq.to_right PortEq.check_prop ?_
                                                            refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                            refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.arg, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                            refine PortEq.to_left PortEq.run_u64 ?_
                                                            refine PortEq.to_left PortEq.check_prop ?_
                                                            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                            ·
                                                              refine PortEq.to_left PortEq.run_u64 ?_
                                                              refine PortEq.to_left PortEq.run_u64 ?_
                                                              refine PortEq.to_left PortEq.run_u8 ?_
                                                              refine PortEq.to_left PortEq.run_u8 ?_
                                                              refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                              refine PortEq.to_right PortEq.check_prop ?_
                                                              refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                              refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.Scalar.require, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                              refine PortEq.to_left PortEq.check_prop ?_
                                                              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                              ·
                                                                refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                                refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.Scalar.require, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                                refine PortEq.to_left PortEq.check_prop ?_
                                                                refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.checkedSub64, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
                                                                refine PortEq.to_right PortEq.run_assoc ?_
                                                                refine PortEq.to_right PortEq.check_prop ?_
                                                                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                                                ·
                                                                  refine PortEq.to_right PortEq.run_pure ?_
                                                                  refine PortEq.both_call_of (fun _ _ _ => ?_)
                                                                  refine PortEq.to_left PortEq.run_done ?_
                                                                  refine PortEq.to_right PortEq.run_done ?_
                                                                  with_reducible rfl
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
end Percolator.GovernanceModule

namespace Percolator.GovernanceModule
open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Verify
open LeanSVM.Verify.DslGenericEntry
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
/-- `allocVotePrefix` equals its text before the port. -/
theorem allocVotePrefix_eq (input : Ptr) : allocVotePrefix input = ((do
    let (n, payer, ix, progId) ← parseIxOnly input
    SolanaM.require (n >= 3 && ix.len >= 73) Err.invalidInstructionData
    let voteRec ← AccountView.nextCursor payer
    let sysProg ← AccountView.nextCursor voteRec
    AccountView.requireNonDup payer GErr.aliased
    AccountView.requireNonDup voteRec GErr.aliased
    AccountView.requireNonDup sysProg GErr.aliased
    let lamports ← loadU64 ix.ptr 1
    let buf ← allocPrefix voteRec sysProg progId TAG_GOV_VOTE (ix.ptr + 9) (ix.ptr + 41) 32
    return (payer, voteRec, sysProg, progId, lamports, buf)) : SolanaM (AccountView × AccountView × AccountView × Ptr × UInt64 × Ptr)) := by
  funext s
  change PortEq.At _ s = PortEq.At _ s
  refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.Input.parseIxOnly, LeanSVM.Input.numAccounts, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.to_right PortEq.run_raw64 ?_
  refine Eq.symm ?_
  extract_lets +onlyGivenNames -merge j0
  refine Eq.symm ?_
  subst j0
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.right_read PortEq.reads_skip (fun _ _ => ?_)
  refine PortEq.to_right PortEq.run_assoc ?_
  refine PortEq.to_right PortEq.run_raw64 ?_
  refine Eq.symm ?_
  extract_lets +onlyGivenNames -merge j1
  refine Eq.symm ?_
  subst j1
  refine PortEq.to_right PortEq.run_pure ?_
  refine PortEq.to_right (PortEq.last_is (by simp -zeta only; rfl)) ?_
  refine PortEq.to_right PortEq.check_and ?_
  refine PortEq.to_right PortEq.check_prop ?_
  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.allocVotePrefix, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Input.parseIxOnly, LeanSVM.Input.numAccounts, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.Scalar.run_bind, LeanSVM.Verify.Query.Scalar.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslSpecN.slot6_0, LeanSVM.Verify.DslSpecN.slot6_1, LeanSVM.Verify.DslSpecN.slot6_2, LeanSVM.Verify.DslSpecN.slot6_3, LeanSVM.Verify.DslSpecN.slot6_4, LeanSVM.Verify.DslSpecN.slot6_5, LeanSVM.Verify.DslSpecN.slot7_0, LeanSVM.Verify.DslSpecN.slot7_1, LeanSVM.Verify.DslSpecN.slot7_2, LeanSVM.Verify.DslSpecN.slot7_3, LeanSVM.Verify.DslSpecN.slot7_4, LeanSVM.Verify.DslSpecN.slot7_5, LeanSVM.Verify.DslSpecN.slot7_6, LeanSVM.Verify.DslSpecN.slot8_0, LeanSVM.Verify.DslSpecN.slot8_1, LeanSVM.Verify.DslSpecN.slot8_2, LeanSVM.Verify.DslSpecN.slot8_3, LeanSVM.Verify.DslSpecN.slot8_4, LeanSVM.Verify.DslSpecN.slot8_5, LeanSVM.Verify.DslSpecN.slot8_6, LeanSVM.Verify.DslSpecN.slot8_7, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3, LeanSVM.Verify.DslBranch.vec1_0, LeanSVM.Verify.DslBranch.vec2_0, LeanSVM.Verify.DslBranch.vec2_1]; rfl)) ?_
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left PortEq.run_raw64 ?_
  extract_lets +onlyGivenNames -merge j2
  subst j2
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left (PortEq.run_read (by with_reducible assumption)) ?_
  refine PortEq.to_left PortEq.run_assoc ?_
  refine PortEq.to_left PortEq.run_raw64 ?_
  extract_lets +onlyGivenNames -merge j3
  subst j3
  refine PortEq.to_left PortEq.run_pure ?_
  refine PortEq.to_left PortEq.check_and ?_
  refine PortEq.to_left PortEq.check_prop ?_
  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
  ·
    refine PortEq.to_left PortEq.check_prop ?_
    refine PortEq.to_right PortEq.check_prop ?_
    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
    ·
      refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
      refine PortEq.right_read PortEq.reads_cursor (fun _ _ => ?_)
      refine PortEq.right_read PortEq.reads_cursor (fun _ _ => ?_)
      refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
      ·
        refine PortEq.to_left (PortEq.run_read (by with_reducible assumption)) ?_
        refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
        refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
        ·
          refine PortEq.to_left (PortEq.run_read (by with_reducible assumption)) ?_
          refine PortEq.to_left (PortEq.run_nondup (by rfl)) ?_
          refine PortEq.to_right (PortEq.run_nondup (by rfl)) ?_
          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
          ·
            refine PortEq.left_read PortEq.reads_cursor (fun _ _ => ?_)
            refine PortEq.to_left PortEq.run_u64 ?_
            refine PortEq.to_right PortEq.run_u64 ?_
            with_reducible refine PortEq.both_call_of (fun _ _ _ => ?_)
            refine PortEq.to_left PortEq.run_done ?_
            refine PortEq.to_right PortEq.run_done ?_
            with_reducible rfl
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
end Percolator.GovernanceModule
