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

/-! Stores: two runs of them leave the same memory, in any order, by whole words or by parts. This holds for every memory. -/
section Stores
open LeanSVM
/-- Byte `i` of a word. -/
private def byt (v : UInt64) (i : UInt64) : UInt8 := (v >>> (8 * i)).toUInt8
/-- Bytes written at offsets from `p`, the oldest first. -/
private def puts (s : SvmState) (p : UInt64) : List (UInt64 × UInt8) → SvmState
  | [] => s
  | w :: l => puts (s.writeU8 (p + w.1) w.2) p l
/-- The byte at offset `k` after `l`, if it was `d`. -/
private def got (k : UInt64) (d : UInt8) : List (UInt64 × UInt8) → UInt8
  | [] => d
  | w :: l => got k (if k.toNat = w.1.toNat then w.2 else d) l
private def agree (d : UInt64 → UInt8) (l l' : List (UInt64 × UInt8)) : List (UInt64 × UInt8) → Prop
  | [] => True
  | w :: ks => got w.1 (d w.1) l = got w.1 (d w.1) l' ∧ agree d l l' ks
private theorem puts_mem (s : SvmState) (p k : UInt64) (l) : (puts s p l).mem (p + k) = got k (s.mem (p + k)) l := by
  induction l generalizing s with
  | nil => rfl
  | cons w l ih =>
    rw [puts, got, ih]
    congr 1
    simp only [SvmState.writeU8, beq_iff_eq, UInt64.add_right_inj, UInt64.toNat_inj]
private theorem puts_away (s : SvmState) (p a : UInt64) (l : List (UInt64 × UInt8)) (h : ∀ w ∈ l, a ≠ p + w.1) : (puts s p l).mem a = s.mem a := by
  induction l generalizing s with
  | nil => rfl
  | cons w l ih =>
    rw [puts, ih _ fun x hx => h x (.tail _ hx)]
    simp only [SvmState.writeU8, beq_iff_eq, h w (.head _), ite_false]
private theorem puts_rest (s : SvmState) (p : UInt64) (l) : puts s p l = { s with mem := (puts s p l).mem } := by
  induction l generalizing s with
  | nil => rfl
  | cons w l ih => rw [puts, ih]; rfl
private theorem agree_all {d l l'} {ks : List (UInt64 × UInt8)} (h : agree d l l' ks) : ∀ w ∈ ks, got w.1 (d w.1) l = got w.1 (d w.1) l' := by
  induction ks with
  | nil => exact fun _ h => nomatch h
  | cons w ks ih => intro x hx; cases hx with
    | head => exact h.1
    | tail _ m => exact ih h.2 x m
private theorem puts_same {s s' : SvmState} {p : UInt64} {l l'} (e : s = s') (h : agree (fun k => s.mem (p + k)) l l' (l ++ l')) : puts s p l = puts s' p l' := by
  subst e
  have m : (puts s p l).mem = (puts s p l').mem := by
    funext a
    by_cases x : ∃ w ∈ l ++ l', a = p + w.1
    · obtain ⟨w, hw, rfl⟩ := x
      rw [puts_mem, puts_mem]; exact agree_all h w hw
    · have no : ∀ w ∈ l ++ l', a ≠ p + w.1 := fun w hw e => x ⟨w, hw, e⟩
      rw [puts_away _ _ _ _ fun w hw => no w (List.mem_append_left _ hw), puts_away _ _ _ _ fun w hw => no w (List.mem_append_right _ hw)]
  rw [puts_rest s p l, puts_rest s p l', m]
private theorem puts_puts (s : SvmState) (p : UInt64) (l l') : puts (puts s p l) p l' = puts s p (l ++ l') := by
  induction l generalizing s with
  | nil => rfl
  | cons w l ih => exact ih _
private theorem put8 (s : SvmState) (p k : UInt64) (v : UInt8) : s.writeU8 (p + k) v = puts s p [(k, v)] := rfl
private theorem bits8 {a b : UInt8} (h : ∀ i, i < 8 → a.toBitVec.getLsbD i = b.toBitVec.getLsbD i) : a = b :=
  UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => h i hi)
private theorem byt_bit (v : UInt64) (k : UInt64) (i : Nat) (hn : k.toNat < 8) (hi : i < 8) :
    (byt v k).toBitVec.getLsbD i = v.toBitVec.getLsbD (8 * k.toNat + i) := by
  have : (8 * k).toNat % 64 = 8 * k.toNat := by
    rw [UInt64.toNat_mul]; change 8 * k.toNat % 2 ^ 64 % 64 = _; omega
  simp [byt, hi]
  congr 2
  omega
private theorem byt32_0 (v : UInt32) : v.toUInt16.toUInt8 = byt v.toUInt64 0 := bits8 fun i hi => by
  rw [byt_bit _ _ _ (by decide) hi]
  simp only [UInt16.toBitVec_toUInt8, UInt32.toBitVec_toUInt16, UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
  change _ = (decide (0 + i < 64) && v.toBitVec.getLsbD (0 + i)); simp only [Nat.zero_add, hi, show i < 16 by omega, show i < 64 by omega, decide_true, Bool.true_and]
private theorem byt32_1 (v : UInt32) : (v.toUInt16 >>> 8).toUInt8 = byt v.toUInt64 1 := bits8 fun i hi => by
  rw [byt_bit _ _ _ (by decide) hi]
  simp only [UInt16.toBitVec_toUInt8, UInt16.toBitVec_shiftRight, UInt32.toBitVec_toUInt16, UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
  change (decide (i < 8) && (BitVec.setWidth 16 v.toBitVec >>> 8).getLsbD i) = (decide (8 + i < 64) && v.toBitVec.getLsbD (8 + i))
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, hi, show 8 + i < 16 by omega, show 8 + i < 64 by omega, decide_true, Bool.true_and]
private theorem byt32_shift (v : UInt32) (k : UInt64) (h : k.toNat < 2) : byt (v >>> 16).toUInt64 k = byt v.toUInt64 (k + 2) := bits8 fun i hi => by
  have e : (k + 2).toNat = k.toNat + 2 := by rw [UInt64.toNat_add]; change (k.toNat + 2) % 2 ^ 64 = _; omega
  rw [byt_bit _ _ _ (by omega) hi, byt_bit _ _ _ (by omega) hi, e]
  simp only [UInt32.toBitVec_toUInt64, UInt32.toBitVec_shiftRight, BitVec.getLsbD_setWidth]
  change (_ && (v.toBitVec >>> 16).getLsbD _) = _
  simp only [BitVec.getLsbD_ushiftRight, show 8 * k.toNat + i < 64 by omega, show 8 * (k.toNat + 2) + i < 64 by omega, decide_true, Bool.true_and]
  congr 1; omega
private theorem byt_low (v : UInt64) (k : UInt64) (h : k.toNat < 4) : byt v.toUInt32.toUInt64 k = byt v k := bits8 fun i hi => by
  rw [byt_bit _ _ _ (by omega) hi, byt_bit _ _ _ (by omega) hi]
  simp only [UInt32.toBitVec_toUInt64, UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, show 8 * k.toNat + i < 32 by omega, show 8 * k.toNat + i < 64 by omega, decide_true, Bool.true_and]
private theorem byt_high (v : UInt64) (k : UInt64) (h : k.toNat < 4) : byt (v >>> 32).toUInt32.toUInt64 k = byt v (k + 4) := bits8 fun i hi => by
  have e : (k + 4).toNat = k.toNat + 4 := by rw [UInt64.toNat_add]; change (k.toNat + 4) % 2 ^ 64 = _; omega
  rw [byt_bit _ _ _ (by omega) hi, byt_bit _ _ _ (by omega) hi, e]
  simp only [UInt32.toBitVec_toUInt64, UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, BitVec.getLsbD_setWidth]
  change (_ && (_ && (v.toBitVec >>> 32).getLsbD _)) = _
  simp only [BitVec.getLsbD_ushiftRight, show 8 * k.toNat + i < 32 by omega, show 8 * k.toNat + i < 64 by omega, decide_true, Bool.true_and]
  congr 1; omega
private theorem put32 (s : SvmState) (p k : UInt64) (v : UInt32) : s.writeU32 (p + k) v =
    puts s p [(k, byt v.toUInt64 0), (k + 1, byt v.toUInt64 1), (k + 2, byt v.toUInt64 2), (k + 3, byt v.toUInt64 3)] := by
  simp only [SvmState.writeU32, SvmState.writeU16, puts, UInt64.add_assoc, byt32_0, byt32_1, byt32_shift _ 0 (by decide), byt32_shift _ 1 (by decide)]
  rfl
private theorem put64 (s : SvmState) (p k : UInt64) (v : UInt64) : s.writeU64 (p + k) v =
    puts s p [(k, byt v 0), (k + 1, byt v 1), (k + 2, byt v 2), (k + 3, byt v 3), (k + 4, byt v 4), (k + 5, byt v 5), (k + 6, byt v 6), (k + 7, byt v 7)] := by
  simp only [SvmState.writeU64, UInt64.add_assoc, put32, puts_puts, List.cons_append, List.nil_append, byt_low v 0 (by decide), byt_low v 1 (by decide),
    byt_low v 2 (by decide), byt_low v 3 (by decide), byt_high v 0 (by decide), byt_high v 1 (by decide), byt_high v 2 (by decide), byt_high v 3 (by decide)]
  rfl
/-- The bytes of a word that was read. -/
private theorem read32_bit (s : SvmState) (a : UInt64) (i : Nat) (hi : i < 32) : (s.readU32 a).toBitVec.getLsbD i =
    if i < 8 then (s.mem a).toBitVec.getLsbD i else if i < 16 then (s.mem (a + 1)).toBitVec.getLsbD (i - 8)
    else if i < 24 then (s.mem (a + 2)).toBitVec.getLsbD (i - 16) else (s.mem (a + 3)).toBitVec.getLsbD (i - 24) := by
  have z (b : UInt8) (k : Nat) (h : 8 ≤ k) : b.toBitVec.getLsbD k = false := BitVec.getLsbD_of_ge _ _ h
  simp only [SvmState.readU32, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  split
  · simp [show i < 16 by omega, show i < 24 by omega, *]
  · split
    · simp [show i < 24 by omega, *, z _ i (by omega)]
    · split
      · simp [*, z _ i (by omega), z _ (i - 8) (by omega)]
      · simp [*, z _ i (by omega), z _ (i - 8) (by omega), z _ (i - 16) (by omega)]
private theorem byt_read32 (s : SvmState) (a k : UInt64) (h : k.toNat < 4) : byt (s.readU32 a).toUInt64 k = s.mem (a + k) := bits8 fun i hi => by
  rw [byt_bit _ _ _ (by omega) hi, UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth, read32_bit _ _ _ (by omega)]
  simp only [show 8 * k.toNat + i < 64 by omega, decide_true, Bool.true_and]
  have c : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 := by omega
  rcases c with c | c | c | c
  · obtain rfl : k = 0 := UInt64.toNat_inj.mp c
    rw [ite_eq_left (by rw [c]; omega), c, UInt64.add_zero]; congr 1; omega
  · obtain rfl : k = 1 := UInt64.toNat_inj.mp c
    rw [ite_eq_right (by rw [c]; omega), ite_eq_left (by rw [c]; omega), c]; congr 1; omega
  · obtain rfl : k = 2 := UInt64.toNat_inj.mp c
    rw [ite_eq_right (by rw [c]; omega), ite_eq_right (by rw [c]; omega), ite_eq_left (by rw [c]; omega), c]; congr 1; omega
  · obtain rfl : k = 3 := UInt64.toNat_inj.mp c
    rw [ite_eq_right (by rw [c]; omega), ite_eq_right (by rw [c]; omega), ite_eq_right (by rw [c]; omega), c]; congr 1; omega
private theorem byt_or (a b k : UInt64) : byt (a ||| b) k = byt a k ||| byt b k := by rw [byt, UInt64.shiftRight_or, UInt64.toUInt8_or]; rfl
private theorem byt_and (a b k : UInt64) : byt (a &&& b) k = byt a k &&& byt b k := by rw [byt, UInt64.shiftRight_and, UInt64.toUInt8_and]; rfl
private theorem byt_not (a k : UInt64) (h : k.toNat < 8) : byt (~~~a) k = ~~~byt a k := bits8 fun i hi => by
  rw [byt_bit _ _ _ h hi, UInt64.toBitVec_not, UInt8.toBitVec_not, BitVec.getLsbD_not, BitVec.getLsbD_not, byt_bit _ _ _ h hi]
  simp only [show 8 * k.toNat + i < 64 by omega, hi]
private theorem byt_shl (a n k : UInt64) (h : k.toNat < 8) (m : n.toNat % 8 = 0 ∧ n.toNat < 64) :
    byt (a <<< n) k = if k.toNat < n.toNat / 8 then 0 else byt a (UInt64.ofNat (k.toNat - n.toNat / 8)) := bits8 fun i hi => by
  have sh : (a <<< n).toBitVec.getLsbD (8 * k.toNat + i) = (!decide (8 * k.toNat + i < n.toNat) && a.toBitVec.getLsbD (8 * k.toNat + i - n.toNat)) := by
    rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft]
    have : (n.toBitVec % 64).toNat = n.toNat := by rw [BitVec.toNat_umod]; exact Nat.mod_eq_of_lt m.2
    rw [this]; simp only [show 8 * k.toNat + i < 64 by omega, decide_true, Bool.true_and]
  rw [byt_bit _ _ _ h hi, sh]
  split
  · simp only [show 8 * k.toNat + i < n.toNat by omega, decide_true, Bool.not_true, Bool.false_and]
    exact (BitVec.getLsbD_zero).symm
  · have e : (UInt64.ofNat (k.toNat - n.toNat / 8)).toNat = k.toNat - n.toNat / 8 := by rw [UInt64.toNat_ofNat']; omega
    rw [byt_bit _ _ _ (by omega) hi, e]
    simp only [show ¬ 8 * k.toNat + i < n.toNat by omega, decide_false, Bool.not_false, Bool.true_and]
    congr 1; omega
private theorem byt_u32 (v : UInt32) (k : UInt64) (h : 4 ≤ k.toNat ∧ k.toNat < 8) : byt v.toUInt64 k = 0 := bits8 fun i hi => by
  rw [byt_bit _ _ _ h.2 hi, UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ _ (by omega), Bool.and_false]
  exact (BitVec.getLsbD_zero).symm
private theorem byt_u8 (v : UInt8) (k : UInt64) (h : k.toNat < 8) : byt v.toUInt64 k = if k.toNat = 0 then v else 0 := bits8 fun i hi => by
  rw [byt_bit _ _ _ h hi, UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
  split
  · simp only [show 8 * k.toNat + i < 64 by omega, decide_true, Bool.true_and]; congr 1; omega
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), Bool.and_false]; exact (BitVec.getLsbD_zero).symm
private theorem byt_read (s : SvmState) (a k : UInt64) (h : k.toNat < 8) : byt (s.readU64 a) k = s.mem (a + k) := by
  unfold SvmState.readU64
  rw [byt_or, byt_shl _ _ _ h (by decide)]
  change _ ||| (if k.toNat < 4 then 0 else byt _ (UInt64.ofNat (k.toNat - 4))) = _
  split
  · rename_i l; rw [byt_read32 _ _ _ l, UInt8.or_zero]
  · have e : UInt64.ofNat (k.toNat - 4) = k - 4 := UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_ofNat', UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by change 4 ≤ _; omega))]; change _ = _ - 4; omega)
    have e' : (k - 4).toNat = k.toNat - 4 := by rw [← e, UInt64.toNat_ofNat']; omega
    rw [e, byt_u32 _ _ (by omega), byt_read32 _ _ _ (by omega), UInt8.zero_or, UInt64.add_assoc, UInt64.add_comm 4, UInt64.sub_add_cancel]
private theorem byt_num (n : Nat) (k : UInt64) (h : k.toNat < 8) : byt (no_index (OfNat.ofNat n)) k = UInt8.ofNat (n % 2 ^ 64 / 2 ^ (8 * k.toNat)) := by
  apply UInt8.toNat_inj.mp
  have : (8 * k).toNat % 64 = 8 * k.toNat := by
    rw [UInt64.toNat_mul]; change 8 * k.toNat % 2 ^ 64 % 64 = _; omega
  rw [byt, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, this, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']; rfl
private theorem and_ff (a : UInt8) : a &&& 255 = a := UInt8.and_neg_one
private theorem and_not_ff (a : UInt8) : a &&& ~~~255 = 0 := UInt8.and_zero ..
private theorem and_not_zero (a : UInt8) : a &&& ~~~0 = a := UInt8.and_neg_one

/-! Runs of stores by words: `n` counts words from `p`; a store of a part is a change of its word. -/
private def word (s : SvmState) (p : UInt64) (n : Nat) : UInt64 := s.readU64 (p + UInt64.ofNat (8 * n))
private def runw (s : SvmState) (p : UInt64) : List (Nat × (UInt64 → UInt64)) → SvmState
  | [] => s
  | w :: l => runw (s.writeU64 (p + UInt64.ofNat (8 * w.1)) (w.2 (word s p w.1))) p l
private def gotw (n : Nat) (d : UInt64) : List (Nat × (UInt64 → UInt64)) → UInt64
  | [] => d
  | w :: l => gotw n (if n = w.1 then w.2 d else d) l
private def small : List (Nat × (UInt64 → UInt64)) → Prop
  | [] => True
  | w :: l => w.1 < 2 ^ 61 ∧ small l
private def agreew (d : Nat → UInt64) (l l' : List (Nat × (UInt64 → UInt64))) : List (Nat × (UInt64 → UInt64)) → Prop
  | [] => True
  | w :: ks => gotw w.1 (d w.1) l = gotw w.1 (d w.1) l' ∧ agreew d l l' ks
private theorem word_eq {a b : UInt64} (h : ∀ k : UInt64, k.toNat < 8 → byt a k = byt b k) : a = b := by
  refine UInt64.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
  have e : (UInt64.ofNat (i / 8)).toNat = i / 8 := by rw [UInt64.toNat_ofNat']; omega
  have := congrArg (·.toBitVec.getLsbD (i % 8)) (h (UInt64.ofNat (i / 8)) (by omega))
  rw [byt_bit _ _ _ (by omega) (by omega), byt_bit _ _ _ (by omega) (by omega), e, Nat.div_add_mod] at this
  exact this
private theorem eight {P : UInt64 → Prop} (h : P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7) (k : UInt64) (hk : k.toNat < 8) : P k := by
  have c : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 := by omega
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  rcases c with c | c | c | c | c | c | c | c
  · exact (UInt64.toNat_inj.mp c : k = 0) ▸ h0
  · exact (UInt64.toNat_inj.mp c : k = 1) ▸ h1
  · exact (UInt64.toNat_inj.mp c : k = 2) ▸ h2
  · exact (UInt64.toNat_inj.mp c : k = 3) ▸ h3
  · exact (UInt64.toNat_inj.mp c : k = 4) ▸ h4
  · exact (UInt64.toNat_inj.mp c : k = 5) ▸ h5
  · exact (UInt64.toNat_inj.mp c : k = 6) ▸ h6
  · exact (UInt64.toNat_inj.mp c : k = 7) ▸ h7
private theorem bytes_eq {a b : UInt64} (h : byt a 0 = byt b 0 ∧ byt a 1 = byt b 1 ∧ byt a 2 = byt b 2 ∧ byt a 3 = byt b 3 ∧ byt a 4 = byt b 4 ∧ byt a 5 = byt b 5 ∧
    byt a 6 = byt b 6 ∧ byt a 7 = byt b 7) : a = b := word_eq (eight h)
private theorem mem_put (s : SvmState) (q k v : UInt64) : (s.writeU64 q v).mem (q + k) = if k.toNat < 8 then byt v k else s.mem (q + k) := by
  have := puts_mem s q k [(0, byt v 0), (0 + 1, byt v 1), (0 + 2, byt v 2), (0 + 3, byt v 3), (0 + 4, byt v 4), (0 + 5, byt v 5), (0 + 6, byt v 6), (0 + 7, byt v 7)]
  rw [← put64, UInt64.add_zero] at this
  rw [this]
  split
  · rename_i h; exact eight (P := fun k => got k (s.mem (q + k)) _ = byt v k) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ k h
  · rename_i h
    have n (j : UInt64) (hj : j.toNat < 8) : ¬ k.toNat = j.toNat := by omega
    simp only [got, n (0) (by decide), n (0 + 1) (by decide), n (0 + 2) (by decide), n (0 + 3) (by decide), n (0 + 4) (by decide), n (0 + 5) (by decide),
      n (0 + 6) (by decide), n (0 + 7) (by decide), ite_false]
private theorem word_put (s : SvmState) (p : UInt64) (n j : Nat) (v : UInt64) (hn : n < 2 ^ 61) (hj : j < 2 ^ 61) :
    word (s.writeU64 (p + UInt64.ofNat (8 * j)) v) p n = if n = j then v else word s p n := by
  refine word_eq fun k hk => ?_
  rw [word, byt_read _ _ _ hk]
  have e : p + UInt64.ofNat (8 * n) + k = p + UInt64.ofNat (8 * j) + (UInt64.ofNat (8 * n) - UInt64.ofNat (8 * j) + k) := by
    rw [UInt64.add_assoc p (UInt64.ofNat (8 * j)), ← UInt64.add_assoc (UInt64.ofNat (8 * j)), UInt64.add_comm (UInt64.ofNat (8 * j)), UInt64.sub_add_cancel, UInt64.add_assoc]
  rw [e, mem_put, ← e]
  by_cases c : n = j
  · subst c
    rw [UInt64.sub_self, UInt64.zero_add, ite_eq_left hk, ite_eq_left rfl]
  · rw [ite_eq_right c, ite_eq_right, word, byt_read _ _ _ hk]
    rw [UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
    omega
private theorem runw_word (s : SvmState) (p : UInt64) (n : Nat) (l) (hn : n < 2 ^ 61) (h : small l) : word (runw s p l) p n = gotw n (word s p n) l := by
  induction l generalizing s with
  | nil => rfl
  | cons w l ih => rw [runw, gotw, ih _ h.2, word_put _ _ _ _ _ hn h.1]; congr 1; split <;> simp_all
private theorem runw_rest (s : SvmState) (p : UInt64) (l) : runw s p l = { s with mem := (runw s p l).mem } := by
  induction l generalizing s with
  | nil => rfl
  | cons w l ih => rw [runw, ih]; rfl
private theorem gotw_none (n : Nat) (d : UInt64) (l) (h : ∀ w ∈ l, n ≠ w.1) : gotw n d l = d := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [gotw, ite_eq_right (h w (.head _)), ih fun x hx => h x (.tail _ hx)]
private theorem agreew_all {d l l'} {ks : List (Nat × (UInt64 → UInt64))} (h : agreew d l l' ks) : ∀ w ∈ ks, gotw w.1 (d w.1) l = gotw w.1 (d w.1) l' := by
  induction ks with
  | nil => exact fun _ h => nomatch h
  | cons w ks ih => intro x hx; cases hx with
    | head => exact h.1
    | tail _ m => exact ih h.2 x m
/-- Two runs of stores from the same state leave the same memory, if every word that one of them writes ends the same. -/
private theorem stores_same {s s' : SvmState} {p : UInt64} {l l'} (e : s = s') (m : small l) (m' : small l') (h : agreew (word s p) l l' (l ++ l')) :
    runw s p l = runw s' p l' := by
  subst e
  have all (n : Nat) (hn : n < 2 ^ 61) : word (runw s p l) p n = word (runw s p l') p n := by
    rw [runw_word _ _ _ _ hn m, runw_word _ _ _ _ hn m']
    by_cases x : ∃ w ∈ l ++ l', n = w.1
    · obtain ⟨w, hw, rfl⟩ := x; exact agreew_all h w hw
    · have no : ∀ w ∈ l ++ l', n ≠ w.1 := fun w hw e => x ⟨w, hw, e⟩
      rw [gotw_none _ _ _ fun w hw => no w (List.mem_append_left _ hw), gotw_none _ _ _ fun w hw => no w (List.mem_append_right _ hw)]
  rw [runw_rest s p l, runw_rest s p l']
  congr 1
  funext a
  have lt := (a - p).toNat_lt
  have k : (UInt64.ofNat ((a - p).toNat % 8)).toNat < 8 := by rw [UInt64.toNat_ofNat']; omega
  have := congrArg (byt · (UInt64.ofNat ((a - p).toNat % 8))) (all ((a - p).toNat / 8) (by omega))
  rw [word, word, byt_read _ _ _ k, byt_read _ _ _ k, UInt64.add_assoc, ← UInt64.ofNat_add, Nat.div_add_mod, UInt64.ofNat_toNat, UInt64.add_comm p, UInt64.sub_add_cancel] at this
  exact this
private theorem runw_read (s : SvmState) (p k : UInt64) (l) (h : k.toNat % 8 = 0) (m : small l) : (runw s p l).readU64 (p + k) = gotw (k.toNat / 8) (word s p (k.toNat / 8)) l := by
  have := k.toNat_lt
  rw [← runw_word _ _ _ _ (by omega) m, word]; congr 1
  rw [show 8 * (k.toNat / 8) = k.toNat by omega, UInt64.ofNat_toNat]
private theorem runw_runw (s : SvmState) (p : UInt64) (l l') : runw (runw s p l) p l' = runw s p (l ++ l') := by
  induction l generalizing s with
  | nil => rfl
  | cons w l ih => exact ih _
private def set8 (i : UInt64) (v : UInt8) (w : UInt64) : UInt64 := (w &&& ~~~((255 : UInt64) <<< (8 * i))) ||| v.toUInt64 <<< (8 * i)
private def set32 (i : UInt64) (v : UInt32) (w : UInt64) : UInt64 := (w &&& ~~~((0xFFFFFFFF : UInt64) <<< (8 * i))) ||| v.toUInt64 <<< (8 * i)
private theorem byt_set8 (i : UInt64) (v : UInt8) (w k : UInt64) (hi : i.toNat < 8) (hk : k.toNat < 8) :
    byt (set8 i v w) k = if k.toNat = i.toNat then v else byt w k := by
  have m : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; change 8 * i.toNat % 2 ^ 64 = _; omega
  have a (h : ¬ k.toNat < i.toNat) : (UInt64.ofNat (k.toNat - i.toNat)).toNat = k.toNat - i.toNat := by rw [UInt64.toNat_ofNat']; omega
  rw [set8, byt_or, byt_and, byt_not _ _ hk, byt_shl _ _ _ hk (by omega), byt_shl _ _ _ hk (by omega), m, Nat.mul_div_cancel_left _ (by decide)]
  split
  · rw [ite_eq_right (by omega)]; exact (UInt8.or_zero ..).trans (UInt8.and_neg_one ..)
  · rename_i h
    rw [byt_u8 _ _ (by rw [a h]; omega), a h]
    split
    · rename_i c
      have c : k.toNat = i.toNat := by omega
      rw [ite_eq_left c, UInt64.toNat_inj.mp (show (UInt64.ofNat (k.toNat - i.toNat)).toNat = (0 : UInt64).toNat by rw [a h, c, Nat.sub_self]; rfl)]
      exact (congrArg (· ||| v) (UInt8.and_zero ..)).trans (UInt8.zero_or ..)
    · rename_i c
      rw [ite_eq_right (by omega), show byt 255 (UInt64.ofNat (k.toNat - i.toNat)) = 0 from by
        refine (byt_u8 255 _ (by rw [a h]; omega)).trans (ite_eq_right (by rw [a h]; exact c))]
      exact (UInt8.or_zero ..).trans (UInt8.and_neg_one ..)
private theorem byt_set32 (i : UInt64) (v : UInt32) (w k : UInt64) (hi : i = 0 ∨ i = 4) (hk : k.toNat < 8) :
    byt (set32 i v w) k = if i.toNat ≤ k.toNat ∧ k.toNat < i.toNat + 4 then byt v.toUInt64 (UInt64.ofNat (k.toNat - i.toNat)) else byt w k := by
  have f (x : UInt8) : (x &&& ~~~(255 : UInt8)) = 0 := UInt8.and_zero ..
  have g (x : UInt8) : (x &&& ~~~(0 : UInt8)) = x := UInt8.and_neg_one ..
  rw [set32, byt_or, byt_and, byt_not _ _ hk]
  revert k
  rcases hi with rfl | rfl
  · refine eight ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    iterate 4 rw [byt_shl _ _ _ (by decide) (by decide), ite_eq_right (by decide), byt_shl _ _ _ (by decide) (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]; exact (congrArg (· ||| _) (f _)).trans (UInt8.zero_or ..)
    iterate 4 rw [byt_shl _ _ _ (by decide) (by decide), ite_eq_right (by decide), byt_shl _ _ _ (by decide) (by decide), ite_eq_right (by decide), ite_eq_right (by decide), byt_u32 _ _ (by decide)]; exact (UInt8.or_zero ..).trans (g _)
  · refine eight ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    iterate 4 rw [byt_shl _ _ _ (by decide) (by decide), ite_eq_left (by decide), byt_shl _ _ _ (by decide) (by decide), ite_eq_left (by decide), ite_eq_right (by decide)]; exact (UInt8.or_zero ..).trans (g _)
    iterate 4 rw [byt_shl _ _ _ (by decide) (by decide), ite_eq_right (by decide), byt_shl _ _ _ (by decide) (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]; exact (congrArg (· ||| _) (f _)).trans (UInt8.zero_or ..)
/-- A state is known by its bytes, counted from any `q`. -/
private theorem state_eq {s t : SvmState} {q : UInt64} (r : s = { t with mem := s.mem }) (h : ∀ k, s.mem (q + k) = t.mem (q + k)) : s = t := by
  rw [r]; congr 1; funext a
  have := h (a - q)
  rwa [UInt64.add_comm q, UInt64.sub_add_cancel] at this
private theorem parts (p k : UInt64) : p + k = p + UInt64.ofNat (8 * (k.toNat / 8)) + UInt64.ofNat (k.toNat % 8) := by
  rw [UInt64.add_assoc, ← UInt64.ofNat_add, Nat.div_add_mod, UInt64.ofNat_toNat]
private theorem store64 (s : SvmState) (p k v : UInt64) (h : k.toNat % 8 = 0) : s.writeU64 (p + k) v = runw s p [(k.toNat / 8, fun _ => v)] := by
  rw [parts p k, h]; exact congrArg (s.writeU64 · v) (UInt64.add_zero _)
private theorem store8 (s : SvmState) (p k : UInt64) (v : UInt8) : s.writeU8 (p + k) v = runw s p [(k.toNat / 8, set8 (UInt64.ofNat (k.toNat % 8)) v)] := by
  have i : (UInt64.ofNat (k.toNat % 8)).toNat < 8 := by rw [UInt64.toNat_ofNat']; omega
  rw [parts p k]
  refine state_eq (q := p + UInt64.ofNat (8 * (k.toNat / 8))) rfl fun j => ?_
  rw [runw, runw, mem_put]
  change (if _ == _ then _ else _) = _
  rw [show ∀ x y : UInt64, (if (x == y) = true then v else s.mem x) = if x = y then v else s.mem x from fun x y => by simp only [beq_iff_eq]]
  simp only [UInt64.add_right_inj]
  simp only [← UInt64.toNat_inj]
  split
  · rename_i h; rw [ite_eq_left (by omega), byt_set8 _ _ _ _ i (by omega), ite_eq_left h]
  · rename_i h
    split
    · rename_i l; rw [byt_set8 _ _ _ _ i l, ite_eq_right h, word, byt_read _ _ _ l]
    · rfl
private theorem store32 (s : SvmState) (p k : UInt64) (v : UInt32) (h : k.toNat % 8 = 0 ∨ k.toNat % 8 = 4) :
    s.writeU32 (p + k) v = runw s p [(k.toNat / 8, set32 (UInt64.ofNat (k.toNat % 8)) v)] := by
  rw [parts p k]
  refine state_eq (q := p + UInt64.ofNat (8 * (k.toNat / 8))) rfl fun j => ?_
  rw [runw, runw, mem_put, put32, puts_mem]
  by_cases l : j.toNat < 8
  · rw [ite_eq_left l, word, byt_set32 _ _ _ _ (by rcases h with h | h <;> rw [h] <;> decide) l, byt_read _ _ _ l]
    revert j
    rcases h with h | h <;> rw [h] <;> exact eight ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right l]
    rcases h with h | h <;> rw [h]
    · have n (a : UInt64) (hj : a.toNat < 8) : ¬ j.toNat = a.toNat := by omega
      simp only [got, n (UInt64.ofNat 0) (by decide), n (UInt64.ofNat 0 + 1) (by decide), n (UInt64.ofNat 0 + 2) (by decide), n (UInt64.ofNat 0 + 3) (by decide), ite_false]
    · have n (a : UInt64) (hj : a.toNat < 8) : ¬ j.toNat = a.toNat := by omega
      simp only [got, n (UInt64.ofNat 4) (by decide), n (UInt64.ofNat 4 + 1) (by decide), n (UInt64.ofNat 4 + 2) (by decide), n (UInt64.ofNat 4 + 3) (by decide), ite_false]
/-- The first field of a table entry: its address ends with a product, not with a number. -/
private theorem store64m (s : SvmState) (p i c v : UInt64) : s.writeU64 (p + i * c) v = runw s (p + i * c) [(0, fun _ => v)] := by
  have := store64 s (p + i * c) 0 v rfl; rwa [UInt64.add_zero] at this
private theorem store32m (s : SvmState) (p i c : UInt64) (v : UInt32) : s.writeU32 (p + i * c) v = runw s (p + i * c) [(0, set32 0 v)] := by
  have := store32 s (p + i * c) 0 v (by decide); rwa [UInt64.add_zero] at this
private theorem store8m (s : SvmState) (p i c : UInt64) (v : UInt8) : s.writeU8 (p + i * c) v = runw s (p + i * c) [(0, set8 0 v)] := by
  have := store8 s (p + i * c) 0 v; rwa [UInt64.add_zero] at this
/-- Zeros in `n` words. -/
private def fill (s : SvmState) (p o : UInt64) : Nat → SvmState
  | 0 => s
  | n + 1 => fill (s.writeU64 (p + o) 0) p (o + 8) n
private theorem fills (n : Nat) (s : SvmState) (p o w : UInt64) (h : w.toNat = n) : CPI.zeroWords p o w s = .ok () (fill s p o n) := by
  induction n generalizing s o w with
  | zero => obtain rfl : w = 0 := UInt64.toNat_inj.mp h
            unfold CPI.zeroWords; rfl
  | succ n ih =>
    have z : ¬ (w == 0) = true := fun e => by rw [beq_iff_eq.mp e] at h; exact absurd h (Nat.succ_ne_zero n).symm
    have l : (w - 1).toNat = n := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by change 1 ≤ _; omega))]; change w.toNat - 1 = n; omega
    unfold CPI.zeroWords
    rw [dite_eq_right z]
    exact ih _ _ _ l
private theorem run_fill {β : Type} {s : SvmState} {p o w : UInt64} {f : Unit → SolanaM β} (n : Nat) (h : w.toNat = n) : At (CPI.zeroWords p o w >>= f) s = At (f ()) (fill s p o n) := by
  change SolanaM.bind _ f s = _
  unfold SolanaM.bind; rw [fills n _ _ _ _ h]
private theorem last_fill {s : SvmState} {p o w : UInt64} (n : Nat) (h : w.toNat = n) : At (CPI.zeroWords p o w) s = .ok () (fill s p o n) := fills n _ _ _ _ h
private theorem ends_in {β : Type} {a b : β} {s s' : SvmState} (e : s = s') (g : SvmStep.ok a s' = SvmStep.ok b s') : SvmStep.ok a s = SvmStep.ok b s' := by rw [e]; exact g
private theorem runs_in {β : Type} {m n : SolanaM β} {s s' : SvmState} (e : s = s') (g : At m s' = At n s') : At m s = At n s' := by rw [e]; exact g
-- Runs of stores to one place after another: word by word, and byte by byte where a word is written differently.
end Stores
end PortEq
local syntax "port_words" : tactic
local macro_rules | `(tactic| port_words) => `(tactic| (
  refine PortEq.stores_same (by first | with_reducible rfl | port_words) (by simp only [PortEq.small]; decide) (by simp only [PortEq.small]; decide) ?_
  simp only [PortEq.agreew, PortEq.gotw, List.cons_append, List.nil_append, Nat.reduceEqDiff, reduceIte, true_and, and_true]
  repeat' apply And.intro
  all_goals first | with_reducible rfl | (refine PortEq.bytes_eq ?_; simp (config := {decide := true}) only [PortEq.byt_set8, PortEq.byt_set32, PortEq.word, PortEq.byt_or, PortEq.byt_and, PortEq.byt_not, PortEq.byt_shl, PortEq.byt_u8,
    PortEq.byt_u32, PortEq.byt_read, PortEq.byt_read32, PortEq.byt_num, PortEq.byt_low, PortEq.byt_high, LeanSVM.SvmState.readU8, UInt64.reduceToNat, UInt64.toNat_shiftLeft, UInt64.toNat_mul, Nat.reduceShiftLeft, Nat.reduceSub, Nat.reduceLT, UInt64.add_assoc, UInt64.reduceAdd,
    UInt64.add_zero, UInt64.reduceOfNat, UInt8.reduceOfNat, Nat.reduceMul, Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, PortEq.and_ff, PortEq.and_not_ff, PortEq.and_not_zero, UInt8.and_zero, UInt8.or_zero, UInt8.zero_or, reduceIte, true_and, and_true])))
local macro "port_stores" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp (config := {decide := true}) only [PortEq.fill, PortEq.store64, PortEq.store32, PortEq.store8, PortEq.store64m, PortEq.store32m, PortEq.store8m, PortEq.runw_runw, PortEq.runw_read, PortEq.small, PortEq.gotw, List.cons_append, List.nil_append, UInt64.reduceToNat, UInt64.reduceAdd, Nat.reduceDiv, Nat.reduceMod,
    Nat.reduceEqDiff, reduceIte, UInt64.reduceOfNat, $ls,*]
  port_words))

namespace Percolator.GovernanceModule
open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Verify
open LeanSVM.Verify.DslGenericEntry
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
  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.handleInitGovRealm, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.initRealmQ, Percolator.GovernanceModule.Dsl.initCursor, Percolator.GovernanceModule.Dsl.initPeriodQ, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.recQ, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
  refine PortEq.both_call (fun _ _ => ?_)
  refine PortEq.to_right (PortEq.last_is (by simp -zeta only; rfl)) ?_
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
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      extract_lets +onlyGivenNames -merge j0
      subst j0
      refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkRec, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.to_left PortEq.run_check ?_
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.to_right PortEq.run_check ?_
      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
      ·
        refine PortEq.to_right PortEq.run_assoc ?_
        refine PortEq.both_call (fun _ _ => ?_)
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
            refine PortEq.both_call (fun _ _ => ?_)
            refine PortEq.to_left PortEq.run_check ?_
            refine PortEq.to_right PortEq.run_check ?_
            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
            ·
              refine PortEq.both_call (fun _ _ => ?_)
              refine PortEq.to_left PortEq.run_check ?_
              refine PortEq.to_right PortEq.run_check ?_
              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
              ·
                refine PortEq.both_call (fun _ _ => ?_)
                refine PortEq.both_call (fun _ _ => ?_)
                refine PortEq.both_call (fun _ _ => ?_)
                refine PortEq.to_right PortEq.run_u64 ?_
                refine PortEq.to_right PortEq.check_prop ?_
                refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.arg, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                refine PortEq.to_left PortEq.run_u64 ?_
                refine PortEq.to_left PortEq.check_prop ?_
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
  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.handleCreateProposal, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.recQ, Percolator.GovernanceModule.Dsl.sizedQ, Percolator.GovernanceModule.Dsl.createCursor, Percolator.GovernanceModule.Dsl.createArgsQ, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
  refine PortEq.both_call (fun _ _ => ?_)
  refine PortEq.to_right (PortEq.last_is (by simp -zeta only; rfl)) ?_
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
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      extract_lets +onlyGivenNames -merge j0
      subst j0
      refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkRec, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.to_left PortEq.run_check ?_
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.to_right PortEq.run_check ?_
      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
      ·
        refine PortEq.to_right PortEq.run_assoc ?_
        refine PortEq.both_call (fun _ _ => ?_)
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
            refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkSized, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
            refine PortEq.to_right PortEq.run_assoc ?_
            refine PortEq.both_call (fun _ _ => ?_)
            refine PortEq.to_right PortEq.run_assoc ?_
            refine PortEq.both_call (fun _ _ => ?_)
            refine PortEq.to_left PortEq.run_check ?_
            refine PortEq.to_right PortEq.run_assoc ?_
            refine PortEq.to_right PortEq.run_check ?_
            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
            ·
              refine PortEq.to_right PortEq.run_assoc ?_
              refine PortEq.both_call (fun _ _ => ?_)
              refine PortEq.to_left PortEq.run_check ?_
              refine PortEq.to_right PortEq.run_assoc ?_
              refine PortEq.to_right PortEq.run_check ?_
              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
              ·
                refine PortEq.to_right PortEq.run_assoc ?_
                refine PortEq.both_call (fun _ _ => ?_)
                refine PortEq.to_left PortEq.run_check ?_
                refine PortEq.to_right PortEq.run_check ?_
                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                ·
                  refine PortEq.both_call (fun _ _ => ?_)
                  refine PortEq.to_left PortEq.run_check ?_
                  refine PortEq.to_right PortEq.run_check ?_
                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                  ·
                    refine PortEq.both_call (fun _ _ => ?_)
                    refine PortEq.both_call (fun _ _ => ?_)
                    refine PortEq.to_left PortEq.run_check ?_
                    refine PortEq.to_right PortEq.run_check ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      refine Eq.symm ?_
                      extract_lets +onlyGivenNames -merge j1 j2
                      refine Eq.symm ?_
                      subst j1
                      subst j2
                      refine PortEq.to_left (PortEq.run_u32_0 (by decide)) ?_
                      refine PortEq.to_left PortEq.run_check ?_
                      refine PortEq.to_left (PortEq.ite_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                      refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.GovProposal.get_magic, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                      refine PortEq.to_right (PortEq.run_u32_0 (by decide)) ?_
                      refine PortEq.to_right PortEq.run_check ?_
                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                      ·
                        refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                        refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.pubkeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                        refine PortEq.to_left PortEq.run_assoc ?_
                        refine PortEq.to_left PortEq.run_raw64 ?_
                        refine PortEq.to_left PortEq.run_assoc ?_
                        refine PortEq.to_left PortEq.run_raw64 ?_
                        refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.GovRealm.require_mint, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                        refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                        refine PortEq.to_right PortEq.run_assoc ?_
                        refine PortEq.both_call (fun _ _ => ?_)
                        refine PortEq.to_left PortEq.run_check ?_
                        refine PortEq.to_right PortEq.run_check ?_
                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                        ·
                          refine PortEq.both_call (fun _ _ => ?_)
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
                              refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.argByteAt, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                              refine PortEq.to_left PortEq.run_u8 ?_
                              refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.argByteAt, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                              refine PortEq.to_left PortEq.run_u8 ?_
                              refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.arg, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                              refine PortEq.to_left PortEq.run_u64 ?_
                              extract_lets +onlyGivenNames -merge j3 j4
                              subst j3
                              subst j4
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
  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.handleCastVote, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.recQ, Percolator.GovernanceModule.Dsl.voteSignerQ, Percolator.GovernanceModule.Dsl.voteTallyQ, Percolator.GovernanceModule.Dsl.voteArgsQ, Percolator.GovernanceModule.Dsl.voteCursor, Percolator.GovernanceModule.Dsl.sizedQ, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.addQ, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
  refine PortEq.both_call (fun _ _ => ?_)
  refine PortEq.to_right (PortEq.last_is (by simp -zeta only; rfl)) ?_
  refine PortEq.to_left PortEq.check_prop ?_
  refine PortEq.to_right PortEq.check_prop ?_
  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
  ·
    refine PortEq.both_call (fun _ _ => ?_)
    refine PortEq.both_call (fun _ _ => ?_)
    refine PortEq.both_call (fun _ _ => ?_)
    extract_lets +onlyGivenNames -merge j0
    subst j0
    refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkRec, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
    refine PortEq.to_right PortEq.run_assoc ?_
    refine PortEq.both_call (fun _ _ => ?_)
    refine PortEq.to_right PortEq.run_assoc ?_
    refine PortEq.both_call (fun _ _ => ?_)
    refine PortEq.to_left PortEq.run_check ?_
    refine PortEq.to_right PortEq.run_assoc ?_
    refine PortEq.to_right PortEq.run_check ?_
    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
    ·
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.both_call (fun _ _ => ?_)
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
          refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkRec, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
          refine PortEq.to_right PortEq.run_assoc ?_
          refine PortEq.both_call (fun _ _ => ?_)
          refine PortEq.to_right PortEq.run_assoc ?_
          refine PortEq.both_call (fun _ _ => ?_)
          refine PortEq.to_left PortEq.run_check ?_
          refine PortEq.to_right PortEq.run_assoc ?_
          refine PortEq.to_right PortEq.run_check ?_
          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
          ·
            refine PortEq.to_right PortEq.run_assoc ?_
            refine PortEq.both_call (fun _ _ => ?_)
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
                refine PortEq.both_call (fun _ _ => ?_)
                refine PortEq.both_call (fun _ _ => ?_)
                refine PortEq.to_left PortEq.run_check ?_
                refine PortEq.to_right PortEq.run_check ?_
                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                ·
                  refine PortEq.both_call (fun _ _ => ?_)
                  refine PortEq.to_left PortEq.run_check ?_
                  refine PortEq.to_right PortEq.run_check ?_
                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                  ·
                    refine PortEq.both_call (fun _ _ => ?_)
                    refine PortEq.to_left PortEq.run_check ?_
                    refine PortEq.to_right PortEq.run_check ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      refine Eq.symm ?_
                      extract_lets +onlyGivenNames -merge j1 j2 j3
                      refine Eq.symm ?_
                      subst j1
                      subst j2
                      subst j3
                      refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.AccountView.requireNonDup, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                      refine PortEq.to_left PortEq.run_assoc ?_
                      refine PortEq.to_left PortEq.run_raw8 ?_
                      refine PortEq.to_left PortEq.run_check ?_
                      refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkSized, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                      refine PortEq.to_right PortEq.run_assoc ?_
                      refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.AccountView.requireNonDup, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                      refine PortEq.to_right PortEq.run_assoc ?_
                      refine PortEq.to_right PortEq.run_raw8 ?_
                      refine PortEq.to_right PortEq.run_check ?_
                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                      ·
                        refine PortEq.to_right PortEq.run_assoc ?_
                        refine PortEq.both_call (fun _ _ => ?_)
                        refine PortEq.to_left PortEq.run_check ?_
                        refine PortEq.to_right PortEq.run_assoc ?_
                        refine PortEq.to_right PortEq.run_check ?_
                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                        ·
                          refine PortEq.to_right PortEq.run_assoc ?_
                          refine PortEq.both_call (fun _ _ => ?_)
                          refine PortEq.to_left PortEq.run_check ?_
                          refine PortEq.to_right PortEq.run_assoc ?_
                          refine PortEq.to_right PortEq.run_check ?_
                          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                          ·
                            refine PortEq.to_right PortEq.run_assoc ?_
                            refine PortEq.both_call (fun _ _ => ?_)
                            refine PortEq.to_left PortEq.run_check ?_
                            refine PortEq.to_right PortEq.run_check ?_
                            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                            ·
                              refine PortEq.both_call (fun _ _ => ?_)
                              refine PortEq.to_left PortEq.run_check ?_
                              refine PortEq.to_right PortEq.run_check ?_
                              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                              ·
                                refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                                refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.require_owner, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                                refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                                refine PortEq.to_right PortEq.run_assoc ?_
                                refine PortEq.both_call (fun _ _ => ?_)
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
                                  refine PortEq.both_call (fun _ _ => ?_)
                                  refine PortEq.both_call (fun _ _ => ?_)
                                  refine PortEq.both_call (fun _ _ => ?_)
                                  refine PortEq.to_left PortEq.run_check ?_
                                  refine PortEq.to_right PortEq.run_check ?_
                                  refine PortEq.to_right (PortEq.ite_is (by simp -zeta only [Percolator.GovernanceModule.VoteRecord.magicOff, UInt64.add_zero]; rfl)) ?_
                                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                  ·
                                    extract_lets +onlyGivenNames -merge j4
                                    subst j4
                                    refine Eq.symm ?_
                                    extract_lets +onlyGivenNames -merge j5
                                    refine Eq.symm ?_
                                    subst j5
                                    refine PortEq.to_right PortEq.run_check ?_
                                    refine PortEq.to_right (PortEq.ite_is (by simp -zeta only [Percolator.GovernanceModule.VoteRecord.magicOff, UInt64.add_zero]; rfl)) ?_
                                    refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                                    refine PortEq.to_left PortEq.run_assoc ?_
                                    refine PortEq.to_left PortEq.run_check ?_
                                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                    ·
                                      refine PortEq.to_left PortEq.run_assoc ?_
                                      refine PortEq.to_left PortEq.check_prop ?_
                                      refine PortEq.to_right PortEq.check_prop ?_
                                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                      ·
                                        refine PortEq.to_left PortEq.run_assoc ?_
                                        refine PortEq.to_left PortEq.check_prop ?_
                                        refine PortEq.to_right PortEq.check_prop ?_
                                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                        ·
                                          refine PortEq.both_call (fun _ _ => ?_)
                                          extract_lets +onlyGivenNames -merge j6 j7
                                          subst j6
                                          subst j7
                                          refine PortEq.both_call (fun _ _ => ?_)
                                          refine PortEq.both_call (fun _ _ => ?_)
                                          refine PortEq.both_call (fun _ _ => ?_)
                                          refine PortEq.both_call (fun _ _ => ?_)
                                          refine PortEq.both_call (fun _ _ => ?_)
                                          refine PortEq.both_call (fun _ _ => ?_)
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
  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.handleCloseVoteEscrow, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.escrowCloseCursor, Percolator.GovernanceModule.Dsl.recQ, Percolator.GovernanceModule.Dsl.escrowCloseQ, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
  refine PortEq.both_call (fun _ _ => ?_)
  refine PortEq.to_right (PortEq.last_is (by simp -zeta only; rfl)) ?_
  refine PortEq.to_left PortEq.check_prop ?_
  refine PortEq.to_right PortEq.check_prop ?_
  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
  ·
    refine PortEq.both_call (fun _ _ => ?_)
    refine PortEq.both_call (fun _ _ => ?_)
    extract_lets +onlyGivenNames -merge j0
    subst j0
    refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkRec, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
    refine PortEq.to_right PortEq.run_assoc ?_
    refine PortEq.both_call (fun _ _ => ?_)
    refine PortEq.to_right PortEq.run_assoc ?_
    refine PortEq.both_call (fun _ _ => ?_)
    refine PortEq.to_left PortEq.run_check ?_
    refine PortEq.to_right PortEq.run_assoc ?_
    refine PortEq.to_right PortEq.run_check ?_
    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
    ·
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.both_call (fun _ _ => ?_)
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
          refine PortEq.both_call (fun _ _ => ?_)
          refine PortEq.both_call (fun _ _ => ?_)
          refine PortEq.to_left PortEq.run_check ?_
          refine PortEq.to_right PortEq.run_check ?_
          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
          ·
            refine PortEq.both_call (fun _ _ => ?_)
            refine PortEq.to_left PortEq.run_check ?_
            refine PortEq.to_right PortEq.run_check ?_
            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
            ·
              refine Eq.symm ?_
              extract_lets +onlyGivenNames -merge j1
              refine Eq.symm ?_
              subst j1
              refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
              refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.pubkeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
              refine PortEq.to_left PortEq.run_assoc ?_
              refine PortEq.to_left PortEq.run_raw64 ?_
              refine PortEq.to_left PortEq.run_assoc ?_
              refine PortEq.to_left PortEq.run_raw64 ?_
              refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.require_owner, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
              refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
              refine PortEq.to_right PortEq.run_assoc ?_
              refine PortEq.both_call (fun _ _ => ?_)
              refine PortEq.to_left PortEq.run_check ?_
              refine PortEq.to_right PortEq.run_check ?_
              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
              ·
                refine PortEq.to_left PortEq.run_u64 ?_
                refine PortEq.to_left PortEq.run_u64 ?_
                refine PortEq.both_call (fun _ _ => ?_)
                refine PortEq.to_left PortEq.run_check ?_
                refine PortEq.to_right PortEq.run_check ?_
                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                ·
                  refine PortEq.to_left PortEq.check_prop ?_
                  refine PortEq.to_right PortEq.check_prop ?_
                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                  ·
                    extract_lets +onlyGivenNames -merge j2
                    subst j2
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
  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.handleCloseVoteRecord, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.recQ, Percolator.GovernanceModule.Dsl.propStateQ, Percolator.GovernanceModule.Dsl.recordSignerQ, Percolator.GovernanceModule.Dsl.liveVoteQ, Percolator.GovernanceModule.Dsl.recordCloseCursor, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
  refine PortEq.both_call (fun _ _ => ?_)
  refine PortEq.to_right (PortEq.last_is (by simp -zeta only; rfl)) ?_
  refine PortEq.to_left PortEq.check_prop ?_
  refine PortEq.to_right PortEq.check_prop ?_
  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
  ·
    refine PortEq.both_call (fun _ _ => ?_)
    refine PortEq.both_call (fun _ _ => ?_)
    refine PortEq.both_call (fun _ _ => ?_)
    extract_lets +onlyGivenNames -merge j0
    subst j0
    refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkRec, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
    refine PortEq.to_right PortEq.run_assoc ?_
    refine PortEq.both_call (fun _ _ => ?_)
    refine PortEq.to_right PortEq.run_assoc ?_
    refine PortEq.both_call (fun _ _ => ?_)
    refine PortEq.to_left PortEq.run_check ?_
    refine PortEq.to_right PortEq.run_assoc ?_
    refine PortEq.to_right PortEq.run_check ?_
    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
    ·
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.both_call (fun _ _ => ?_)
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
          refine PortEq.both_call (fun _ _ => ?_)
          refine PortEq.both_call (fun _ _ => ?_)
          refine PortEq.both_call (fun _ _ => ?_)
          refine PortEq.both_call (fun _ _ => ?_)
          refine PortEq.to_left PortEq.run_check ?_
          refine PortEq.to_right PortEq.run_check ?_
          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
          ·
            refine PortEq.both_call (fun _ _ => ?_)
            refine PortEq.to_left PortEq.run_check ?_
            refine PortEq.to_right PortEq.run_check ?_
            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
            ·
              refine Eq.symm ?_
              extract_lets +onlyGivenNames -merge j1 j2
              refine Eq.symm ?_
              subst j1
              subst j2
              refine PortEq.both_call (fun _ _ => ?_)
              refine PortEq.both_call (fun _ _ => ?_)
              refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.branch, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
              refine Eq.symm ?_
              extract_lets +onlyGivenNames -merge j3
              refine Eq.symm ?_
              subst j3
              refine Eq.symm ?_
              extract_lets +onlyGivenNames -merge j4
              refine Eq.symm ?_
              subst j4
              refine Eq.symm ?_
              extract_lets +onlyGivenNames -merge j5
              refine Eq.symm ?_
              refine PortEq.via_left (k := j5) (fun _ _ => ?_) ?_
              ·
                simp -zeta only [j5]
                extract_lets +onlyGivenNames -merge j6 j7 j8
                subst j6
                subst j7
                subst j8
                refine Eq.symm ?_
                extract_lets +onlyGivenNames -merge j9 j10
                refine Eq.symm ?_
                subst j9
                subst j10
                refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                refine PortEq.to_left PortEq.run_assoc ?_
                refine PortEq.both_call (fun _ _ => ?_)
                refine PortEq.to_left PortEq.run_assoc ?_
                refine PortEq.to_left PortEq.run_check ?_
                refine PortEq.to_right PortEq.run_check ?_
                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                ·
                  refine PortEq.to_left PortEq.run_pure ?_
                  refine PortEq.to_right PortEq.run_ite ?_
                  extract_lets +onlyGivenNames -merge j11
                  subst j11
                  refine PortEq.to_left PortEq.run_ite ?_
                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                  ·
                    refine PortEq.both_call (fun _ _ => ?_)
                    refine PortEq.to_left PortEq.run_u64 ?_
                    refine PortEq.to_left PortEq.run_u64 ?_
                    refine PortEq.to_left PortEq.run_u64 ?_
                    refine PortEq.both_call (fun _ _ => ?_)
                    refine Eq.symm ?_
                    extract_lets +onlyGivenNames -merge j12
                    refine Eq.symm ?_
                    subst j12
                    refine PortEq.to_left PortEq.run_check ?_
                    refine PortEq.to_right PortEq.run_check ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      refine PortEq.both_call (fun _ _ => ?_)
                      rfl
                    ·
                      rfl
                  ·
                    refine PortEq.to_left PortEq.run_check ?_
                    refine PortEq.to_right PortEq.run_check ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      refine PortEq.both_call (fun _ _ => ?_)
                      rfl
                    ·
                      rfl
                ·
                  rfl
              clear_value j5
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
  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.handleCloseProposal, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.recQ, Percolator.GovernanceModule.Dsl.propCloseCursor, Percolator.GovernanceModule.Dsl.propCloseQ, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
  refine PortEq.both_call (fun _ _ => ?_)
  refine PortEq.to_right (PortEq.last_is (by simp -zeta only; rfl)) ?_
  refine PortEq.to_left PortEq.check_prop ?_
  refine PortEq.to_right PortEq.check_prop ?_
  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
  ·
    refine PortEq.both_call (fun _ _ => ?_)
    refine PortEq.both_call (fun _ _ => ?_)
    extract_lets +onlyGivenNames -merge j0
    subst j0
    refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.AccountView.requireNonDup, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
    refine PortEq.to_left PortEq.run_assoc ?_
    refine PortEq.to_left PortEq.run_raw8 ?_
    refine PortEq.to_left PortEq.run_check ?_
    refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkRec, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
    refine PortEq.to_right PortEq.run_assoc ?_
    refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.AccountView.requireNonDup, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
    refine PortEq.to_right PortEq.run_assoc ?_
    refine PortEq.to_right PortEq.run_raw8 ?_
    refine PortEq.to_right PortEq.run_check ?_
    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
    ·
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.to_left PortEq.run_check ?_
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.to_right PortEq.run_check ?_
      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
      ·
        refine PortEq.to_right PortEq.run_assoc ?_
        refine PortEq.both_call (fun _ _ => ?_)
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
            refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.AccountView.requireNonDup, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
            refine PortEq.to_left PortEq.run_assoc ?_
            refine PortEq.to_left PortEq.run_raw8 ?_
            refine PortEq.to_left PortEq.run_check ?_
            refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkRec, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
            refine PortEq.to_right PortEq.run_assoc ?_
            refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.AccountView.requireNonDup, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
            refine PortEq.to_right PortEq.run_assoc ?_
            refine PortEq.to_right PortEq.run_raw8 ?_
            refine PortEq.to_right PortEq.run_check ?_
            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
            ·
              refine PortEq.to_right PortEq.run_assoc ?_
              refine PortEq.both_call (fun _ _ => ?_)
              refine PortEq.to_left PortEq.run_check ?_
              refine PortEq.to_right PortEq.run_assoc ?_
              refine PortEq.to_right PortEq.run_check ?_
              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
              ·
                refine PortEq.to_right PortEq.run_assoc ?_
                refine PortEq.both_call (fun _ _ => ?_)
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
                    refine PortEq.both_call (fun _ _ => ?_)
                    refine PortEq.to_left PortEq.run_check ?_
                    refine PortEq.to_right PortEq.run_check ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      refine Eq.symm ?_
                      extract_lets +onlyGivenNames -merge j1 j2
                      refine Eq.symm ?_
                      subst j1
                      subst j2
                      refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                      refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.pubkeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                      refine PortEq.to_left PortEq.run_assoc ?_
                      refine PortEq.to_left PortEq.run_raw64 ?_
                      refine PortEq.to_left PortEq.run_assoc ?_
                      refine PortEq.to_left PortEq.run_raw64 ?_
                      refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.GovProposal.require_realm, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                      refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                      refine PortEq.to_right PortEq.run_assoc ?_
                      refine PortEq.both_call (fun _ _ => ?_)
                      refine PortEq.to_left PortEq.run_check ?_
                      refine PortEq.to_right PortEq.run_check ?_
                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                      ·
                        refine PortEq.to_left PortEq.run_u8 ?_
                        refine PortEq.to_left PortEq.run_u8 ?_
                        refine PortEq.to_left PortEq.run_u64 ?_
                        refine PortEq.to_left PortEq.run_u64 ?_
                        refine PortEq.both_call (fun _ _ => ?_)
                        refine PortEq.both_call (fun _ _ => ?_)
                        refine PortEq.to_left PortEq.run_check ?_
                        refine PortEq.to_right PortEq.run_check ?_
                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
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
  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.lockPrefix, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.recQ, Percolator.GovernanceModule.Dsl.lockCursor, Percolator.GovernanceModule.Dsl.lockArgsQ, Percolator.GovernanceModule.Dsl.sizedQ, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.addQ, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
  refine PortEq.both_call (fun _ _ => ?_)
  refine PortEq.to_right (PortEq.last_is (by simp -zeta only; rfl)) ?_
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
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      extract_lets +onlyGivenNames -merge j0
      subst j0
      refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkRec, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.to_left PortEq.run_check ?_
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.to_right PortEq.run_check ?_
      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
      ·
        refine PortEq.to_right PortEq.run_assoc ?_
        refine PortEq.both_call (fun _ _ => ?_)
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
            refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkSized, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
            refine PortEq.to_right PortEq.run_assoc ?_
            refine PortEq.both_call (fun _ _ => ?_)
            refine PortEq.to_right PortEq.run_assoc ?_
            refine PortEq.both_call (fun _ _ => ?_)
            refine PortEq.to_left PortEq.run_check ?_
            refine PortEq.to_right PortEq.run_assoc ?_
            refine PortEq.to_right PortEq.run_check ?_
            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
            ·
              refine PortEq.to_right PortEq.run_assoc ?_
              refine PortEq.both_call (fun _ _ => ?_)
              refine PortEq.to_left PortEq.run_check ?_
              refine PortEq.to_right PortEq.run_assoc ?_
              refine PortEq.to_right PortEq.run_check ?_
              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
              ·
                refine PortEq.to_right PortEq.run_assoc ?_
                refine PortEq.both_call (fun _ _ => ?_)
                refine PortEq.to_left PortEq.run_check ?_
                refine PortEq.to_right PortEq.run_check ?_
                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                ·
                  refine PortEq.both_call (fun _ _ => ?_)
                  refine PortEq.both_call (fun _ _ => ?_)
                  refine PortEq.both_call (fun _ _ => ?_)
                  refine PortEq.both_call (fun _ _ => ?_)
                  refine PortEq.to_left PortEq.run_check ?_
                  refine PortEq.to_right PortEq.run_check ?_
                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                  ·
                    refine PortEq.both_call (fun _ _ => ?_)
                    refine PortEq.both_call (fun _ _ => ?_)
                    refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                    refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.pubkeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                    refine PortEq.to_left PortEq.run_assoc ?_
                    refine PortEq.to_left PortEq.run_raw64 ?_
                    refine PortEq.to_left PortEq.run_assoc ?_
                    refine PortEq.to_left PortEq.run_raw64 ?_
                    refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.GovRealm.require_mint, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                    refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                    refine PortEq.to_right PortEq.run_assoc ?_
                    refine PortEq.both_call (fun _ _ => ?_)
                    refine PortEq.to_left PortEq.run_check ?_
                    refine PortEq.to_right PortEq.run_check ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                      refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.pubkeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                      refine PortEq.to_left PortEq.run_assoc ?_
                      refine PortEq.to_left PortEq.run_raw64 ?_
                      refine PortEq.to_left PortEq.run_assoc ?_
                      refine PortEq.to_left PortEq.run_raw64 ?_
                      refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.GovRealm.require_escrowVault, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                      refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                      refine PortEq.to_right PortEq.run_assoc ?_
                      refine PortEq.both_call (fun _ _ => ?_)
                      refine PortEq.to_left PortEq.run_check ?_
                      refine PortEq.to_right PortEq.run_check ?_
                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                      ·
                        refine PortEq.to_right PortEq.run_u64 ?_
                        refine PortEq.to_right PortEq.check_prop ?_
                        refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.arg, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                        refine PortEq.to_left PortEq.run_u64 ?_
                        refine PortEq.to_left PortEq.check_prop ?_
                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                        ·
                          refine PortEq.to_left PortEq.run_u8 ?_
                          refine PortEq.to_left (PortEq.run_u32_0 (by decide)) ?_
                          refine PortEq.to_left PortEq.run_u64 ?_
                          refine PortEq.to_right PortEq.run_u8 ?_
                          refine Eq.symm ?_
                          extract_lets +onlyGivenNames -merge j1
                          refine Eq.symm ?_
                          subst j1
                          refine PortEq.both_call (fun _ _ => ?_)
                          refine PortEq.both_call (fun _ _ => ?_)
                          refine PortEq.to_left PortEq.run_check ?_
                          refine PortEq.to_right PortEq.run_check ?_
                          refine PortEq.to_right (PortEq.ite_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.magicOff, UInt64.add_zero]; rfl)) ?_
                          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                          ·
                            refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                            refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.branch, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                            refine Eq.symm ?_
                            extract_lets +onlyGivenNames -merge j2
                            refine Eq.symm ?_
                            refine PortEq.via_left (k := j2) (fun _ _ => ?_) ?_
                            ·
                              simp -zeta only [j2]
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
                                  refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.checkedAdd64, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                                  extract_lets +onlyGivenNames -merge j3
                                  subst j3
                                  refine PortEq.to_left PortEq.run_assoc ?_
                                  refine PortEq.to_left PortEq.check_prop ?_
                                  refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.checkedAdd64, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                                  refine Eq.symm ?_
                                  extract_lets +onlyGivenNames -merge j4
                                  refine Eq.symm ?_
                                  subst j4
                                  refine PortEq.to_right PortEq.run_assoc ?_
                                  refine PortEq.to_right PortEq.check_prop ?_
                                  refine PortEq.to_right (PortEq.ite_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.magicOff, UInt64.add_zero]; rfl)) ?_
                                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                  ·
                                    refine PortEq.to_left PortEq.run_pure ?_
                                    extract_lets +onlyGivenNames -merge j5
                                    subst j5
                                    refine PortEq.to_right PortEq.run_pure ?_
                                    refine PortEq.both_call (fun _ _ => ?_)
                                    refine PortEq.both_call (fun _ _ => ?_)
                                    extract_lets +onlyGivenNames -merge j6
                                    refine Eq.symm ?_
                                    extract_lets +onlyGivenNames -merge j7
                                    refine Eq.symm ?_
                                    refine PortEq.meet_ll (∀ x0 t, PortEq.At (j6 x0) t = PortEq.At (j7 x0) t) ?_ (fun same_j6 => ?_)
                                    ·
                                      intro _ _
                                      simp -zeta only [j6, j7]
                                      refine PortEq.to_left (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.set_amount, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                                      refine PortEq.to_left PortEq.run_put64 ?_
                                      refine PortEq.to_left PortEq.run_done ?_
                                      refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.set_amount, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                                      refine PortEq.to_right PortEq.run_put64 ?_
                                      refine PortEq.to_right PortEq.run_done ?_
                                      refine PortEq.ends_in (by port_stores [Percolator.GovernanceModule.VoteEscrow.magicOff, Percolator.GovernanceModule.VoteEscrow.amountOff]) ?_
                                      rfl
                                    clear_value j6 j7
                                    refine PortEq.to_left PortEq.run_ite ?_
                                    refine PortEq.to_right (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.magicOff, UInt64.add_zero]; rfl)) ?_
                                    refine PortEq.to_right PortEq.run_ite ?_
                                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                    ·
                                      refine PortEq.both_call (fun _ _ => ?_)
                                      refine PortEq.both_call (fun _ _ => ?_)
                                      refine PortEq.both_call (fun _ _ => ?_)
                                      refine PortEq.both_call (fun _ _ => ?_)
                                      refine (same_j6 _ _).trans ?_
                                      rfl
                                    ·
                                      refine (same_j6 _ _).trans ?_
                                      rfl
                                  ·
                                    rfl
                                ·
                                  rfl
                              ·
                                rfl
                            clear_value j2
                            refine PortEq.to_right (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.magicOff, UInt64.add_zero]; rfl)) ?_
                            refine PortEq.to_right PortEq.run_ite ?_
                            refine PortEq.left_ite_call (fun _ => ?_) (fun _ => ?_)
                            ·
                              refine PortEq.to_left PortEq.run_assoc ?_
                              refine PortEq.to_right (PortEq.if_yes (by assumption)) ?_
                              refine PortEq.both_call (fun _ _ => ?_)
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
end Percolator.GovernanceModule

namespace Percolator.GovernanceModule
open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Verify
open LeanSVM.Verify.DslGenericEntry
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
  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.unlockPrefix, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
  refine PortEq.to_left (PortEq.side_is (by simp -zeta only [Percolator.GovernanceModule.Dsl.recQ, Percolator.GovernanceModule.Dsl.unlockPinsQ, Percolator.GovernanceModule.Dsl.unlockArgsQ, Percolator.GovernanceModule.Dsl.unlockCursor, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
  refine PortEq.both_call (fun _ _ => ?_)
  refine PortEq.to_right (PortEq.last_is (by simp -zeta only; rfl)) ?_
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
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      extract_lets +onlyGivenNames -merge j0
      subst j0
      refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkRec, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.to_left PortEq.run_check ?_
      refine PortEq.to_right PortEq.run_assoc ?_
      refine PortEq.to_right PortEq.run_check ?_
      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
      ·
        refine PortEq.to_right PortEq.run_assoc ?_
        refine PortEq.both_call (fun _ _ => ?_)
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
            refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.checkRec, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
            refine PortEq.to_right PortEq.run_assoc ?_
            refine PortEq.both_call (fun _ _ => ?_)
            refine PortEq.to_right PortEq.run_assoc ?_
            refine PortEq.both_call (fun _ _ => ?_)
            refine PortEq.to_left PortEq.run_check ?_
            refine PortEq.to_right PortEq.run_assoc ?_
            refine PortEq.to_right PortEq.run_check ?_
            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
            ·
              refine PortEq.to_right PortEq.run_assoc ?_
              refine PortEq.both_call (fun _ _ => ?_)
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
                  refine PortEq.both_call (fun _ _ => ?_)
                  refine PortEq.both_call (fun _ _ => ?_)
                  refine PortEq.both_call (fun _ _ => ?_)
                  refine PortEq.both_call (fun _ _ => ?_)
                  refine PortEq.both_call (fun _ _ => ?_)
                  refine PortEq.both_call (fun _ _ => ?_)
                  refine PortEq.to_left PortEq.run_check ?_
                  refine PortEq.to_right PortEq.run_check ?_
                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                  ·
                    refine PortEq.both_call (fun _ _ => ?_)
                    refine PortEq.to_left PortEq.run_check ?_
                    refine PortEq.to_right PortEq.run_check ?_
                    refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                    ·
                      refine PortEq.both_call (fun _ _ => ?_)
                      refine Eq.symm ?_
                      extract_lets +onlyGivenNames -merge j1 j2
                      refine Eq.symm ?_
                      subst j1
                      subst j2
                      refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                      refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.require_realm, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                      refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                      refine PortEq.to_right PortEq.run_assoc ?_
                      refine PortEq.both_call (fun _ _ => ?_)
                      refine PortEq.to_left PortEq.run_check ?_
                      refine PortEq.to_right PortEq.run_check ?_
                      refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                      ·
                        refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                        refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.VoteEscrow.require_owner, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                        refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                        refine PortEq.to_right PortEq.run_assoc ?_
                        refine PortEq.both_call (fun _ _ => ?_)
                        refine PortEq.to_left PortEq.run_check ?_
                        refine PortEq.to_right PortEq.run_check ?_
                        refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                        ·
                          refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                          refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.GovRealm.require_mint, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                          refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                          refine PortEq.to_right PortEq.run_assoc ?_
                          refine PortEq.both_call (fun _ _ => ?_)
                          refine PortEq.to_left PortEq.run_check ?_
                          refine PortEq.to_right PortEq.run_check ?_
                          refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                          ·
                            refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                            refine PortEq.to_right (PortEq.head_is (by simp -zeta only [Percolator.GovernanceModule.GovRealm.require_escrowVault, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                            refine PortEq.to_right (PortEq.head_is (by simp -zeta only [LeanSVM.requireKeyEq, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                            refine PortEq.to_right PortEq.run_assoc ?_
                            refine PortEq.both_call (fun _ _ => ?_)
                            refine PortEq.to_left PortEq.run_check ?_
                            refine PortEq.to_right PortEq.run_check ?_
                            refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                            ·
                              refine PortEq.both_call (fun _ _ => ?_)
                              refine PortEq.to_left PortEq.run_check ?_
                              refine PortEq.to_right PortEq.run_check ?_
                              refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                              ·
                                refine PortEq.both_call (fun _ _ => ?_)
                                refine PortEq.to_right PortEq.run_u64 ?_
                                refine PortEq.to_right PortEq.check_prop ?_
                                refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.arg, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
                                refine PortEq.to_left PortEq.run_u64 ?_
                                refine PortEq.to_left PortEq.check_prop ?_
                                refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                ·
                                  refine PortEq.to_left PortEq.run_u64 ?_
                                  refine PortEq.to_left PortEq.run_u64 ?_
                                  refine PortEq.to_left PortEq.run_u8 ?_
                                  refine PortEq.to_left PortEq.run_u8 ?_
                                  refine PortEq.both_call (fun _ _ => ?_)
                                  refine PortEq.to_left PortEq.check_prop ?_
                                  refine PortEq.to_right PortEq.check_prop ?_
                                  refine PortEq.step_if (fun _ => ?_) (fun _ => ?_)
                                  ·
                                    refine PortEq.both_call (fun _ _ => ?_)
                                    refine PortEq.both_call (fun _ _ => ?_)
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
end Percolator.GovernanceModule

namespace Percolator.GovernanceModule
open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Verify
open LeanSVM.Verify.DslGenericEntry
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
  refine PortEq.to_left (PortEq.last_is (by simp -zeta only [Percolator.GovernanceModule.allocVotePrefix, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
  refine PortEq.both_call (fun _ _ => ?_)
  refine PortEq.to_right (PortEq.last_is (by simp -zeta only; rfl)) ?_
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
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.both_call (fun _ _ => ?_)
      refine PortEq.to_right PortEq.run_u64 ?_
      refine PortEq.to_left (PortEq.head_is (by simp -zeta only [LeanSVM.Verify.Query.arg, LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte, Fin.val_ofNat, Fin.val_zero, Fin.val_one, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, PortEq.bind_done_eq, PortEq.ge_zero_eq, PortEq.ge_ofNat_zero_eq, decide_true, PortEq.require_true_eq, LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Writes.nil, LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites, LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslEvent.slot2_0, LeanSVM.Verify.DslEvent.slot2_1, LeanSVM.Verify.DslEvent.slot3_0, LeanSVM.Verify.DslEvent.slot3_1, LeanSVM.Verify.DslEvent.slot3_2, LeanSVM.Verify.DslEvent.slot4_0, LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2, LeanSVM.Verify.DslEvent.slot4_3, LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2, LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, LeanSVM.Verify.DslMultiWrite.vec3_0, LeanSVM.Verify.DslMultiWrite.vec3_1, LeanSVM.Verify.DslMultiWrite.vec3_2, LeanSVM.Verify.DslMultiWrite.vec4_0, LeanSVM.Verify.DslMultiWrite.vec4_1, LeanSVM.Verify.DslMultiWrite.vec4_2, LeanSVM.Verify.DslMultiWrite.vec4_3]; rfl)) ?_
      refine PortEq.to_left PortEq.run_u64 ?_
      rfl
    ·
      rfl
  ·
    rfl
end Percolator.GovernanceModule
