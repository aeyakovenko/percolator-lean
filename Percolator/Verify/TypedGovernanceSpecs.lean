import LeanSVM.Verify
import Percolator.GovernanceModule
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule
namespace Percolator.Verify.TypedGovernanceSpecs
/-! ## 1. `CpiHandlerFree` combinators and the `cpi_free` tactic -/
/-- The outcome of a step after replacing the CPI handler of its final state. -/
def swapStep {α : Type} (h : VerifyCpiHandler) : SvmStep α → SvmStep α
  | .ok v t => .ok v {t with cpiHandler := h}
  | .err e t => .err e {t with cpiHandler := h}
/-- A primitive commutes with a handler swap when its result and state do. -/
theorem cpiFree_step {α : Type} (m : SolanaM α)
    (swap : ∀ s h, m {s with cpiHandler := h} = swapStep h (m s)) : CpiHandlerFree m := by
  intro h s t v run
  rw [swap, run]
  rfl
theorem cpiFree_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : CpiHandlerFree m) (hf : ∀ a, CpiHandlerFree (f a)) : CpiHandlerFree (m >>= f) := by
  intro h2 s s' b h
  obtain ⟨a, s1, h1, h2'⟩ := (bind_ok_iff m f b s s').mp h
  exact (bind_ok_iff m f b _ _).mpr ⟨a, { s1 with cpiHandler := h2 }, hm h2 s s1 a h1, hf a h2 s1 s' b h2'⟩
theorem cpiFree_ite {α : Type} (p : Prop) [Decidable p] {a b : SolanaM α} (ha : CpiHandlerFree a)
    (hb : CpiHandlerFree b) : CpiHandlerFree (if p then a else b) := by
  split
  all_goals assumption
theorem cpiFree_dite {α : Type} (p : Prop) [Decidable p] {a : p → SolanaM α} {b : ¬ p → SolanaM α}
    (ha : ∀ h, CpiHandlerFree (a h)) (hb : ∀ h, CpiHandlerFree (b h)) :
    CpiHandlerFree (if h : p then a h else b h) := by
  split
  all_goals first | exact ha _ | exact hb _
theorem cpiFree_cond {α : Type} (c : Bool) {t e : SolanaM α} (ht : CpiHandlerFree t)
    (he : CpiHandlerFree e) : CpiHandlerFree (bif c then t else e) := by
  cases c
  all_goals assumption
theorem cpiFree_require (c : Bool) (e : UInt64) : CpiHandlerFree (SolanaM.require c e) :=
  (CpiHandlerFreeSpec.require (R := fun _ => False) c e).1
private theorem writeBytes_swap (s : SvmState) (h : VerifyCpiHandler) (a : UInt64) (bs : List UInt8) :
    ({s with cpiHandler := h}).writeBytes a bs = {s.writeBytes a bs with cpiHandler := h} := by
  induction bs generalizing s a with
  | nil => rfl
  | cons b rest ih => exact ih (s.writeU8 a b) (a + 1)
private theorem readBytes_swap (s : SvmState) (h : VerifyCpiHandler) (p : UInt64) (n : Nat) :
    ({s with cpiHandler := h}).readBytes p n = s.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih => exact congrArg (s.mem p :: ·) (ih (p + 1))
private theorem apply_swap (d e : UInt64) (s : SvmState) (h : VerifyCpiHandler)
    (found : Option (List UInt8 × UInt8)) :
    applyPdaResult d e {s with cpiHandler := h} found = swapStep h (applyPdaResult d e s found) := by
  cases found with
  | none => rfl
  | some pair =>
    obtain ⟨digest, bump⟩ := pair
    simp only [applyPdaResult]
    split
    · rfl
    · exact congrArg (SvmStep.ok 0) (writeBytes_swap (s.writeU8 e bump) h d digest)
private theorem decoded_swap (c d e : UInt64) (s : SvmState) (h : VerifyCpiHandler) (seeds : Option (List UInt8)) :
    tryFindPdaDecoded c d e {s with cpiHandler := h} seeds = swapStep h (tryFindPdaDecoded c d e s seeds) := by
  cases seeds
  · rfl
  · rw [tryFindPdaDecoded, tryFindPdaDecoded, readBytes_swap]
    exact apply_swap d e s h _
theorem cpiFree_tryFind (a b c d e : UInt64) : CpiHandlerFree (sysTryFindProgramAddress a b c d e) := by
  refine cpiFree_step _ fun s h => ?_
  unfold sysTryFindProgramAddress
  split
  · rfl
  · cases seeds : decodeSignerSeedGroup s.mem a b.toNat with
    | none => rfl
    | some seedBytes =>
      dsimp only
      split
      · rfl
      · exact decoded_swap c d e s h (some seedBytes)
private theorem writeU64_swap (s : SvmState) (p v : UInt64) (h : VerifyCpiHandler) :
    ({ s with cpiHandler := h }).writeU64 p v = { s.writeU64 p v with cpiHandler := h } := by
  unfold SvmState.writeU64 SvmState.writeU32
  rfl
theorem cpiFree_sysGetClock (outPtr : UInt64) : CpiHandlerFree (sysGetClock outPtr) := by
  refine cpiFree_step _ fun s h => ?_
  unfold sysGetClock
  split
  · rfl
  split
  · rfl
  · dsimp only
    simp only [writeU64_swap]
    rfl
theorem cpiFree_skipAccounts (rem : UInt64) (cursor : Ptr) : CpiHandlerFree (Input.skipAccounts cursor rem) := by
  induction cursor, rem using Input.skipAccounts.induct with
  | case1 cursor =>
    rw [Input.skipAccounts, dite_eq_left rfl]
    exact cpiFree_step (pure _) fun _ _ => rfl
  | case2 cursor remaining more ih =>
    rw [Input.skipAccounts, dite_eq_right more]
    exact cpiFree_bind (cpiFree_bind (cpiFree_step (rawLoadU8 _) fun _ _ => rfl) fun _ =>
      cpiFree_ite _ (cpiFree_bind (cpiFree_step (rawLoadU64 _) fun _ _ => rfl) fun _ =>
        cpiFree_step (pure _) fun _ _ => rfl) (cpiFree_step (pure _) fun _ _ => rfl)) ih
open Lean Meta Elab Tactic in
/-- Prove `CpiHandlerFree` by structural recursion over binds and branches, unfolding wrappers. -/
elab "cpi_free" : tactic => do
  let rules := #[(``Bind.bind, ``cpiFree_bind), (``ite, ``cpiFree_ite), (``dite, ``cpiFree_dite),
    (``cond, ``cpiFree_cond), (``SolanaM.require, ``cpiFree_require), (``sysGetClock, ``cpiFree_sysGetClock),
    (``sysTryFindProgramAddress, ``cpiFree_tryFind), (``Input.skipAccounts, ``cpiFree_skipAccounts)]
  let mulDiv := `Percolator.Verify.TypedGovernanceSpecs.cpiFree_mulDiv64
  let rules := if (← getEnv).contains mulDiv then rules.push (``Math.mulDiv64, mulDiv) else rules
  let rec casesProd (goal : MVarId) (fv : FVarId) (fuel : Nat) : MetaM MVarId := goal.withContext do
    let fuel + 1 := fuel | return goal
    unless (← whnf (← fv.getType)).isAppOf ``Prod do return goal
    let #[sub] ← goal.cases fv | throwError "unexpected product cases"
    let mut next := sub.mvarId
    for field in sub.fields do
      if let .fvar id := field then next ← casesProd next id fuel
    return next
  let rec solve (fuel : Nat) (goal : MVarId) (program? : Option Expr := none) : MetaM Unit :=
    goal.withContext do
      let fuel + 1 := fuel | throwError "CPI-free proof search exceeded its depth limit"
      let target ← goal.getType
      if target.isForall then
        let (fv, next) ← goal.intro1P
        solve fuel (← casesProd next fv 16)
      else
        let_expr CpiHandlerFree _ program := target
          | throwError "Expected CpiHandlerFree, got {target}"
        let program := (program?.getD program).headBeta
        if #[``Pure.pure, ``SolanaM.pure, ``SolanaM.fail, ``rawLoadU8, ``rawLoadU16, ``rawLoadU32, ``rawLoadU64,
            ``rawStoreU8, ``rawStoreU16, ``rawStoreU32, ``rawStoreU64, ``stackAlloc].contains
            (program.getAppFn.constName?.getD .anonymous) then
          let step ← mkAppM ``cpiFree_step #[program]
          let law ← whnf (← inferType step).bindingDomain!
          let commutes ← forallTelescope law fun xs eq => do
            mkLambdaFVars xs (← mkEqRefl eq.appArg!)
          goal.assign (mkApp step commutes)
          return
        if let some (_, rule) := rules.find? (fun r => program.getAppFn.isConstOf r.1) then
          let goal ← goal.change (mkApp target.appFn! program)
          for premise in ← goal.apply (← mkConstWithFreshMVarLevels rule) do
            solve fuel premise
        else if let some body ← unfoldDefinition? program then
          solve fuel goal (some body)
        else
          let reduced ← whnfCore program
          if reduced == program then
            throwError "No CPI-free proof rule for {program.getAppFn}"
          solve fuel goal (some reduced)
  liftMetaTactic fun goal => do
    solve 400 goal
    return []
private theorem bool_rec_split {P : Prop} {α : Type} (f : Bool.Reflects false P → α)
    (t : Bool.Reflects true P → α) (b : Bool) (hb : b.Reflects P) (Q : α → Prop) (hf : ∀ h, Q (f h))
    (ht : ∀ h, Q (t h)) : Q (Bool.rec (motive := fun x => x.Reflects P → α) f t b hb) := by
  cases b
  all_goals first | exact hf hb | exact ht hb
/-- `mulDiv64` is CPI-free. Once this lemma exists, `cpi_free` uses it instead of unfolding the 128-bit path. -/
theorem cpiFree_mulDiv64 (a b denom : UInt64) : CpiHandlerFree (Math.mulDiv64 a b denom) := by
  refine cpiFree_bind (cpiFree_require _ _) fun _ => cpiFree_ite _ (by cpi_free) (cpiFree_ite _ (by cpi_free) ?_)
  refine cpiFree_bind (by cpi_free) fun ptr => cpiFree_bind ?_ fun _ => by cpi_free
  apply bool_rec_split (Q := CpiHandlerFree)
  all_goals intro _
  all_goals cpi_free
/-! ## 2. Canonical record address step -/
private theorem writeBytes_meta (s : SvmState) (a : UInt64) (bs : List UInt8) :
    (s.writeBytes a bs).stackSp = s.stackSp ∧ (s.writeBytes a bs).slot = s.slot ∧
      (s.writeBytes a bs).cpiTrace = s.cpiTrace := by
  induction bs generalizing s a with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons b rest ih => exact ih (s.writeU8 a b) (a + 1)
private theorem tryFind_meta {a b c d e rc : UInt64} {s t : SvmState}
    (h : tryFindProgramAddress a b c d e s = .ok rc t) :
    t.stackSp = s.stackSp ∧ t.slot = s.slot ∧ t.cpiTrace = s.cpiTrace := by
  unfold tryFindProgramAddress sysTryFindProgramAddress at h
  split at h
  · cases h
  split at h
  · cases h
  · split at h
    · cases h
      exact ⟨rfl, rfl, rfl⟩
    · unfold tryFindPdaDecoded at h
      dsimp only at h
      generalize tryFindPda _ _ = found at h
      cases found with
      | none =>
        cases h
        exact ⟨rfl, rfl, rfl⟩
      | some pair =>
        obtain ⟨digest, bump⟩ := pair
        simp only [applyPdaResult] at h
        split at h
        · cases h
        · cases h
          exact writeBytes_meta _ _ _
/-- `[p, p + n)` lies in the account input region: at or above the stack top and without wrap. -/
abbrev AboveStack (p : Ptr) (n : Nat) : Prop := STACK_MEM_HI.toNat ≤ p.toNat ∧ p.toNat + n < 2 ^ 64
/-- `addr` is the canonical program address of the seeds `[tag, k1 : 32 bytes, k2 : len bytes]` under the program
    id at `pid`, all read in `s`: the runtime's `tryFindPda` returns exactly `addr` (with its canonical bump). -/
def CanonicalPda (s : SvmState) (tag : UInt32) (k1 k2 len pid : UInt64) (addr : Pubkey) : Prop :=
  ∃ bump, tryFindPda (u32ToLeBytes tag ++ pubkeyToBytes (readPubkey s k1) ++ memReadBytes s.mem k2 len.toNat)
    (pubkeyToBytes (readPubkey s pid)) = some (pubkeyToBytes addr, bump)
/-- One key tuple has one canonical address: two records of the same `[tag, k1, k2]` are the same account. -/
theorem canonicalPda_unique {s : SvmState} {tag : UInt32} {k1 k2 len pid : UInt64} {a b : Pubkey}
    (ha : CanonicalPda s tag k1 k2 len pid a) (hb : CanonicalPda s tag k1 k2 len pid b) : a = b := by
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  exact pubkeyToBytes_injective (congrArg Prod.fst (Option.some.inj (ha.symm.trans hb)))
/-- `acc` sits at the canonical program address of `[tag, k1, k2]` in `s`, for keys in the input region. -/
abbrev AtCanonicalPda (s : SvmState) (acc : AccountView) (pid : Ptr) (tag : UInt32) (k1 k2 : Ptr) (len : UInt64) :
    Prop :=
  AboveStack k1 32 → AboveStack k2 len.toNat → AboveStack pid 32 → AboveStack (keyPtr acc) 32 →
    CanonicalPda s tag k1 k2 len pid (readPubkey s (keyPtr acc))
private theorem memReadBytes_congr {m1 m2 : UInt64 → UInt8} (p : UInt64) (n : Nat) (fits : p.toNat + n < 2 ^ 64)
    (same : ∀ y : UInt64, p.toNat ≤ y.toNat → m1 y = m2 y) : memReadBytes m1 p n = memReadBytes m2 p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    have next : (p + 1).toNat = p.toNat + 1 := u64_add_toNat_noWrap (by
      rw [show (1 : UInt64).toNat = 1 from rfl]
      omega)
    rw [memReadBytes, memReadBytes, same p (Nat.le_refl _), ih (p + 1) (by omega) fun y lo => same y (by omega)]
private theorem readBytes_eq (s : SvmState) (p : UInt64) (n : Nat) : s.readBytes p n = memReadBytes s.mem p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih => exact congrArg (s.mem p :: ·) (ih (p + 1))
private theorem decode_cons {mem : UInt64 → UInt8} {p : UInt64} {k : Nat} {seeds : List UInt8}
    (h : decodeSignerSeedGroup mem p (k + 1) = some seeds) :
    ∃ rest, decodeSignerSeedGroup mem (p + 16) k = some rest ∧
      seeds = memReadBytes mem (memReadU64 mem p) (memReadU64 mem (p + 8)).toNat ++ rest := by
  rw [decodeSignerSeedGroup] at h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i rest found
    exact ⟨rest, found, (Option.some.inj h).symm⟩
/-- A successful three-seed `tryFindProgramAddress` wrote the `tryFindPda` address of the decoded seeds. -/
private theorem tryFind_ok {a pid d e : UInt64} {s t : SvmState} (fits : d.toNat + 32 ≤ 2 ^ 64)
    (h : tryFindProgramAddress a 3 pid d e s = .ok 0 t) :
    ∃ seeds bump, decodeSignerSeedGroup s.mem a 3 = some seeds ∧
      tryFindPda seeds (memReadBytes s.mem pid 32) = some (memReadBytes t.mem d 32, bump) := by
  unfold tryFindProgramAddress sysTryFindProgramAddress at h
  split at h
  · cases h
  generalize found : decodeSignerSeedGroup s.mem a (3 : UInt64).toNat = seeds at h
  cases seeds with
  | none => cases h
  | some seeds =>
    simp only [show ((3 : UInt64) == MAX_PDA_SEEDS) = false from rfl, Bool.false_eq_true, ↓reduceIte] at h
    rw [tryFindPdaDecoded] at h
    generalize pda : tryFindPda seeds (s.readBytes pid 32) = out at h
    cases out with
    | none => exact absurd (SvmStep.ok.inj h).1 (by decide)
    | some pair =>
      obtain ⟨digest, bump⟩ := pair
      simp only [applyPdaResult] at h
      split at h
      · cases h
      obtain ⟨-, -, -, len, -⟩ := tryFindPda_some_spec _ _ pda
      have back := SvmState.readBytes_writeBytes_same (s.writeU8 e bump) d digest (len ▸ fits)
      rw [len, (SvmStep.ok.inj h).2, readBytes_eq] at back
      rw [readBytes_eq] at pda
      exact ⟨seeds, bump, found, back ▸ pda⟩
private theorem buf_u64 (s : SvmState) (x i j v : UInt64) (fits : x.toNat + 104 ≤ 2 ^ 64) (hi : i.toNat + 8 ≤ 104)
    (hj : j.toNat + 8 ≤ 104) (apart : i.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ i.toNat) :
    (s.writeU64 (x + i) v).readU64 (x + j) = s.readU64 (x + j) := by
  have ai : (x + i).toNat = x.toNat + i.toNat := u64_add_toNat_noWrap (by omega)
  have aj : (x + j).toNat = x.toNat + j.toNat := u64_add_toNat_noWrap (by omega)
  refine readU64_writeU64_disjoint_span s _ _ v (by omega) (by omega) ?_
  unfold spansDisjoint
  rw [ai, aj, show (8 : UInt64).toNat = 8 from rfl]
  omega
private theorem buf_u32 (s : SvmState) (x i v : UInt64) (fits : x.toNat + 104 ≤ 2 ^ 64) (lo : 4 ≤ i.toNat)
    (hi : i.toNat + 8 ≤ 104) : (s.writeU64 (x + i) v).readU32 (x + 0) = s.readU32 (x + 0) := by
  have ai : (x + i).toNat = x.toNat + i.toNat := u64_add_toNat_noWrap (by omega)
  rw [UInt64.add_zero]
  refine readU32_eq_of_mem_eq_outside (W := inSpan (x + i) 8) (by omega)
    (fun y out => mem_writeU64_outside_span s _ y v (by omega) out) fun y inside bad => ?_
  unfold inSpan at inside bad
  rw [show (4 : UInt64).toNat = 4 from rfl] at inside
  omega
/-- For keys in the input region, the record address compared by `checkPdaKey` is the canonical one. -/
theorem atCanonicalPda {s mid : SvmState} {acc : AccountView} {pid k1 k2 buf : Ptr} {tag : UInt32} {len : UInt64}
    (frame : SymExec.SymFrame (fun _ => False) s mid) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (derived : AboveStack k1 32 → AboveStack k2 len.toNat → AboveStack pid 32 →
      CanonicalPda s tag k1 k2 len pid (readPubkey mid buf))
    (hit : readPubkey mid buf = readPubkey mid (keyPtr acc)) : AtCanonicalPda s acc pid tag k1 k2 len := by
  intro a1 a2 ap ak
  have same : readPubkey mid (keyPtr acc) = readPubkey s (keyPtr acc) := pubkeyToBytes_injective (by
    rw [← memReadBytes_32_eq_pubkeyToBytes, ← memReadBytes_32_eq_pubkeyToBytes]
    refine memReadBytes_congr _ 32 ak.2 fun y lo => frame.mem y fun bad => ?_
    rcases bad with low | never
    · omega
    · exact never)
  exact same ▸ hit ▸ derived a1 a2 ap
/-- `atCanonicalPda` for a second derivation: the address was derived in `pre`, a stack-only step after `s`. -/
theorem atCanonicalPda_after {s pre mid : SvmState} {acc : AccountView} {pid k1 k2 buf : Ptr} {tag : UInt32}
    {len : UInt64} (before : SymExec.SymFrame (fun _ => False) s pre)
    (frame : SymExec.SymFrame (fun _ => False) pre mid) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (derived : AboveStack k1 32 → AboveStack k2 len.toNat → AboveStack pid 32 →
      CanonicalPda pre tag k1 k2 len pid (readPubkey mid buf))
    (hit : readPubkey mid buf = readPubkey mid (keyPtr acc)) : AtCanonicalPda s acc pid tag k1 k2 len := by
  intro a1 a2 ap ak
  have keep : ∀ p : Ptr, AboveStack p 32 → readPubkey pre p = readPubkey s p := fun p above =>
    pubkeyToBytes_injective (by
      rw [← memReadBytes_32_eq_pubkeyToBytes, ← memReadBytes_32_eq_pubkeyToBytes]
      refine memReadBytes_congr _ 32 above.2 fun y lo => before.mem y fun bad => ?_
      rcases bad with low | never
      · omega
      · exact never)
  obtain ⟨bump, found⟩ := atCanonicalPda frame (Nat.le_trans before.spLe top) derived hit a1 a2 ap ak
  refine ⟨bump, ?_⟩
  rw [← keep k1 a1, ← keep pid ap, ← keep _ ak, memReadBytes_congr (m2 := pre.mem) k2 len.toNat a2.2 fun y lo =>
    (before.mem y fun bad => by
      rcases bad with low | never
      · omega
      · exact never).symm]
  exact found
@[svm_symexec_rule]
theorem step_derivePda {β : Type} {tag : UInt32} {k1 k2 len pid : UInt64} {f : Ptr → SolanaM β} {r : β}
    {s t : SvmState} (room : MathSpecs.StackRoom s 104) (h : (derivePda tag k1 k2 len pid >>= f) s = .ok r t) :
    ∃ mid, SymExec.SymFrame (fun _ => False) s mid ∧ MathSpecs.StackStep s mid 104 ∧
      (AboveStack k1 32 → AboveStack k2 len.toNat → AboveStack pid 32 →
        CanonicalPda s tag k1 k2 len pid (readPubkey mid (s.stackSp - 104 + 72))) ∧
      f (s.stackSp - 104) mid = .ok r t := by
  unfold derivePda at h
  simp only [bind_assoc] at h
  svm_symexec h
  obtain ⟨rc, mid, call, h⟩ := (bind_ok_iff ..).mp h
  svm_symexec h
  obtain ⟨sp, slot, -⟩ := tryFind_meta call
  obtain ⟨lo, top⟩ := room
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have add (k : UInt64) (fits : k.toNat ≤ 104) : (x + k).toNat = x.toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have mem := WritesWithin.tryFindProgramAddress (x + 8) 3 pid (x + 72) (x + 4)
    (by
      rw [add 72 (by decide), show (72 : UInt64).toNat = 72 from rfl]
      omega) _ _ _ call
  have tail : SymExec.SymFrame (fun y => inSpan (x + 72) 32 y ∨ inSpan (x + 4) 1 y) s₁₀ mid :=
    ⟨fun y hy => mem y fun w => hy (Or.inr w), Nat.le_of_eq (congrArg UInt64.toNat sp), slot⟩
  refine ⟨mid, (hframe.trans tail).weaken_below fun y hy => Or.inl ?_, ⟨?_, ?_⟩, fun a1 a2 ap => ?_, hx ▸ h⟩
  · have bound := y.toNat_lt
    simp (disch := decide) only [SymExec.WSpan, inSpan, add, UInt64.reduceToNat] at hy
    omega
  rotate_left 2
  · subst hreq
    have fits : x.toNat + 104 ≤ 2 ^ 64 := by
      have := s.stackSp.toNat_lt
      omega
    obtain ⟨seeds, bump, dec, pda⟩ := tryFind_ok (by
      rw [add 72 (by decide), show (72 : UInt64).toNat = 72 from rfl]
      omega) call
    have reads : s₁₀.readU32 (x + 0) = tag ∧ s₁₀.readU64 (x + 8) = x ∧ s₁₀.readU64 (x + 16) = 4 ∧
        s₁₀.readU64 (x + 24) = k1 ∧ s₁₀.readU64 (x + 32) = 32 ∧ s₁₀.readU64 (x + 40) = k2 ∧
        s₁₀.readU64 (x + 48) = len := by
      simp (disch := decide) only [hs₁₀, hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, buf_u64 _ _ _ _ _ fits,
        buf_u32 _ _ _ _ fits, readU64_writeU64_same', readU32_writeU32_same, and_self]
    obtain ⟨tagAt, p0, l0, p1, l1, p2, l2⟩ := reads
    obtain ⟨r1, d1, e1⟩ := decode_cons dec
    obtain ⟨r2, d2, e2⟩ := decode_cons d1
    obtain ⟨r3, d3, e3⟩ := decode_cons d2
    cases d3
    simp only [u64_add_assoc, UInt64.reduceAdd, memReadU64_eq_readU64, p0, l0, p1, l1, p2, l2, UInt64.reduceToNat,
      List.append_nil] at e1 e2 e3
    rw [UInt64.add_zero] at tagAt
    have high : ∀ y : UInt64, STACK_MEM_HI.toNat ≤ y.toNat → s₁₀.mem y = s.mem y := fun y above =>
      hframe.mem y fun bad => by
        have bound := y.toNat_lt
        simp (disch := decide) only [SymExec.WSpan, add, UInt64.reduceToNat] at bad
        omega
    refine ⟨bump, ?_⟩
    rw [← memReadBytes_32_eq_pubkeyToBytes, ← memReadBytes_32_eq_pubkeyToBytes, ← memReadBytes_32_eq_pubkeyToBytes,
      ← memReadBytes_congr k1 32 a1.2 fun y lo => high y (Nat.le_trans a1.1 lo),
      ← memReadBytes_congr k2 len.toNat a2.2 fun y lo => high y (Nat.le_trans a2.1 lo),
      ← memReadBytes_congr pid 32 ap.2 fun y lo => high y (Nat.le_trans ap.1 lo), ← tagAt, ← hx,
      show u32ToLeBytes (s₁₀.readU32 x) = _ from (memReadBytes_4_eq_u32ToLeBytes s₁₀.mem x).symm,
      List.append_assoc, ← e3, ← e2, ← e1]
    exact pda
  · rw [sp]
    exact hstack.1
  · rw [sp]
    exact hstack.2
/-- `derivePda` invokes nothing: the CPI trace is unchanged. -/
theorem derivePda_trace {tag : UInt32} {k1 k2 len pid buf : UInt64} {s t : SvmState}
    (room : MathSpecs.StackRoom s 104) (h : derivePda tag k1 k2 len pid s = .ok buf t) :
    t.cpiTrace = s.cpiTrace := by
  unfold derivePda at h
  svm_symexec h
  obtain ⟨rc, mid, call, h⟩ := (bind_ok_iff ..).mp h
  svm_symexec h
  rw [hpost, (tryFind_meta call).2.2]
  simp only [hs₁₀, hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁, writeU64_cpiTrace, writeU32_cpiTrace,
    SymExec.withStackSp]
/-! ## 3. Record frames and escrow ledger sums -/
/-- A field write of `n` bytes at `off` stays inside its record. -/
theorem inSpan_of_field {p size off x : UInt64} {n : Nat} (valid : SpanValid p size)
    (fit : off.toNat + n ≤ size.toNat) (w : SymExec.WSpan (p + off) n x) : inSpan p size x := by
  have bound := x.toNat_lt
  have addr : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by
    have := valid.2
    omega)
  unfold SymExec.WSpan at w
  unfold inSpan
  have := valid.2
  omega
/-- A stack-only step leaves every byte of the account input region unchanged. -/
theorem input_mem_kept {s mid : SvmState} (frame : SymExec.SymFrame (fun _ => False) s mid)
    (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (y : Ptr) (high : ¬ y.toNat < STACK_MEM_HI.toNat) :
    mid.mem y = s.mem y :=
  frame.mem y fun bad => by
    rcases bad with low | never
    · omega
    · exact never
theorem input_pubkey_kept {s mid : SvmState} (frame : SymExec.SymFrame (fun _ => False) s mid)
    (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {p : Ptr} (above : AboveStack p 32) :
    readPubkey mid p = readPubkey s p :=
  readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt above.2) (input_mem_kept frame top) fun x inside => by
    unfold inSpan at inside
    omega
theorem input_u32_kept {s mid : SvmState} (frame : SymExec.SymFrame (fun _ => False) s mid)
    (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {p off : Ptr} {n : Nat} (above : AboveStack p n)
    (fit : off.toNat + 4 ≤ n) : mid.readU32 (p + off) = s.readU32 (p + off) := by
  have addr : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  refine readU32_eq_of_mem_eq_outside (by omega) (input_mem_kept frame top) fun x inside => ?_
  unfold inSpan at inside
  omega
/-- `s'` agrees with `s` on the whole account input region outside the listed record data spans. -/
abbrev WritesOnly (s s' : SvmState) (written : List (Ptr × UInt64)) : Prop :=
  ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → (∀ w ∈ written, ¬ inSpan w.1 w.2 x) → s'.mem x = s.mem x
/-- A field write inside a listed record is not outside the listed spans. -/
theorem outside_field {written : List (Ptr × UInt64)} {p size off x : UInt64} {n : Nat}
    (outside : ∀ w ∈ written, ¬ inSpan w.1 w.2 x) (mem : (p, size) ∈ written) (valid : SpanValid p size)
    (fit : off.toNat + n ≤ size.toNat) (w : SymExec.WSpan (p + off) n x) : False :=
  outside _ mem (inSpan_of_field valid fit w)
/-- A field of `n` bytes at `off` inside a valid record does not wrap. -/
theorem field_fits {p size off : UInt64} {n : Nat} (valid : SpanValid p size) (fit : off.toNat + n ≤ size.toNat) :
    (p + off).toNat + n ≤ 2 ^ 64 := by
  have room := valid.2
  rw [u64_add_toNat_noWrap (by omega)]
  omega
theorem wspan_of_inSpan {a n y : UInt64} (w : inSpan a n y) : SymExec.WSpan a n.toNat y := by
  have bound := y.toNat_lt
  unfold inSpan at w
  unfold SymExec.WSpan
  omega
/-- A byte below the stack top is outside every 32-byte key of a valid record. -/
theorem below_misses_key {p size off x : UInt64} (valid : SpanValid p size) (keyFit : off.toNat + 32 ≤ size.toNat)
    (low : x.toNat < STACK_MEM_HI.toNat) : ¬ inSpan (p + off) 32 x := fun hit => by
  have room := valid.2
  have high := valid.1
  have key : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  unfold inSpan at hit
  omega
/-- `VoteEscrow.get_owner` returns the `owner` field of the typed read and leaves the state unchanged. -/
theorem get_owner_reads (e : Ptr) (t : SvmState) :
    VoteEscrow.get_owner e t = .ok (VoteEscrow.read t e).owner t := by
  simp only [VoteEscrow.get_owner, VoteEscrow.read, readPubkey, UInt64.add_assoc]
  rfl
/-- A later field write of `n` bytes at `off'` stays inside its record and misses the 32-byte key at `off`. -/
theorem field_misses_key {p size off off' x : UInt64} {n : Nat} (valid : SpanValid p size)
    (keyFit : off.toNat + 32 ≤ size.toNat) (fit : off'.toNat + n ≤ size.toNat)
    (apart : off'.toNat + n ≤ off.toNat ∨ off.toNat + 32 ≤ off'.toNat) (w : SymExec.WSpan (p + off') n x) :
    (x.toNat < STACK_MEM_HI.toNat ∨ inSpan p size x) ∧ ¬ inSpan (p + off) 32 x := by
  have room := valid.2
  have key : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  refine ⟨.inr (inSpan_of_field valid fit w), fun hit => ?_⟩
  have addr : (p + off').toNat = p.toNat + off'.toNat := u64_add_toNat_noWrap (by omega)
  have width : (32 : UInt64).toNat = 32 := rfl
  unfold SymExec.WSpan at w
  unfold inSpan at hit
  omega
/-- A key copied into a record field reads back in `s'` as the key at entry, when the key lies in the input
    region outside the record, the handler wrote only inside the record, and the writes after the copy (`W₂`)
    stayed below the stack top or inside the record and missed the field. -/
theorem copied_key_then_kept {W W₂ : Ptr → Prop} {s t u s' : SvmState} {base size off src : Ptr}
    (valid : SpanValid base size) (fit : off.toNat + 32 ≤ size.toNat) (apart : spansDisjoint base size src 32)
    (above : AboveStack src 32) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (frame : SymExec.SymFrame W s s')
    (inside : ∀ x, W x → inSpan base size x) (copy : pubkeyCopy (base + off) src t = .ok () u)
    (after : ∀ y, ¬ W₂ y → s'.mem y = u.mem y)
    (later : ∀ y, W₂ y → (y.toNat < STACK_MEM_HI.toNat ∨ inSpan base size y) ∧ ¬ inSpan (base + off) 32 y) :
    readPubkey s' (base + off) = readPubkey s src := by
  have room := valid.2
  have low := valid.1
  have addr : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have srcFit : src.toNat + 32 ≤ 2 ^ 64 := Nat.le_of_lt above.2
  have dstFit : (base + off).toNat + 32 ≤ 2 ^ 64 := by omega
  have width : (32 : UInt64).toNat = 32 := rfl
  unfold spansDisjoint at apart
  have dj : spansDisjoint (base + off) 32 src 32 := by
    unfold spansDisjoint
    omega
  have dst : readPubkey s' (base + off) = readPubkey u (base + off) :=
    readPubkey_eq_of_mem_eq_outside dstFit after fun x hit w => (later x w).2 hit
  have moved : readPubkey s' src = readPubkey u src :=
    readPubkey_eq_of_mem_eq_outside srcFit after fun x inSrc w => by
      have where_ := (later x w).1
      unfold inSpan at inSrc where_
      omega
  have kept : readPubkey u src = readPubkey t src :=
    readPubkey_eq_of_mem_eq_outside srcFit (WritesWithin.pubkeyCopy _ _ dstFit t () u copy) fun x inSrc inDst => by
      unfold spansDisjoint at dj
      unfold inSpan at inSrc inDst
      omega
  have entry : readPubkey s' src = readPubkey s src :=
    readPubkey_eq_of_mem_eq_outside srcFit frame.mem fun x inSrc bad => by
      have hit := fun w => inside x w
      unfold inSpan at inSrc hit
      rcases bad with low | w
      · omega
      · have := hit w
        omega
  exact dst.trans ((copyPubkeyAt_spec valid fit dj srcFit copy).1.trans (kept.symm.trans (moved.symm.trans entry)))
/-- `copied_key_then_kept` for a copy that is the last write of a handler. -/
theorem copied_key_at_entry {W : Ptr → Prop} {s t s' : SvmState} {base size off src : Ptr}
    (valid : SpanValid base size) (fit : off.toNat + 32 ≤ size.toNat) (apart : spansDisjoint base size src 32)
    (above : AboveStack src 32) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (frame : SymExec.SymFrame W s s')
    (inside : ∀ x, W x → inSpan base size x) (copy : pubkeyCopy (base + off) src t = .ok () s') :
    readPubkey s' (base + off) = readPubkey s src :=
  copied_key_then_kept (W₂ := fun _ => False) valid fit apart above top frame inside copy (fun _ _ => rfl)
    fun _ never => never.elim
/-- A span disjoint from every written span holds the same bytes afterwards. -/
theorem WritesOnly.kept {s s' : SvmState} {written : List (Ptr × UInt64)} (only : WritesOnly s s' written)
    {e size : UInt64} (valid : SpanValid e size) (apart : ∀ w ∈ written, spansDisjoint e size w.1 w.2) (a : Ptr)
    (inside : inSpan e size a) : s'.mem a = s.mem a :=
  only a (Nat.le_trans valid.1 inside.1) fun w mem bad => by
    have := apart w mem
    unfold spansDisjoint at this
    unfold inSpan at inside bad
    omega
/-- No confiscation by frame: every `VoteEscrow` record disjoint from the written spans keeps all its fields
    (`owner`, `amount`, `unlockSlot`, `realm`). -/
theorem WritesOnly.escrow_kept {s s' : SvmState} {written : List (Ptr × UInt64)} (only : WritesOnly s s' written)
    {e : Ptr} (valid : SpanValid e VoteEscrow.size)
    (apart : ∀ w ∈ written, spansDisjoint e VoteEscrow.size w.1 w.2) :
    VoteEscrow.read s' e = VoteEscrow.read s e :=
  VoteEscrow.read_congr valid (only.kept valid apart)
/-- Sum of `f 0 .. f (n - 1)`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n
theorem sumTo_update (f : Nat → Nat) (e v n : Nat) :
    sumTo (fun x => if x = e then v else f x) n + (if e < n then f e else 0) =
      sumTo f n + if e < n then v else 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumTo]
    by_cases same : k = e
    · subst same
      simp only [↓reduceIte, Nat.lt_irrefl, Nat.lt_add_one] at ih ⊢
      omega
    · have shift : e < k + 1 ↔ e < k := by omega
      simp only [same, ↓reduceIte, shift]
      omega
theorem sumTo_mono (f : Nat → Nat) {n m : Nat} (le : n ≤ m) : sumTo f n ≤ sumTo f m := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right ..)
/-! ## 4. Record allocation: System-program calls only -/
/-- One System-program call: the trace grows by one invocation whose program key is `sysProg.key`. -/
abbrev SystemCall (sysProg : AccountView) (spent : Nat) (s t : SvmState) : Prop :=
  s.stackSp.toNat - spent ≤ t.stackSp.toNat ∧ ∃ inv, t.cpiTrace = s.cpiTrace ++ [inv] ∧ inv.progKeyPtr = keyPtr sysProg
/-- `t` has the CPI trace and stack pointer of `s`. -/
private abbrev Quiet (s t : SvmState) : Prop := t.cpiTrace = s.cpiTrace ∧ t.stackSp = s.stackSp
private theorem Quiet.next {s u t : SvmState} (a : Quiet s u) (b : Quiet u t) : Quiet s t :=
  ⟨b.1.trans a.1, b.2.trans a.2⟩
private theorem quiet_writes {s t : SvmState} (trace : t.cpiTrace = s.cpiTrace) (sp : t.stackSp = s.stackSp) :
    Quiet s t := ⟨trace, sp⟩
private theorem quiet_meta {p a w sg s t} (run : writeMeta p a w sg s = .ok () t) : Quiet s t := by
  cases run
  exact ⟨rfl, rfl⟩
private theorem quiet_info {p a s t} (run : writeAccountInfo p a s = .ok () t) : Quiet s t := by
  cases run
  exact ⟨rfl, rfl⟩
private theorem quiet_ix {p pk mp nm dp dl s t} (run : writeInstruction p pk mp nm dp dl s = .ok () t) :
    Quiet s t := by
  cases run
  exact ⟨rfl, rfl⟩
private theorem quiet_copy {d src s t} (run : pubkeyCopy d src s = .ok () t) : Quiet s t := by
  cases run
  exact ⟨rfl, rfl⟩
/-- A successful invocation after a quiet preparation from `pre` (the state right after the stack allocation
    of `spent` bytes) is one `SystemCall`. -/
private theorem system_call {sysProg : AccountView} {spent : Nat} {s pre u t : SvmState} {buf infos n seeds k : Ptr}
    (alloc : pre.cpiTrace = s.cpiTrace ∧ pre.stackSp.toNat + spent = s.stackSp.toNat) (quiet : Quiet pre u)
    (header : u.readU64 buf = keyPtr sysProg) (call : sysInvokeSignedC buf infos n seeds k u = .ok 0 t)
    (stack : MathSpecs.StackStep u t 0) : SystemCall sysProg spent s t := by
  have grown := (sysInvokeSignedC_cpiTrace_spec _ _ _ _ _ _ _ _ call).1 rfl
  rw [quiet.1, alloc.1] at grown
  refine ⟨?_, _, grown, (memReadU64_eq_readU64 ..).trans header⟩
  have sp := stack.1
  rw [quiet.2] at sp
  omega
theorem transfer_trace {sysProg a b : AccountView} {l : UInt64} {s t : SvmState} (room : 200 ≤ s.stackSp.toNat)
    (run : systemTransfer sysProg a b l s = .ok () t) : SystemCall sysProg 200 s t := by
  unfold systemTransfer at run
  svm_symexec run
  subst hreq
  refine system_call (pre := s₁) (hs₁ ▸ ⟨rfl, halloc⟩) ?_ hwriteInstruction_1.program hcpi hstack
  exact (((((quiet_writes (by simp only [hs₃, hs₂, writeU64_cpiTrace, writeU32_cpiTrace])
    (by simp only [hs₃, hs₂, writeU64_stackSp, writeU32_stackSp])).next (quiet_meta hwriteMeta)).next
    (quiet_meta hwriteMeta_1)).next (quiet_info hwriteAccountInfo)).next (quiet_info hwriteAccountInfo_1)).next
    (quiet_ix hwriteInstruction)
theorem allocate_trace {sysProg a : AccountView} {size seeds : UInt64} {s t : SvmState}
    (room : 144 ≤ s.stackSp.toNat) (run : Token2022.systemAllocateWithSeeds sysProg a size seeds 4 s = .ok () t) :
    SystemCall sysProg 144 s t := by
  unfold Token2022.systemAllocateWithSeeds Token2022.writeSignerGroup at run
  svm_symexec run
  subst hreq_1
  refine system_call (pre := s₁) (hs₁ ▸ ⟨rfl, halloc⟩) ?_ hwriteInstruction_1.program hcpi hstack
  exact (((quiet_writes (by simp only [hs₅, hs₄, hs₃, hs₂, writeU64_cpiTrace, writeU32_cpiTrace])
    (by simp only [hs₅, hs₄, hs₃, hs₂, writeU64_stackSp, writeU32_stackSp])).next (quiet_meta hwriteMeta)).next
    (quiet_info hwriteAccountInfo)).next (quiet_ix hwriteInstruction)
theorem assign_trace {sysProg a : AccountView} {owner seeds : UInt64} {s t : SvmState}
    (room : 168 ≤ s.stackSp.toNat) (run : Token2022.systemAssignWithSeeds sysProg a owner seeds 4 s = .ok () t) :
    SystemCall sysProg 168 s t := by
  unfold Token2022.systemAssignWithSeeds Token2022.writeSignerGroup at run
  svm_symexec run
  subst hreq_1
  refine system_call (pre := s₁) (hs₁ ▸ ⟨rfl, halloc⟩) ?_ hwriteInstruction_1.program hcpi hstack
  exact ((((quiet_writes (by simp only [hs₄, hs₃, hs₂, writeU64_cpiTrace, writeU32_cpiTrace])
    (by simp only [hs₄, hs₃, hs₂, writeU64_stackSp, writeU32_stackSp])).next (quiet_copy hcopy)).next
    (quiet_meta hwriteMeta)).next (quiet_info hwriteAccountInfo)).next (quiet_ix hwriteInstruction)
/-- `allocTail` invokes only the System program: every invocation it appends to the CPI trace names
    `sysProg.key` as its program. -/
theorem allocTail_system_only {payer acc sysProg : AccountView} {progId buf : Ptr} {size lamports : UInt64}
    {s t : SvmState} (room : 512 ≤ s.stackSp.toNat)
    (run : allocTail payer acc sysProg progId size lamports buf s = .ok () t) :
    ∃ invs, t.cpiTrace = s.cpiTrace ++ invs ∧ ∀ inv ∈ invs, inv.progKeyPtr = keyPtr sysProg := by
  have funded : ∃ u first, s.stackSp.toNat - 200 ≤ u.stackSp.toNat ∧ u.cpiTrace = s.cpiTrace ++ first ∧
      (∀ inv ∈ first, inv.progKeyPtr = keyPtr sysProg) ∧ (Token2022.systemAllocateWithSeeds sysProg acc size
        (buf + 8) 4 >>= fun _ => Token2022.systemAssignWithSeeds sysProg acc progId (buf + 8) 4) u = .ok () t := by
    unfold allocTail at run
    split at run
    · obtain ⟨_, u, paid, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨sp, inv, grown, prog⟩ := transfer_trace (by omega) paid
      exact ⟨u, [inv], sp, grown, fun x mem => List.mem_singleton.mp mem ▸ prog, run⟩
    · exact ⟨s, [], Nat.sub_le .., (List.append_nil _).symm, fun _ mem => (List.not_mem_nil mem).elim, run⟩
  obtain ⟨u, first, sp, grown, prog, run⟩ := funded
  obtain ⟨_, w, sized, owned⟩ := (bind_ok_iff ..).mp run
  obtain ⟨sp₂, inv₂, grown₂, prog₂⟩ := allocate_trace (by omega) sized
  obtain ⟨-, inv₃, grown₃, prog₃⟩ := assign_trace (by omega) owned
  refine ⟨first ++ [inv₂, inv₃], ?_, fun x mem => ?_⟩
  · rw [grown₃, grown₂, grown, List.append_assoc, List.append_assoc]
    rfl
  · rcases List.mem_append.mp mem with old | new
    · exact prog x old
    · rcases List.mem_cons.mp new with rfl | last
      · exact prog₂
      · exact List.mem_singleton.mp last ▸ prog₃
/-- What a successful record allocation checked in `s`, left untouched up to `mid` (the state handed to the
    System program) and invoked up to `s'`. The System program is pinned by its all-zero key, the record sits at
    the canonical program address of `[tag, k1, k2]`, the prefix writes no byte of the account input region (no
    realm, escrow, config, pool or token account) and invokes nothing, and every invocation of the whole
    instruction names `sysProg.key` as its program: no token-program call, so no `MintTo` and no transfer. -/
abbrev Allocated (s mid s' : SvmState) (acc sysProg : AccountView) (progId : Ptr) (tag : UInt32) (k1 k2 : Ptr)
    (len : UInt64) : Prop :=
  accKey s sysProg = systemProgId ∧ AtCanonicalPda s acc progId tag k1 k2 len ∧ WritesOnly s mid [] ∧
  mid.cpiTrace = s.cpiTrace ∧
  ∃ invs, s'.cpiTrace = s.cpiTrace ++ invs ∧ ∀ inv ∈ invs, inv.progKeyPtr = keyPtr sysProg
theorem allocated {payer acc sysProg : AccountView} {progId k1 k2 buf : Ptr} {tag : UInt32}
    {len size lamports : UInt64} {s mid s' : SvmState} (hLo : 616 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (pre : allocPrefix acc sysProg progId tag k1 k2 len s = .ok buf mid)
    (tail : allocTail payer acc sysProg progId size lamports buf mid = .ok () s') :
    Allocated s mid s' acc sysProg progId tag k1 k2 len := by
  have run := pre
  unfold allocPrefix at pre run
  svm_symexec pre
  obtain ⟨-, run⟩ := SymExec.step_checkSystemProg run
  obtain ⟨b, u, derive, rest⟩ := (bind_ok_iff ..).mp run
  svm_symexec rest
  have quiet : mid.cpiTrace = s.cpiTrace := hpost ▸ derivePda_trace ⟨by omega, hHi⟩ derive
  obtain ⟨invs, grown, prog⟩ := allocTail_system_only (by
    have := hstack.1
    omega) tail
  exact ⟨hsysProg, atCanonicalPda (len := len) hF₁ hHi hderivePda hreq,
    fun x high _ => input_mem_kept hF₁ hHi x (by omega), quiet, invs, quiet ▸ grown, prog⟩
/-! ## 5. Governance theorems -/
/-- `strictMajority` is exactly the natural-number strict majority `2 * yes > max(snapshot, live)`. -/
theorem strictMajority_iff (yes snapshot live : UInt64) :
    strictMajority yes snapshot live = true ↔ max snapshot.toNat live.toNat < 2 * yes.toNat := by
  unfold strictMajority
  simp only [gt_iff_lt, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_div, UInt64.reduceToNat]
  rw [maxU64_toNat]
  omega

/-- `strictVetoMajority` requires positive supply, strict `> 50%` of `max(snapshot, live)`,
    and strictly more votes than `min(origYes, max(snapshot, live) - 1)`. -/
theorem strictVetoMajority_iff (vetoYes snapshot live origYes : UInt64) :
    strictVetoMajority vetoYes snapshot live origYes = true ↔
    0 < max snapshot.toNat live.toNat ∧
    max snapshot.toNat live.toNat / 2 < vetoYes.toNat ∧
    min origYes.toNat (max snapshot.toNat live.toNat - 1) < vetoYes.toNat := by
  unfold strictVetoMajority
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt]
  have hzero : (0 : UInt64).toNat = 0 := rfl
  have htwo : (2 : UInt64).toNat = 2 := rfl
  split
  · rename_i hpos
    rw [maxU64_toNat, hzero] at hpos
    have hsub : (maxU64 snapshot live - 1).toNat = max snapshot.toNat live.toNat - 1 := by
      rw [MathAuto.toNat_sub_eq, maxU64_toNat]
      · rfl
      · rw [maxU64_toNat]
        exact hpos
    simp only [maxU64_toNat, minU64_toNat, UInt64.toNat_div, hsub, htwo, hzero]
    omega
  · rename_i hneg
    rw [maxU64_toNat, hzero] at hneg
    simp only [maxU64_toNat, hzero]
    omega

/-- Unanimous proposals (`origYes ≥ supply`) can still be vetoed by a unanimous veto (`vetoYes ≥ supply`),
    and zero supply always rejects. -/
theorem strictVetoMajority_edge_cases (vetoYes snapshot live origYes : UInt64) :
    (max snapshot.toNat live.toNat = 0 → strictVetoMajority vetoYes snapshot live origYes = false) ∧
    (0 < max snapshot.toNat live.toNat → origYes.toNat < max snapshot.toNat live.toNat →
      strictVetoMajority vetoYes snapshot live origYes = true → origYes.toNat < vetoYes.toNat) ∧
    (0 < max snapshot.toNat live.toNat → max snapshot.toNat live.toNat ≤ origYes.toNat →
      (strictVetoMajority vetoYes snapshot live origYes = true ↔
        max snapshot.toNat live.toNat ≤ vetoYes.toNat)) := by
  refine ⟨fun hz => ?_, fun _ hlt hm => ?_, fun hpos hunan => ?_⟩
  · cases h : strictVetoMajority vetoYes snapshot live origYes
    · rfl
    · have ht := (strictVetoMajority_iff ..).mp h
      omega
  · have h := (strictVetoMajority_iff ..).mp hm
    omega
  · rw [strictVetoMajority_iff]
    omega

theorem drainClosedAccount_effect {acc dest : AccountView} {s s' : SvmState}
    (h : drainClosedAccount acc dest s = .ok () s')
    (hAccLam : (acc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64)
    (hDestLam : (dest + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64)
    (hMagic : (dataPtr acc).toNat + 4 ≤ 2 ^ 64)
    (hAccMagicDisj : spansDisjoint (acc + ABI.accLamportsOffset) 8 (dataPtr acc) 4)
    (hLamDisj : spansDisjoint (acc + ABI.accLamportsOffset) 8 (dest + ABI.accLamportsOffset) 8)
    (hDestMagicDisj : spansDisjoint (dest + ABI.accLamportsOffset) 8 (dataPtr acc) 4) :
    s'.readU32 (dataPtr acc) = DEAD_MAGIC ∧
    s'.readU64 (acc + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (dest + ABI.accLamportsOffset) =
      s.readU64 (dest + ABI.accLamportsOffset) + s.readU64 (acc + ABI.accLamportsOffset) := by
  unfold drainClosedAccount at h
  svm_symexec h
  have hAccMagicDisj' : spansDisjoint (acc + ABI.accLamportsOffset) 8 (acc.dataPtr + 0) 4 := by
    simpa [AccountView.dataPtr] using hAccMagicDisj
  have hDestMagicDisj' : spansDisjoint (dest + ABI.accLamportsOffset) 8 (acc.dataPtr + 0) 4 := by
    simpa [AccountView.dataPtr] using hDestMagicDisj
  have hMagic' : (acc.dataPtr + 0).toNat + 4 ≤ 2 ^ 64 := by
    simpa using hMagic
  let fin := s₂.writeU32 (acc.dataPtr + 0) DEAD_MAGIC
  have keepAcc : fin.readU64 (acc + ABI.accLamportsOffset) = s₂.readU64 (acc + ABI.accLamportsOffset) := by
    unfold fin
    exact readU64_eq_of_memEqRange hAccLam fun x hx => by
      exact mem_writeU32_outside s₂ (acc.dataPtr + 0) x DEAD_MAGIC hMagic' (by
        intro hin
        unfold spansDisjoint at hAccMagicDisj'
        unfold inSpan at hx hin
        omega)
  have keepDest : fin.readU64 (dest + ABI.accLamportsOffset) = s₂.readU64 (dest + ABI.accLamportsOffset) := by
    unfold fin
    exact readU64_eq_of_memEqRange hDestLam fun x hx => by
      exact mem_writeU32_outside s₂ (acc.dataPtr + 0) x DEAD_MAGIC hMagic' (by
        intro hin
        unfold spansDisjoint at hDestMagicDisj'
        unfold inSpan at hx hin
        omega)
  subst hs₃ hs₂ hs₁
  refine ⟨by simp, ?_, ?_⟩
  · rw [keepAcc, SvmState.readU64_writeU64_same]
  · rw [keepDest, readU64_writeU64_disjoint_span _ _ _ _ hAccLam hDestLam hLamDisj,
      SvmState.readU64_writeU64_same]

abbrev DrainTargetChoice (_s : SvmState) (owner dest target : AccountView) (_ownerIdx : UInt8) : Prop :=
  target = dest ∨ target = owner
/-- What a successful `FinalizeProposal` checked in `s` and wrote in `s'`. -/
abbrev Finalized (s s' : SvmState) (prop realm mint : AccountView) : Prop :=
  let p := GovProposal.read s (dataPtr prop)
  let r := GovRealm.read s (dataPtr realm)
  let supply := max p.snapshotSupply.toNat (s.readU64 (dataPtr mint + 36)).toNat
  p.realm = readPubkey s (keyPtr realm) ∧ r.mint = readPubkey s (keyPtr mint) ∧
  p.votingEndSlot.toNat + r.votingPeriodSlots.toNat < 2 ^ 64 ∧
  s.slot.toNat < p.votingEndSlot.toNat + r.votingPeriodSlots.toNat ∧ p.actionKind ≠ 3 ∧ p.passed = 0 ∧
  supply < 2 * p.yesVotes.toNat ∧ supply / 2 < p.yesVotes.toNat ∧
  (SpanValid (dataPtr prop) GovProposal.size → GovProposal.read s' (dataPtr prop) = { p with passed := 1 } ∧
    WritesOnly s s' [(dataPtr prop, GovProposal.size)])
theorem gov_finalize_requires_strict_majority_and_window (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleFinalizeProposal input s = .ok () s') :
    CpiHandlerFree (handleFinalizeProposal input) ∧ ∃ n prop ix progId realm mint,
      parseIxOnly input s = .ok (n, prop, ix, progId) s ∧ nextCursor prop s = .ok realm s ∧
      nextCursor realm s = .ok mint s ∧ Finalized s s' prop realm mint := by
  refine ⟨by cpi_free, ?_⟩
  unfold handleFinalizeProposal checkRec at h
  simp only [bind_assoc] at h
  svm_symexec h
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, realm, mint, hparse, hcursor, hcursor_1, hkey, hkey_1,
    hadd, ?_, hreq_10, hreq_11, ?_, ?_, ?_⟩
  · have window := UInt64.lt_iff_toNat_lt.mp hreq_9
    rw [MathAuto.toNat_add_eq hadd] at window
    exact window
  · exact (strictMajority_iff ..).mp hreq_12
  · exact Nat.div_lt_of_lt_mul ((strictMajority_iff ..).mp hreq_12)
  · intro valid
    refine ⟨by svm_struct_update, fun x high outside => hframe.mem x fun bad => ?_⟩
    rcases bad with low | w
    · omega
    · exact outside_field outside (.head _) valid (by decide) w

/-- What a successful `VetoProposal` checked in `s` and wrote in `s'`. -/
abbrev Vetoed (s s' : SvmState) (vetoProp origProp realm mint : AccountView) : Prop :=
  let vp := GovProposal.read s (dataPtr vetoProp)
  let op := GovProposal.read s (dataPtr origProp)
  let r := GovRealm.read s (dataPtr realm)
  let supply := max vp.snapshotSupply.toNat (s.readU64 (dataPtr mint + 36)).toNat
  readPubkey s (keyPtr vetoProp) ≠ readPubkey s (keyPtr origProp) ∧
  vp.realm = readPubkey s (keyPtr realm) ∧ op.realm = readPubkey s (keyPtr realm) ∧
  r.mint = readPubkey s (keyPtr mint) ∧ vp.actionKind = 3 ∧ op.actionKind ≠ 3 ∧
  vp.targetKey = readPubkey s (keyPtr origProp) ∧ vp.passed = 0 ∧ op.passed = 1 ∧
  vp.votingEndSlot.toNat + r.votingPeriodSlots.toNat < 2 ^ 64 ∧
  s.slot.toNat < vp.votingEndSlot.toNat + r.votingPeriodSlots.toNat ∧
  0 < supply ∧ supply / 2 < vp.yesVotes.toNat ∧
  min op.yesVotes.toNat (supply - 1) < vp.yesVotes.toNat ∧
  (SpanValid (dataPtr vetoProp) GovProposal.size →
    SpanValid (dataPtr origProp) GovProposal.size →
    spansDisjoint (dataPtr vetoProp) GovProposal.size (dataPtr origProp) GovProposal.size →
    GovProposal.read s' (dataPtr vetoProp) = { vp with passed := 1 } ∧
    GovProposal.read s' (dataPtr origProp) = { op with passed := 2 } ∧
    WritesOnly s s' [(dataPtr vetoProp, GovProposal.size), (dataPtr origProp, GovProposal.size)])

theorem gov_veto_requires_strict_veto_majority_and_window (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleVetoProposal input s = .ok () s') :
    CpiHandlerFree (handleVetoProposal input) ∧ ∃ n vetoProp ix progId origProp realm mint,
      parseIxOnly input s = .ok (n, vetoProp, ix, progId) s ∧
      nextCursor vetoProp s = .ok origProp s ∧ nextCursor origProp s = .ok realm s ∧
      nextCursor realm s = .ok mint s ∧ Vetoed s s' vetoProp origProp realm mint := by
  refine ⟨by cpi_free, ?_⟩
  unfold handleVetoProposal finalizeEndSlot checkRec at h
  simp only [bind_assoc] at h
  svm_symexec h
  have hmaj := (strictVetoMajority_iff ..).mp hreq_19
  have hwin := UInt64.lt_iff_toNat_lt.mp hreq_18
  rw [MathAuto.toNat_add_eq hadd] at hwin
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, origProp, realm, mint, hparse, hcursor, hcursor_1, hcursor_2,
    hreq_12, hkey, hkey_1, hkey_2, hreq_14, hreq_15, hkey_3, hreq_16, hreq_17, hadd, hwin,
    hmaj.1, hmaj.2.1, hmaj.2.2, fun validVp validOp apart => ?_⟩
  have hvp : GovProposal.read s' (dataPtr v.2.1) =
      { GovProposal.read s (dataPtr v.2.1) with passed := 1 } := by svm_struct_update
  have hop : GovProposal.read s' (dataPtr origProp) =
      { GovProposal.read s (dataPtr origProp) with passed := 2 } := by svm_struct_update
  refine ⟨hvp, hop, fun x high outside => hframe.mem x fun bad => ?_⟩
  rcases bad with low | (w | w)
  · omega
  · exact outside_field outside (.head _) validVp (by decide) w
  · exact outside_field outside (.tail _ (.head _)) validOp (by decide) w
/-- What a successful `CastVote` checked in `s` and wrote in `s'`. The vote record sits at the canonical address
    of `[TAG_GOV_VOTE, prop.key, voter.key]`, so a voter has exactly one record per proposal. The signer is the
    escrow owner, the escrow keeps its `amount` and `owner`, and its lock moves to exactly
    `max(unlockSlot, votingEndSlot)`. -/
abbrev VoteCast (s s' : SvmState) (prop escrow voteRec voter : AccountView) (progId : Ptr) : Prop :=
  let p := GovProposal.read s (dataPtr prop)
  let e := VoteEscrow.read s (dataPtr escrow)
  let v := VoteRecord.read s (dataPtr voteRec)
  let vMagic := s.readU32 (dataPtr voteRec + VoteRecord.magicOff)
  let sameProp := vMagic == GOV_VOTE_MAGIC && decide (v.realm = p.realm) && v.proposalId == p.proposalId
  s.readU8 (voter + ABI.accIsSignerOffset) ≠ 0 ∧ e.owner = readPubkey s (keyPtr voter) ∧ e.realm = p.realm ∧
  s.slot.toNat < p.votingEndSlot.toNat ∧ 0 < e.amount.toNat ∧
  (vMagic = 0 ∨ vMagic = GOV_VOTE_MAGIC) ∧ (sameProp = false ∨ v.voted = 0) ∧
  AtCanonicalPda s voteRec progId TAG_GOV_VOTE (keyPtr prop) (keyPtr voter) 32 ∧
  (SpanValid (dataPtr prop) GovProposal.size → SpanValid (dataPtr escrow) VoteEscrow.size →
    SpanValid (dataPtr voteRec) VoteRecord.size →
    spansDisjoint (dataPtr voteRec) VoteRecord.size (dataPtr escrow) VoteEscrow.size →
    spansDisjoint (dataPtr voteRec) VoteRecord.size (dataPtr prop) GovProposal.size →
    spansDisjoint (dataPtr escrow) VoteEscrow.size (dataPtr prop) GovProposal.size →
    (VoteRecord.read s' (dataPtr voteRec)).voted = 1 ∧
    (VoteEscrow.read s' (dataPtr escrow)).unlockSlot.toNat = max e.unlockSlot.toNat p.votingEndSlot.toNat ∧
    (VoteEscrow.read s' (dataPtr escrow)).amount = e.amount ∧
    (VoteEscrow.read s' (dataPtr escrow)).owner = e.owner ∧
    (GovProposal.read s' (dataPtr prop)).yesVotes.toNat = p.yesVotes.toNat + e.amount.toNat ∧
    WritesOnly s s' [(dataPtr voteRec, VoteRecord.size), (dataPtr escrow, VoteEscrow.size),
      (dataPtr prop, GovProposal.size)])
theorem gov_castVote_no_double_vote_and_locks_past_end (input : Ptr) (s s' : SvmState)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCastVote input s = .ok () s') :
    CpiHandlerFree (handleCastVote input) ∧ ∃ n prop ix progId escrow voteRec voter,
      parseIxOnly input s = .ok (n, prop, ix, progId) s ∧ nextCursor prop s = .ok escrow s ∧
      nextCursor escrow s = .ok voteRec s ∧ nextCursor voteRec s = .ok voter s ∧
      VoteCast s s' prop escrow voteRec voter progId := by
  refine ⟨by cpi_free, ?_⟩
  unfold handleCastVote checkRec checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, escrow, voteRec, voter, hparse, hcursor, hcursor_1, hcursor_2, hreq_7, hkey,
    hreq_13, hF₁.slotEq ▸ UInt64.lt_iff_toNat_lt.mp hreq_17, UInt64.lt_iff_toNat_lt.mp hreq_18, hreq_15,
    by simpa [VoteRecord.read, GovProposal.read] using hreq_16,
    atCanonicalPda hF₁ hHi hderivePda hreq_14, fun validProp validEscrow validRec _ _ _ => ?_⟩
  have only : WritesOnly s s' [(dataPtr voteRec, VoteRecord.size), (dataPtr escrow, VoteEscrow.size),
      (v.2.1.dataPtr, GovProposal.size)] := fun x high outside => hframe.mem x fun bad => by
    rcases bad with low | ((((((w | w) | w) | w) | w) | w) | w)
    · omega
    iterate 5 exact outside_field outside (.head _) validRec (by decide) w
    · exact outside_field outside (.tail _ (.head _)) validEscrow (by decide) w
    · exact outside_field outside (.tail _ (.tail _ (.head _))) validProp (by decide) w
  clear hderivePda
  have voted : (VoteRecord.read s' (dataPtr voteRec)).voted = 1 := by svm_struct_update
  have unlock : (VoteEscrow.read s' (dataPtr escrow)).unlockSlot =
      maxU64 (VoteEscrow.read s (dataPtr escrow)).unlockSlot (GovProposal.read s v.2.1.dataPtr).votingEndSlot := by
    svm_struct_update
  have yes : (GovProposal.read s' v.2.1.dataPtr).yesVotes =
      (GovProposal.read s v.2.1.dataPtr).yesVotes + (VoteEscrow.read s (dataPtr escrow)).amount := by
    svm_struct_update
  have amount : (VoteEscrow.read s' (dataPtr escrow)).amount = (VoteEscrow.read s (dataPtr escrow)).amount := by
    svm_struct_update
  have owner : (VoteEscrow.read s' (dataPtr escrow)).owner = (VoteEscrow.read s (dataPtr escrow)).owner := by
    svm_struct_update
  rw [unlock, yes, maxU64_toNat]
  exact ⟨voted, rfl, amount, owner, MathAuto.toNat_add_eq hadd, only⟩
/-- What a successful `UnlockVoteCoins` checked in `s` before its only CPI. The last conjunct states the time
    separation from `CastVote`: once an escrow may exit, every proposal it voted on (`votingEnd ≤ unlockSlot`)
    is closed for voting (`CastVote` needs `nowSlot < votingEnd`). -/
abbrev Unlocked (s : SvmState) (realm escrow owner : AccountView) (amount : UInt64) : Prop :=
  let e := VoteEscrow.read s (dataPtr escrow)
  s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ e.owner = readPubkey s (keyPtr owner) ∧
  e.realm = readPubkey s (keyPtr realm) ∧ e.unlockSlot.toNat ≤ s.slot.toNat ∧ 0 < amount.toNat ∧
  amount.toNat ≤ e.amount.toNat ∧ ∀ votingEnd : UInt64, votingEnd.toNat ≤ e.unlockSlot.toNat →
    ¬ s.slot.toNat < votingEnd.toNat
/-- Exit path of `UnlockVoteCoins`: the source is the vault pinned in the realm, the destination is a different,
    initialized token account of the realm mint chosen by the signing owner (its delegate and close authority
    are not inspected), and in `mid` (the state handed to the transfer) the escrow is debited by exactly
    `amount`, with `owner` and `unlockSlot` unchanged. The owner's signature and the time lock are the only
    conditions: no fee, no haircut, no pause flag and no quorum. -/
abbrev Exited (s mid : SvmState) (realm escrow ownerTok vault : AccountView) (amount : UInt64) : Prop :=
  let e := VoteEscrow.read s (dataPtr escrow)
  let r := GovRealm.read s (dataPtr realm)
  r.escrowVault = readPubkey s (keyPtr vault) ∧ readPubkey s (keyPtr vault) ≠ readPubkey s (keyPtr ownerTok) ∧
  readPubkey s (dataPtr ownerTok) = r.mint ∧ s.readU8 (dataPtr ownerTok + 108) = 1 ∧
  (SpanValid (dataPtr escrow) VoteEscrow.size →
    (VoteEscrow.read mid (dataPtr escrow)).amount.toNat + amount.toNat = e.amount.toNat ∧
    (VoteEscrow.read mid (dataPtr escrow)).owner = e.owner ∧
    (VoteEscrow.read mid (dataPtr escrow)).unlockSlot = e.unlockSlot ∧
    WritesOnly s mid [(dataPtr escrow, VoteEscrow.size)])
theorem gov_unlock_owner_only_and_disjoint_from_voting (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleUnlockVoteCoins input s = .ok () s') :
    ∃ n realm ix progId escrow owner ownerTok mint vault args mid,
      parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok escrow s ∧
      nextCursor escrow s = .ok owner s ∧ nextCursor owner s = .ok ownerTok s ∧
      nextCursor ownerTok s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧ unlockPrefix input s = .ok args mid ∧
      args.2.1 = vault ∧ args.2.2.2.1 = ownerTok ∧ args.2.2.2.2.2.1 = s.readU64 (ix.ptr + 1) ∧
      Unlocked s realm escrow owner (s.readU64 (ix.ptr + 1)) ∧
      Exited s mid realm escrow ownerTok vault (s.readU64 (ix.ptr + 1)) := by
  obtain ⟨args, mid, pre, -⟩ := (bind_ok_iff ..).mp h
  have run := pre
  unfold unlockPrefix checkRec checkUserSplAccount at pre
  simp only [bind_assoc] at pre
  svm_symexec pre
  subst hret
  have unlocked := UInt64.le_iff_toNat_le.mp hreq_15
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, escrow, owner, ownerTok, mint, vault, _, mid, hparse, hcursor, hcursor_1,
    hcursor_2, hcursor_3, hcursor_4, run, rfl, rfl, rfl, ⟨hreq_7, hkey_1, hkey, unlocked,
      UInt64.lt_iff_toNat_lt.mp hreq_14, hsub, fun _ closed open_ =>
        Nat.lt_irrefl _ (Nat.lt_of_lt_of_le open_ (Nat.le_trans closed unlocked))⟩,
    hkey_3, hreq_9, hreq_12.trans hkey_2.symm, hreq_13, fun valid => ?_⟩
  have rest : (VoteEscrow.read mid (dataPtr escrow)).amount =
      (VoteEscrow.read s (dataPtr escrow)).amount - s.readU64 (v.2.2.1.ptr + 1) := by svm_struct_update
  have owned : (VoteEscrow.read mid (dataPtr escrow)).owner = (VoteEscrow.read s (dataPtr escrow)).owner := by
    svm_struct_update
  have locked : (VoteEscrow.read mid (dataPtr escrow)).unlockSlot =
      (VoteEscrow.read s (dataPtr escrow)).unlockSlot := by svm_struct_update
  have left : (VoteEscrow.read mid (dataPtr escrow)).amount.toNat = _ :=
    (congrArg UInt64.toNat rest).trans (MathAuto.toNat_sub_eq hsub)
  refine ⟨left ▸ Nat.sub_add_cancel hsub, owned, locked, fun x high outside => hframe.mem x fun bad => ?_⟩
  · rcases bad with low | w
    · omega
    · exact outside_field outside (.head _) valid (by decide) w
/-- What a successful `InitGovRealm` checked in `s` and pinned in `s'`: the mint has no freeze authority, the
    escrow vault is a token account of that mint with no delegate and no close authority, and its key is stored
    in the realm. -/
abbrev RealmPinned (s s' : SvmState) (realm mint vault : AccountView) : Prop :=
  s.readU32 (dataPtr mint + 46) = 0 ∧
  (AboveStack (dataPtr vault) 165 → AboveStack (keyPtr mint) 32 →
    readPubkey s (dataPtr vault) = readPubkey s (keyPtr mint) ∧ s.readU32 (dataPtr vault + 72) = 0 ∧
    s.readU32 (dataPtr vault + 129) = 0) ∧
  (SpanValid (dataPtr realm) GovRealm.size → WritesOnly s s' [(dataPtr realm, GovRealm.size)] ∧
    (spansDisjoint (dataPtr realm) GovRealm.size (keyPtr vault) 32 → AboveStack (keyPtr vault) 32 →
      (GovRealm.read s' (dataPtr realm)).escrowVault = readPubkey s (keyPtr vault)))
theorem gov_init_pins_unfreezable_single_vault (input : Ptr) (s s' : SvmState) (hLo : 145 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleInitGovRealm input s = .ok () s') :
    ∃ n realm ix progId mint vault, parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
      nextCursor realm s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧ RealmPinned s s' realm mint vault := by
  unfold handleInitGovRealm checkRec checkSplMint checkSplAccount checkUserSplAccount at h
  simp only [bind_assoc] at h
  svm_symexec h
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, mint, vault, hparse, hcursor, hcursor_1, hreq_9, fun aboveVault aboveMint => ?_,
    fun valid => ⟨fun x high outside => hframe.mem x fun bad => ?_, fun apart aboveKey => ?_⟩⟩
  · rw [← input_pubkey_kept hF₁ hHi ⟨aboveVault.1, Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) aboveVault.2⟩,
      ← input_pubkey_kept hF₁ hHi aboveMint, ← input_u32_kept hF₁ hHi aboveVault (off := 72) (by decide),
      ← input_u32_kept hF₁ hHi aboveVault (off := 129) (by decide)]
    exact ⟨hreq_13, hreq_16, hreq_17⟩
  · rcases bad with low | ((((((w | w) | w) | w) | w) | w) | w)
    · omega
    all_goals exact outside_field outside (.head _) valid (by decide) w
  · refine copied_key_at_entry valid (by decide) apart aboveKey hHi hframe (fun x w => ?_) hcopy_1
    rcases w with (((((w | w) | w) | w) | w) | w) | w
    all_goals exact inSpan_of_field valid (by decide) w
/-- A successful `CreateProposal` requires the fresh proposal account to sign. -/
theorem createProposal_requires_prop_signer (input : Ptr) (s s' : SvmState)
    (h : handleCreateProposal input s = .ok () s') :
    ∃ n realm ix progId prop,
      parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok prop s ∧
      s.readU8 (prop + ABI.accIsSignerOffset) ≠ 0 := by
  unfold handleCreateProposal checkRec checkSized at h
  simp only [bind_assoc] at h
  svm_symexec h 20
  exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, hparse, hcursor, hreq_7⟩

/-- A successful `CreateProposal` writes only the realm and the fresh proposal. -/
theorem gov_createProposal_writes_only_realm_and_proposal (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCreateProposal input s = .ok () s') :
    CpiHandlerFree (handleCreateProposal input) ∧ ∃ n realm ix progId prop,
      parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok prop s ∧
      (SpanValid (dataPtr realm) GovRealm.size → SpanValid (dataPtr prop) GovProposal.size →
        WritesOnly s s' [(dataPtr realm, GovRealm.size), (dataPtr prop, GovProposal.size)]) := by
  refine ⟨by cpi_free, ?_⟩
  unfold handleCreateProposal checkRec checkSized at h
  simp only [bind_assoc] at h
  svm_symexec h
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, hparse, hcursor, fun validRealm validProp x high outside =>
    hframe.mem x fun bad => ?_⟩
  rcases bad with low | ((((((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w)
  · omega
  · exact outside_field outside (.head _) validRealm (by decide) w
  all_goals exact outside_field outside (.tail _ (.head _)) validProp (by decide) w
/-- What a successful `LockVoteCoins` checked in `s` and credited in `mid` (the state handed to the transfer):
    the voter signed, the destination is the vault pinned in the realm, an existing escrow belongs to the voter,
    and the escrow grows by exactly `amount` while an existing lock slot and owner are unchanged. A fresh escrow
    (`magic = 0`) is stamped with the escrow magic, an open lock slot and the realm key, whatever its other bytes
    held. On both paths the owner recorded in `mid` is the signing voter's key. -/
abbrev Locked (s mid : SvmState) (realm escrow voter vault : AccountView) (amount : UInt64) : Prop :=
  let e := VoteEscrow.read s (dataPtr escrow)
  let e' := VoteEscrow.read mid (dataPtr escrow)
  s.readU8 (voter + ABI.accIsSignerOffset) ≠ 0 ∧
  (e.magic = 0 → s.readU8 (escrow + ABI.accIsSignerOffset) ≠ 0) ∧
  (GovRealm.read s (dataPtr realm)).escrowVault = readPubkey s (keyPtr vault) ∧ 0 < amount.toNat ∧
  (e.magic ≠ 0 → e.owner = readPubkey s (keyPtr voter)) ∧
  (SpanValid (dataPtr escrow) VoteEscrow.size →
    e'.amount.toNat = (if e.magic = 0 then 0 else e.amount.toNat) + amount.toNat ∧
    (e.magic ≠ 0 → e'.owner = e.owner ∧ e'.unlockSlot = e.unlockSlot) ∧
    (e.magic = 0 → e'.magic = GOV_ESCROW_MAGIC ∧ e'.unlockSlot = 0) ∧
    (spansDisjoint (dataPtr escrow) VoteEscrow.size (keyPtr voter) 32 → AboveStack (keyPtr voter) 32 →
      VoteEscrow.get_owner (dataPtr escrow) mid = .ok (readPubkey s (keyPtr voter)) mid ∧
      e'.owner = readPubkey s (keyPtr voter)) ∧
    (e.magic = 0 → spansDisjoint (dataPtr escrow) VoteEscrow.size (keyPtr realm) 32 →
      AboveStack (keyPtr realm) 32 → e'.realm = readPubkey s (keyPtr realm)) ∧
    WritesOnly s mid [(dataPtr escrow, VoteEscrow.size)])
theorem gov_lock_credits_exact_amount (input : Ptr) (s s' : SvmState) (hLo : 145 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleLockVoteCoins input s = .ok () s') :
    ∃ n realm ix progId escrow voter voterTok mint vault args mid,
      parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok escrow s ∧
      nextCursor escrow s = .ok voter s ∧ nextCursor voter s = .ok voterTok s ∧
      nextCursor voterTok s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧ lockPrefix input s = .ok args mid ∧
      args.2.2.2.1 = vault ∧ args.2.2.2.2.2.1 = s.readU64 (ix.ptr + 1) ∧
      Locked s mid realm escrow voter vault (s.readU64 (ix.ptr + 1)) := by
  obtain ⟨args, mid, pre, -⟩ := (bind_ok_iff ..).mp h
  have run := pre
  unfold lockPrefix checkRec checkSized checkSplMint checkSplAccount checkUserSplAccount at pre
  simp only [bind_assoc] at pre
  svm_symexec +split pre
  · clear hderivePda
    subst hret
    refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, escrow, voter, voterTok, mint, vault, _, mid, hparse, hcursor,
      hcursor_1, hcursor_2, hcursor_3, hcursor_4, run, rfl, rfl, hreq_7, fun _ => hreq_14, hkey_1,
      UInt64.lt_iff_toNat_lt.mp hreq_12, fun live => (live hc).elim, fun valid => ?_⟩
    rw [ite_eq_left hc] at hadd
    rw [ite_eq_left (beq_iff_eq.mpr hc)] at hs₆
    have total : (VoteEscrow.read mid (dataPtr escrow)).amount = 0 + s.readU64 (v.2.2.1.ptr + 1) := by
      svm_struct_update
    have stamped : (VoteEscrow.read mid (dataPtr escrow)).magic = GOV_ESCROW_MAGIC := by svm_struct_update
    have opened : (VoteEscrow.read mid (dataPtr escrow)).unlockSlot = 0 := by svm_struct_update
    have tail : ∀ y, ¬ (SymExec.WSpan (dataPtr escrow + VoteEscrow.unlockSlotOff) 8 y ∨
        SymExec.WSpan (dataPtr escrow + VoteEscrow.amountOff) 8 y) → mid.mem y = s₄.mem y := fun y out => by
      rw [hs₆, hs₅, mem_writeU64_outside_span _ _ y _ (field_fits valid (by decide)) fun w =>
          out (.inr (wspan_of_inSpan w)),
        mem_writeU64_outside_span _ _ y _ (field_fits valid (by decide)) fun w =>
          out (.inl (wspan_of_inSpan w))]
    have owner : spansDisjoint (dataPtr escrow) VoteEscrow.size (keyPtr voter) 32 → AboveStack (keyPtr voter) 32 →
        (VoteEscrow.read mid (dataPtr escrow)).owner = readPubkey s (keyPtr voter) := fun apart above =>
      copied_key_then_kept valid (by decide) apart above hHi hframe (fun x w => by
        rcases w with (((w | w) | w) | w) | w
        all_goals exact inSpan_of_field valid (by decide) w) hcopy_1 tail fun y w => by
        rcases w with w | w
        all_goals exact field_misses_key valid (by decide) (by decide) (by decide) w
    refine ⟨?_, fun live => (live hc).elim, fun _ => ⟨stamped, opened⟩, fun apart above =>
      ⟨(get_owner_reads ..).trans (congrArg (SvmStep.ok · mid) (owner apart above)), owner apart above⟩,
      fun _ apart above => ?_,
      fun x high outside => hframe.mem x fun bad => ?_⟩
    · rw [total, ite_eq_left (show (VoteEscrow.read s (dataPtr escrow)).magic = 0 from hc)]
      exact MathAuto.toNat_add_eq hadd
    · have sp : s₃.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF₃.spLe (by
        rw [hs₂]
        exact Nat.le_trans hF₁.spLe hHi)
      refine copied_key_then_kept (W₂ := fun y => y.toNat < STACK_MEM_HI.toNat ∨
          SymExec.WSpan (dataPtr escrow + VoteEscrow.ownerOff) 32 y ∨
          SymExec.WSpan (dataPtr escrow + VoteEscrow.unlockSlotOff) 8 y ∨
          SymExec.WSpan (dataPtr escrow + VoteEscrow.amountOff) 8 y) valid (by decide) apart above hHi hframe
        (fun x w => ?_) hcopy (fun y out => (tail y fun w => out (.inr (.inr w))).trans (hF₄.mem y fun bad =>
          out (bad.elim (fun low => .inl (Nat.lt_of_lt_of_le low sp)) fun w => .inr (.inl w)))) fun y w => ?_
      · rcases w with (((w | w) | w) | w) | w
        all_goals exact inSpan_of_field valid (by decide) w
      · rcases w with low | w | w | w
        · exact ⟨.inl low, below_misses_key valid (by decide) low⟩
        all_goals exact field_misses_key valid (by decide) (by decide) (by decide) w
    · rcases bad with low | ((((w | w) | w) | w) | w)
      · omega
      all_goals exact outside_field outside (.head _) valid (by decide) w
  · clear hderivePda
    subst hret
    refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, escrow, voter, voterTok, mint, vault, _, mid, hparse, hcursor,
      hcursor_1, hcursor_2, hcursor_3, hcursor_4, run, rfl, rfl, hreq_7, fun fresh => absurd fresh hc, hkey_1,
      UInt64.lt_iff_toNat_lt.mp hreq_12, fun _ => hreq_15.resolve_left hc, fun valid => ?_⟩
    rw [ite_eq_right hc] at hadd
    rw [ite_eq_right (mt beq_iff_eq.mp hc)] at hs₂
    have total : (VoteEscrow.read mid (dataPtr escrow)).amount =
        (VoteEscrow.read s (dataPtr escrow)).amount + s.readU64 (v.2.2.1.ptr + 1) := by svm_struct_update
    have owned : (VoteEscrow.read mid (dataPtr escrow)).owner = (VoteEscrow.read s (dataPtr escrow)).owner := by
      svm_struct_update
    have locked : (VoteEscrow.read mid (dataPtr escrow)).unlockSlot =
        (VoteEscrow.read s (dataPtr escrow)).unlockSlot := by svm_struct_update
    have owner := owned.trans (hreq_15.resolve_left hc)
    refine ⟨?_, fun _ => ⟨owned, locked⟩, fun fresh => (hc fresh).elim, fun _ _ =>
      ⟨(get_owner_reads ..).trans (congrArg (SvmStep.ok · mid) owner), owner⟩, fun fresh => (hc fresh).elim,
      fun x high outside => hframe.mem x fun bad => ?_⟩
    · rw [total, ite_eq_right (show ¬ (VoteEscrow.read s (dataPtr escrow)).magic = 0 from hc)]
      exact MathAuto.toNat_add_eq hadd
    · rcases bad with low | w
      · omega
      · exact outside_field outside (.head _) valid (by decide) w

theorem gov_lock_fresh_escrow_requires_escrow_signer (input : Ptr) (s s' : SvmState)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleLockVoteCoins input s = .ok () s') :
    ∃ n realm ix progId escrow voter voterTok mint vault args mid,
      parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
      nextCursor realm s = .ok escrow s ∧
      nextCursor escrow s = .ok voter s ∧
      nextCursor voter s = .ok voterTok s ∧
      nextCursor voterTok s = .ok mint s ∧
      nextCursor mint s = .ok vault s ∧
      lockPrefix input s = .ok args mid ∧
      ((VoteEscrow.read s (dataPtr escrow)).magic = 0 →
        s.readU8 (escrow + ABI.accIsSignerOffset) ≠ 0) := by
  obtain ⟨n, realm, ix, progId, escrow, voter, voterTok, mint, vault, args, mid, hparse, hcursor,
    hcursor_1, hcursor_2, hcursor_3, hcursor_4, hlock, -, -, hlocked⟩ :=
    gov_lock_credits_exact_amount input s s' hLo hHi h
  exact ⟨n, realm, ix, progId, escrow, voter, voterTok, mint, vault, args, mid, hparse, hcursor,
    hcursor_1, hcursor_2, hcursor_3, hcursor_4, hlock, hlocked.2.1⟩

theorem gov_closeVoteEscrow_owner_signed_and_drains (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (_hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseVoteEscrow input s = .ok () s') :
    ∃ n escrow ix progId owner dest target pre,
      parseIxOnly input s = .ok (n, escrow, ix, progId) s ∧
      nextCursor escrow s = .ok owner s ∧
      nextCursor owner s = .ok dest s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      (VoteEscrow.read s (dataPtr escrow)).owner = readPubkey s (keyPtr owner) ∧
      (VoteEscrow.read s (dataPtr escrow)).amount = 0 ∧
      (VoteEscrow.read s (dataPtr escrow)).unlockSlot.toNat ≤ s.slot.toNat ∧
      DrainTargetChoice pre owner dest target 1 ∧
      (SpanValid (dataPtr escrow) VoteEscrow.size →
        (VoteEscrow.read pre (dataPtr escrow)).amount = 0 ∧
        (VoteEscrow.read pre (dataPtr escrow)).unlockSlot = 0) ∧
      drainClosedAccount escrow target pre = .ok () s' := by
  unfold handleCloseVoteEscrow checkRec at h
  svm_symexec h
  unfold resolveDrainDest at h
  simp only [bind_assoc] at h
  svm_symexec +split h
  · exact ⟨n, escrow, _, progId, owner, dest, dest, s₃, hparse, hcursor, hcursor_1, hreq_5, hkey,
      hreq_6, UInt64.le_iff_toNat_le.mp hreq_7, Or.inl rfl, fun valid => by
        have hs₂' : VoteEscrow.set_amount (dataPtr escrow) 0 s₁ = .ok () s₂ := by
          simpa [VoteEscrow.set_amount] using hs₂
        have hs₃' : VoteEscrow.set_unlockSlot (dataPtr escrow) 0 s₂ = .ok () s₃ := by
          simpa [VoteEscrow.set_unlockSlot] using hs₃
        have amtStep := VoteEscrow.set_amount_read (dataPtr escrow) 0 valid hs₂'
        have unlockStep := VoteEscrow.set_unlockSlot_read (dataPtr escrow) 0 valid hs₃'
        have zeroAmt : (VoteEscrow.read s₃ (dataPtr escrow)).amount = 0 := by
          have keepAmt : (VoteEscrow.read s₃ (dataPtr escrow)).amount =
              (VoteEscrow.read s₂ (dataPtr escrow)).amount := by
            simpa using congrArg VoteEscrow.amount unlockStep
          have setAmt : (VoteEscrow.read s₂ (dataPtr escrow)).amount = 0 := by
            simpa using congrArg VoteEscrow.amount amtStep
          exact keepAmt.trans setAmt
        have zeroUnlock : (VoteEscrow.read s₃ (dataPtr escrow)).unlockSlot = 0 := by
          simpa using congrArg VoteEscrow.unlockSlot unlockStep
        exact ⟨zeroAmt, zeroUnlock⟩, h⟩
  · exact ⟨n, escrow, _, progId, owner, dest, owner, s₃, hparse, hcursor, hcursor_1, hreq_5, hkey,
      hreq_6, UInt64.le_iff_toNat_le.mp hreq_7, Or.inr rfl, fun valid => by
        have hs₂' : VoteEscrow.set_amount (dataPtr escrow) 0 s₁ = .ok () s₂ := by
          simpa [VoteEscrow.set_amount] using hs₂
        have hs₃' : VoteEscrow.set_unlockSlot (dataPtr escrow) 0 s₂ = .ok () s₃ := by
          simpa [VoteEscrow.set_unlockSlot] using hs₃
        have amtStep := VoteEscrow.set_amount_read (dataPtr escrow) 0 valid hs₂'
        have unlockStep := VoteEscrow.set_unlockSlot_read (dataPtr escrow) 0 valid hs₃'
        have zeroAmt : (VoteEscrow.read s₃ (dataPtr escrow)).amount = 0 := by
          have keepAmt : (VoteEscrow.read s₃ (dataPtr escrow)).amount =
              (VoteEscrow.read s₂ (dataPtr escrow)).amount := by
            simpa using congrArg VoteEscrow.amount unlockStep
          have setAmt : (VoteEscrow.read s₂ (dataPtr escrow)).amount = 0 := by
            simpa using congrArg VoteEscrow.amount amtStep
          exact keepAmt.trans setAmt
        have zeroUnlock : (VoteEscrow.read s₃ (dataPtr escrow)).unlockSlot = 0 := by
          simpa using congrArg VoteEscrow.unlockSlot unlockStep
        exact ⟨zeroAmt, zeroUnlock⟩, h⟩

theorem gov_closeVoteRecord_owner_signed_and_drains (input : Ptr) (s s' : SvmState)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseVoteRecord input s = .ok () s') :
    ∃ n voteRec ix progId prop voter dest target entry pre,
      parseIxOnly input s = .ok (n, voteRec, ix, progId) s ∧
      nextCursor voteRec s = .ok prop s ∧
      nextCursor prop s = .ok voter s ∧
      nextCursor voter s = .ok dest s ∧
      SymExec.SymFrame (fun _ => False) s entry ∧
      entry.readU8 (voter + ABI.accIsSignerOffset) ≠ 0 ∧
      (VoteRecord.read entry (dataPtr voteRec)).voter = readPubkey entry (keyPtr voter) ∧
      AtCanonicalPda s voteRec progId TAG_GOV_VOTE (keyPtr prop) (keyPtr voter) 32 ∧
      DrainTargetChoice pre voter dest target 2 ∧
      (((readPubkey entry (ownerPtr prop) = readPubkey entry progId ∧
          entry.readU64 (prop + ABI.accDataLenOffset) = GovProposal.size ∧
          entry.readU32 (dataPtr prop + GovProposal.magicOff) = GOV_PROP_MAGIC) ∧
        (((VoteRecord.read entry (dataPtr voteRec)).realm = (GovProposal.read entry (dataPtr prop)).realm ∧
            (VoteRecord.read entry (dataPtr voteRec)).proposalId =
              (GovProposal.read entry (dataPtr prop)).proposalId) →
          (GovProposal.read entry (dataPtr prop)).votingEndSlot.toNat ≤ entry.slot.toNat)) ∨
        (readPubkey entry (ownerPtr prop) = readPubkey entry progId ∧
          entry.readU64 (prop + ABI.accDataLenOffset) = GovProposal.size ∧
          entry.readU32 (dataPtr prop + GovProposal.magicOff) = DEAD_MAGIC) ∨
        (entry.readU64 (prop + ABI.accDataLenOffset) = 0 ∧
          entry.readU64 (prop + ABI.accLamportsOffset) = 0)) ∧
      (VoteRecord.read pre (dataPtr voteRec)).voted = 0 ∧
      drainClosedAccount voteRec target pre = .ok () s' := by
  unfold handleCloseVoteRecord checkRec checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec +split h
  all_goals try omega
  all_goals try exact hLo
  · have cleared : (VoteRecord.read s₃ (dataPtr v.2.fst)).voted = 0 := by
      svm_struct_update
    have liveInfo :
        (readPubkey s₁ (ownerPtr prop) = readPubkey s₁ v.2.2.snd ∧
            s₁.readU64 (prop + ABI.accDataLenOffset) = GovProposal.size ∧
            s₁.readU32 (dataPtr prop + GovProposal.magicOff) = GOV_PROP_MAGIC) ∧
          (((VoteRecord.read s₁ (dataPtr v.2.fst)).realm = (GovProposal.read s₁ (dataPtr prop)).realm ∧
              (VoteRecord.read s₁ (dataPtr v.2.fst)).proposalId =
                (GovProposal.read s₁ (dataPtr prop)).proposalId) →
            (GovProposal.read s₁ (dataPtr prop)).votingEndSlot.toNat ≤ s₁.slot.toNat) := by
      refine ⟨⟨hc_1.1.1, hc, hc_1.2⟩, ?_⟩
      intro sameProp
      rcases hreq_8 with mismatch | late
      · have hRealm : readPubkey s₁ (v.2.fst.dataPtr + VoteRecord.realmOff) =
            readPubkey s₁ (dataPtr prop + GovProposal.realmOff) := by
          simpa [VoteRecord.read, GovProposal.read] using sameProp.1
        have hProposal : s₁.readU64 (v.2.fst.dataPtr + VoteRecord.proposalIdOff) =
            s₁.readU64 (dataPtr prop + GovProposal.proposalIdOff) := by
          simpa [VoteRecord.read, GovProposal.read] using sameProp.2
        have sameBool :
            (decide
                  (readPubkey s₁ (v.2.fst.dataPtr + VoteRecord.realmOff) =
                    readPubkey s₁ (dataPtr prop + GovProposal.realmOff)) &&
                s₁.readU64 (v.2.fst.dataPtr + VoteRecord.proposalIdOff) ==
                  s₁.readU64 (dataPtr prop + GovProposal.proposalIdOff)) = true := by
          simp [hRealm, hProposal]
        have impossible : (true : Bool) = false := sameBool.symm.trans mismatch
        cases impossible
      · simpa [GovProposal.read] using UInt64.le_iff_toNat_le.mp late
    unfold resolveDrainDest at h
    simp only [bind_assoc] at h
    svm_symexec +split h
    · refine ⟨v.1, v.2.fst, v.2.snd.fst, v.2.snd.snd, prop, voter, dest, dest, s₁, s₃,
        hparse, hcursor, hcursor_1, hcursor_2, hF₁, hreq_6, ?_,
        atCanonicalPda hF₁ hHi hderivePda hreq_4, Or.inl rfl, Or.inl liveInfo, cleared, h⟩
      simpa [VoteRecord.read] using hreq_7
    · refine ⟨v.1, v.2.fst, v.2.snd.fst, v.2.snd.snd, prop, voter, dest, voter, s₁, s₃,
        hparse, hcursor, hcursor_1, hcursor_2, hF₁, hreq_6, ?_,
        atCanonicalPda hF₁ hHi hderivePda hreq_4, Or.inr rfl, Or.inl liveInfo, cleared, h⟩
      simpa [VoteRecord.read] using hreq_7
  · have cleared : (VoteRecord.read s₂ (dataPtr v.2.fst)).voted = 0 := by
      svm_struct_update
    have closedOrGc :
        (readPubkey s₁ (ownerPtr prop) = readPubkey s₁ v.2.2.snd ∧
            s₁.readU64 (prop + ABI.accDataLenOffset) = GovProposal.size ∧
            s₁.readU32 (dataPtr prop + GovProposal.magicOff) = DEAD_MAGIC) ∨
          (s₁.readU64 (prop + ABI.accDataLenOffset) = 0 ∧
            s₁.readU64 (prop + ABI.accLamportsOffset) = 0) := by
      rcases hreq_8 with dead | gc
      · exact Or.inl ⟨dead.1.1, dead.1.2, dead.2⟩
      · exact Or.inr gc
    unfold resolveDrainDest at h
    simp only [bind_assoc] at h
    svm_symexec +split h
    · refine ⟨v.1, v.2.fst, v.2.snd.fst, v.2.snd.snd, prop, voter, dest, dest, s₁, s₂,
        hparse, hcursor, hcursor_1, hcursor_2, hF₁, hreq_6, ?_, atCanonicalPda hF₁ hHi hderivePda hreq_4,
        Or.inl rfl, Or.inr closedOrGc, cleared, h⟩
      simpa [VoteRecord.read] using hreq_7
    · refine ⟨v.1, v.2.fst, v.2.snd.fst, v.2.snd.snd, prop, voter, dest, voter, s₁, s₂,
        hparse, hcursor, hcursor_1, hcursor_2, hF₁, hreq_6, ?_, atCanonicalPda hF₁ hHi hderivePda hreq_4,
        Or.inr rfl, Or.inr closedOrGc, cleared, h⟩
      simpa [VoteRecord.read] using hreq_7
  · have cleared : (VoteRecord.read s₂ (dataPtr v.2.fst)).voted = 0 := by
      svm_struct_update
    have closedOrGc :
        (readPubkey s₁ (ownerPtr prop) = readPubkey s₁ v.2.2.snd ∧
            s₁.readU64 (prop + ABI.accDataLenOffset) = GovProposal.size ∧
            s₁.readU32 (dataPtr prop + GovProposal.magicOff) = DEAD_MAGIC) ∨
          (s₁.readU64 (prop + ABI.accDataLenOffset) = 0 ∧
            s₁.readU64 (prop + ABI.accLamportsOffset) = 0) := by
      rcases hreq_8 with bad | good
      · exact (hc bad.1.2).elim
      · exact Or.inr good
    unfold resolveDrainDest at h
    simp only [bind_assoc] at h
    svm_symexec +split h
    · refine ⟨v.1, v.2.fst, v.2.snd.fst, v.2.snd.snd, prop, voter, dest, dest, s₁, s₂,
        hparse, hcursor, hcursor_1, hcursor_2, hF₁, hreq_6, ?_, atCanonicalPda hF₁ hHi hderivePda hreq_4,
        Or.inl rfl, Or.inr closedOrGc, cleared, h⟩
      simpa [VoteRecord.read] using hreq_7
    · refine ⟨v.1, v.2.fst, v.2.snd.fst, v.2.snd.snd, prop, voter, dest, voter, s₁, s₂,
        hparse, hcursor, hcursor_1, hcursor_2, hF₁, hreq_6, ?_, atCanonicalPda hF₁ hHi hderivePda hreq_4,
        Or.inr rfl, Or.inr closedOrGc, cleared, h⟩
      simpa [VoteRecord.read] using hreq_7

theorem gov_closeProposal_drains_after_finalize_window (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (_hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseProposal input s = .ok () s') :
    ∃ n prop ix progId realm dest pre,
      parseIxOnly input s = .ok (n, prop, ix, progId) s ∧
      nextCursor prop s = .ok realm s ∧
      nextCursor realm s = .ok dest s ∧
      (GovProposal.read s (dataPtr prop)).realm = readPubkey s (keyPtr realm) ∧
      ((GovProposal.read s (dataPtr prop)).passed = 0 ∨
        (GovProposal.read s (dataPtr prop)).actionKind = 3) ∧
      (GovProposal.read s (dataPtr prop)).votingEndSlot.toNat +
          (GovRealm.read s (dataPtr realm)).votingPeriodSlots.toNat < 2 ^ 64 ∧
      (GovProposal.read s (dataPtr prop)).votingEndSlot.toNat +
          (GovRealm.read s (dataPtr realm)).votingPeriodSlots.toNat ≤ s.slot.toNat ∧
      drainClosedAccount prop dest pre = .ok () s' := by
  unfold handleCloseProposal finalizeEndSlot checkRec at h
  svm_symexec h
  have hFit : (GovProposal.read s (dataPtr prop)).votingEndSlot.toNat +
      (GovRealm.read s (dataPtr realm)).votingPeriodSlots.toNat < 2 ^ 64 := by
    simpa [GovProposal.read, GovRealm.read] using hadd
  have hClosed : (GovProposal.read s (dataPtr prop)).votingEndSlot.toNat +
      (GovRealm.read s (dataPtr realm)).votingPeriodSlots.toNat ≤ s.slot.toNat := by
    have closed := UInt64.le_iff_toNat_le.mp hreq_9
    rw [MathAuto.toNat_add_eq hadd] at closed
    exact closed
  exact ⟨n, prop, _, progId, realm, dest, _, hparse, hcursor, hcursor_1, hkey, hreq_8, hFit,
    hClosed, h⟩

theorem gov_closeVoteRecord_later_slots_cannot_cast
    (inputClose inputCast : Ptr) (sClose sClose' sCast sCast' : SvmState)
    (hLoClose : 145 ≤ sClose.stackSp.toNat) (hHiClose : sClose.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLoCast : 145 ≤ sCast.stackSp.toNat) (hHiCast : sCast.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (close : handleCloseVoteRecord inputClose sClose = .ok () sClose')
    (cast : handleCastVote inputCast sCast = .ok () sCast') :
    ∃ nClose voteRecClose ixClose progIdClose propClose voterClose destClose entryClose
      nCast propCast ixCast progIdCast escrowCast voteRecCast voterCast,
      parseIxOnly inputClose sClose = .ok (nClose, voteRecClose, ixClose, progIdClose) sClose ∧
      nextCursor voteRecClose sClose = .ok propClose sClose ∧
      nextCursor propClose sClose = .ok voterClose sClose ∧
      nextCursor voterClose sClose = .ok destClose sClose ∧
      SymExec.SymFrame (fun _ => False) sClose entryClose ∧
      parseIxOnly inputCast sCast = .ok (nCast, propCast, ixCast, progIdCast) sCast ∧
      nextCursor propCast sCast = .ok escrowCast sCast ∧
      nextCursor escrowCast sCast = .ok voteRecCast sCast ∧
      nextCursor voteRecCast sCast = .ok voterCast sCast ∧
      (((readPubkey entryClose (ownerPtr propClose) = readPubkey entryClose progIdClose ∧
          entryClose.readU64 (propClose + ABI.accDataLenOffset) = GovProposal.size ∧
          entryClose.readU32 (dataPtr propClose + GovProposal.magicOff) = GOV_PROP_MAGIC) ∧
        (VoteRecord.read entryClose (dataPtr voteRecClose)).realm =
          (GovProposal.read entryClose (dataPtr propClose)).realm ∧
        (VoteRecord.read entryClose (dataPtr voteRecClose)).proposalId =
          (GovProposal.read entryClose (dataPtr propClose)).proposalId) →
        sClose.slot.toNat ≤ sCast.slot.toNat →
        (GovProposal.read entryClose (dataPtr propClose)).votingEndSlot =
          (GovProposal.read sCast (dataPtr propCast)).votingEndSlot →
        False) := by
  obtain ⟨nClose, voteRecClose, ixClose, progIdClose, propClose, voterClose, destClose, _, entryClose,
    preClose, hpClose, hc1, hc2, hc3, hEntryClose, -, -, -, -, hCloseInfo, -, -⟩ :=
    gov_closeVoteRecord_owner_signed_and_drains inputClose sClose sClose' hLoClose hHiClose close
  obtain ⟨-, nCast, propCast, ixCast, progIdCast, escrowCast, voteRecCast, voterCast,
    hpCast, hh1, hh2, hh3, hCastInfo⟩ :=
    gov_castVote_no_double_vote_and_locks_past_end inputCast sCast sCast' hLoCast hHiCast cast
  rcases hCastInfo with ⟨-, -, -, hCastEarly, _, _, _, _, _⟩
  refine ⟨nClose, voteRecClose, ixClose, progIdClose, propClose, voterClose, destClose, entryClose,
    nCast, propCast, ixCast, progIdCast, escrowCast, voteRecCast, voterCast,
    hpClose, hc1, hc2, hc3, hEntryClose, hpCast, hh1, hh2, hh3, ?_⟩
  intro hLive hLater sameEnd
  have hCloseLate : (GovProposal.read entryClose (dataPtr propClose)).votingEndSlot.toNat ≤ entryClose.slot.toNat := by
    rcases hCloseInfo with hLiveInfo | hClosedOrGc
    · exact hLiveInfo.2 ⟨hLive.2.1, hLive.2.2⟩
    · rcases hClosedOrGc with hClosed | hGc
      · have impossible : GOV_PROP_MAGIC = DEAD_MAGIC := by
          exact hLive.1.2.2.symm.trans hClosed.2.2
        cases impossible
      · have impossible : GovProposal.size = 0 := by
          exact hLive.1.2.1.symm.trans hGc.1
        simp [GovProposal.size] at impossible
  have hCloseLate' : (GovProposal.read entryClose (dataPtr propClose)).votingEndSlot.toNat ≤ sCast.slot.toNat := by
    exact Nat.le_trans (by simpa [hEntryClose.slotEq] using hCloseLate) hLater
  have hCastLate : (GovProposal.read sCast (dataPtr propCast)).votingEndSlot.toNat ≤ sCast.slot.toNat := by
    simpa [sameEnd] using hCloseLate'
  exact Nat.not_lt_of_ge hCastLate hCastEarly

theorem gov_closeProposal_later_slots_cannot_finalize
    (inputClose inputFin : Ptr) (sClose sClose' sFin sFin' : SvmState)
    (hLoClose : 41 ≤ sClose.stackSp.toNat) (hHiClose : sClose.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLoFin : 41 ≤ sFin.stackSp.toNat) (hHiFin : sFin.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (close : handleCloseProposal inputClose sClose = .ok () sClose')
    (fin : handleFinalizeProposal inputFin sFin = .ok () sFin') :
    ∃ nClose propClose ixClose progIdClose realmClose destClose
      nFin propFin ixFin progIdFin realmFin mintFin,
      parseIxOnly inputClose sClose = .ok (nClose, propClose, ixClose, progIdClose) sClose ∧
      nextCursor propClose sClose = .ok realmClose sClose ∧
      nextCursor realmClose sClose = .ok destClose sClose ∧
      parseIxOnly inputFin sFin = .ok (nFin, propFin, ixFin, progIdFin) sFin ∧
      nextCursor propFin sFin = .ok realmFin sFin ∧
      nextCursor realmFin sFin = .ok mintFin sFin ∧
      (sClose.slot.toNat ≤ sFin.slot.toNat →
        (GovProposal.read sClose (dataPtr propClose)).votingEndSlot =
          (GovProposal.read sFin (dataPtr propFin)).votingEndSlot →
        (GovRealm.read sClose (dataPtr realmClose)).votingPeriodSlots =
          (GovRealm.read sFin (dataPtr realmFin)).votingPeriodSlots →
        False) := by
  obtain ⟨nClose, propClose, ixClose, progIdClose, realmClose, destClose, preClose, hpClose, hc1,
    hc2, _, _, _, hCloseLate, -⟩ :=
    gov_closeProposal_drains_after_finalize_window inputClose sClose sClose' hLoClose hHiClose close
  obtain ⟨-, nFin, propFin, ixFin, progIdFin, realmFin, mintFin, hpFin, hf1, hf2, hFinInfo⟩ :=
    gov_finalize_requires_strict_majority_and_window inputFin sFin sFin' hLoFin hHiFin fin
  rcases hFinInfo with ⟨_, _, _, hFinEarly, _, _, _, _, _⟩
  refine ⟨nClose, propClose, ixClose, progIdClose, realmClose, destClose,
    nFin, propFin, ixFin, progIdFin, realmFin, mintFin, hpClose, hc1, hc2, hpFin, hf1, hf2, ?_⟩
  intro hLater sameEnd samePeriod
  have hCloseLate' : (GovProposal.read sClose (dataPtr propClose)).votingEndSlot.toNat +
      (GovRealm.read sClose (dataPtr realmClose)).votingPeriodSlots.toNat ≤ sFin.slot.toNat := by
    exact Nat.le_trans hCloseLate hLater
  have hFinLate : (GovProposal.read sFin (dataPtr propFin)).votingEndSlot.toNat +
      (GovRealm.read sFin (dataPtr realmFin)).votingPeriodSlots.toNat ≤ sFin.slot.toNat := by
    simpa [sameEnd, samePeriod] using hCloseLate'
  exact Nat.not_lt_of_ge hFinLate hFinEarly
/-- Vault balance and escrow ledger of one realm after any sequence of locks and unlocks. Each step carries
    exactly what `gov_lock_credits_exact_amount` and `gov_unlock_owner_only_and_disjoint_from_voting` prove of the
    compiled handlers: a lock credits one escrow by the amount it transfers into the pinned vault, and an unlock
    debits one escrow by the amount it transfers out, never more than that escrow holds. The vault column is the
    SPL balance under the standard `TransferChecked` semantics, which this model assumes. `donated` covers coins
    sent to the vault outside the program. -/
inductive EscrowTrace : Nat → (Nat → Nat) → Prop
  | genesis (donated : Nat) : EscrowTrace donated fun _ => 0
  | lock {vault : Nat} {ledger : Nat → Nat} (i amount : Nat) : EscrowTrace vault ledger →
      EscrowTrace (vault + amount) fun x => if x = i then ledger i + amount else ledger x
  | unlock {vault : Nat} {ledger : Nat → Nat} (i amount : Nat) : EscrowTrace vault ledger → amount ≤ ledger i →
      EscrowTrace (vault - amount) fun x => if x = i then ledger i - amount else ledger x
/-- Full-reserve escrow: after any sequence of locks and unlocks, the vault holds at least the sum of every
    finite set of escrow balances, so all voters can exit their whole principal at once, and in particular each
    single escrow is covered. -/
theorem gov_escrow_solvency_trace {vault : Nat} {ledger : Nat → Nat} (trace : EscrowTrace vault ledger) :
    (∀ n, sumTo ledger n ≤ vault) ∧ ∀ i, ledger i ≤ vault := by
  have sums : ∀ n, sumTo ledger n ≤ vault := by
    induction trace with
    | genesis donated =>
      intro n
      induction n with
      | zero => exact Nat.zero_le _
      | succ k ih => exact ih
    | lock i amount _ ih =>
      intro n
      have moved := sumTo_update ‹Nat → Nat› i (‹Nat → Nat› i + amount) n
      have covered := ih n
      split at moved
      all_goals omega
    | unlock i amount _ held ih =>
      intro n
      have moved := sumTo_update ‹Nat → Nat› i (‹Nat → Nat› i - amount) n
      have covered := ih n
      have whole := ih (i + 1)
      simp only [sumTo] at whole
      split at moved
      · omega
      · have widen := sumTo_mono ‹Nat → Nat› (Nat.le_of_not_lt ‹¬ i < n›)
        omega
  exact ⟨sums, fun i => Nat.le_trans (Nat.le_add_left ..) (sums (i + 1))⟩
/-- Participation is risk-free. Compiled-handler facts, one conjunct per instruction:
    1. `InitGovRealm` needs a mint without freeze authority and a vault without delegate or close authority, and
       pins the vault key in the realm.
    2. `CreateProposal` is CPI-free and writes only the realm and the new proposal.
    3. `CastVote` is CPI-free, is signed by the escrow owner, keeps the escrow `amount` and `owner`, and moves
       its lock to exactly `max(unlockSlot, votingEndSlot)`.
    4. `FinalizeProposal` is CPI-free and writes only the proposal.
    5. `LockVoteCoins` is voter-signed, pays into the pinned vault, and credits the escrow by the exact amount,
       leaving an existing `owner` and `unlockSlot` unchanged. On a fresh and on an existing escrow alike,
       `VoteEscrow.get_owner` then returns the signing voter's key.
    6. `UnlockVoteCoins` needs only the escrow owner's signature and `nowSlot ≥ unlockSlot`, pays out of the pinned
       vault into a different initialized token account of the realm mint that the owner names (delegated and
       closeable accounts included), and debits the escrow by the exact amount.
    By `WritesOnly.escrow_kept`, every escrow record outside the listed writes keeps all its fields, so no
    instruction reduces another voter's `amount`, changes an `owner`, or moves another escrow's `unlockSlot`:
    the only write to `unlockSlot` of an existing escrow is the owner-signed `CastVote`. -/
theorem gov_participation_risk_free :
    (∀ input s s', 145 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleInitGovRealm input s = .ok () s' → ∃ n realm ix progId mint vault,
        parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok mint s ∧
        nextCursor mint s = .ok vault s ∧ RealmPinned s s' realm mint vault) ∧
    (∀ input s s', 41 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleCreateProposal input s = .ok () s' → CpiHandlerFree (handleCreateProposal input) ∧
        ∃ n realm ix progId prop, parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
        nextCursor realm s = .ok prop s ∧ (SpanValid (dataPtr realm) GovRealm.size →
          SpanValid (dataPtr prop) GovProposal.size →
          WritesOnly s s' [(dataPtr realm, GovRealm.size), (dataPtr prop, GovProposal.size)])) ∧
    (∀ input s s', 145 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleCastVote input s = .ok () s' → CpiHandlerFree (handleCastVote input) ∧
        ∃ n prop ix progId escrow voteRec voter, parseIxOnly input s = .ok (n, prop, ix, progId) s ∧
        nextCursor prop s = .ok escrow s ∧ nextCursor escrow s = .ok voteRec s ∧
        nextCursor voteRec s = .ok voter s ∧ VoteCast s s' prop escrow voteRec voter progId) ∧
    (∀ input s s', 41 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleFinalizeProposal input s = .ok () s' → CpiHandlerFree (handleFinalizeProposal input) ∧
        ∃ n prop ix progId realm mint, parseIxOnly input s = .ok (n, prop, ix, progId) s ∧
        nextCursor prop s = .ok realm s ∧ nextCursor realm s = .ok mint s ∧ Finalized s s' prop realm mint) ∧
    (∀ input s s', 145 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleLockVoteCoins input s = .ok () s' → ∃ n realm ix progId escrow voter voterTok mint vault args mid,
        parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok escrow s ∧
        nextCursor escrow s = .ok voter s ∧ nextCursor voter s = .ok voterTok s ∧
        nextCursor voterTok s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧
        lockPrefix input s = .ok args mid ∧ args.2.2.2.1 = vault ∧ args.2.2.2.2.2.1 = s.readU64 (ix.ptr + 1) ∧
        Locked s mid realm escrow voter vault (s.readU64 (ix.ptr + 1))) ∧
    (∀ input s s', 41 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleUnlockVoteCoins input s = .ok () s' → ∃ n realm ix progId escrow owner ownerTok mint vault args mid,
        parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok escrow s ∧
        nextCursor escrow s = .ok owner s ∧ nextCursor owner s = .ok ownerTok s ∧
        nextCursor ownerTok s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧
        unlockPrefix input s = .ok args mid ∧ args.2.1 = vault ∧ args.2.2.2.1 = ownerTok ∧
        args.2.2.2.2.2.1 = s.readU64 (ix.ptr + 1) ∧ Unlocked s realm escrow owner (s.readU64 (ix.ptr + 1)) ∧
        Exited s mid realm escrow ownerTok vault (s.readU64 (ix.ptr + 1))) :=
  ⟨gov_init_pins_unfreezable_single_vault, gov_createProposal_writes_only_realm_and_proposal,
    gov_castVote_no_double_vote_and_locks_past_end, gov_finalize_requires_strict_majority_and_window,
    gov_lock_credits_exact_amount, gov_unlock_owner_only_and_disjoint_from_voting⟩
/-- The governance program has no mint authority and no treasury: realm setup, proposal creation, voting and
    finalization are CPI-free, and the only CPI of `LockVoteCoins`/`UnlockVoteCoins` is the SDK's SPL
    `TransferChecked` (never `MintTo`), reached after a CPI-free prefix. `AllocVoteRecord` invokes only the System
    program (`gov_allocVoteRecord_system_only_and_canonical_pda`). -/
theorem gov_no_mint_authority_or_treasury (input : Ptr) :
    CpiHandlerFree (handleInitGovRealm input) ∧ CpiHandlerFree (handleCreateProposal input) ∧
    CpiHandlerFree (handleCastVote input) ∧ CpiHandlerFree (handleFinalizeProposal input) ∧
    CpiHandlerFree (lockPrefix input) ∧ CpiHandlerFree (unlockPrefix input) ∧
    handleLockVoteCoins input = (lockPrefix input >>= fun a =>
      tokenTransferChecked a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2) ∧
    handleUnlockVoteCoins input = (unlockPrefix input >>= fun a =>
      tokenTransferCheckedSigned a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1
        TAG_GOV_ESCROW a.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2) :=
  ⟨by cpi_free, by cpi_free, by cpi_free, by cpi_free, by cpi_free, by cpi_free, rfl, rfl⟩
/-- The escrow vault check is the destination check plus exactly three requirements: the token owner is the
    escrow authority, there is no delegate and there is no close authority. `UnlockVoteCoins` runs only the
    first line on the voter's destination, so a delegated or closeable token account is a valid exit. -/
theorem gov_unlock_destination_only_adds_vault_checks (tok tokProg : AccountView) (mintKey ownerKey : Ptr) :
    checkSplAccount tok tokProg mintKey ownerKey = (do
      checkUserSplAccount tok tokProg mintKey
      SolanaM.require (← pubkeyEq (dataPtr tok + 32) ownerKey) GErr.vaultMismatch
      SolanaM.require ((← loadU32 (dataPtr tok) 72) == 0) GErr.vaultMismatch
      SolanaM.require ((← loadU32 (dataPtr tok) 129) == 0) GErr.vaultMismatch) :=
  rfl
/-- `AllocVoteRecord` (op 6) checks the canonical vote record address and invokes only the System program.
    The prefix is CPI-free, pins `sysProg` to the all-zero System program key, requires `voteRec` at the canonical
    address of `["govr", proposalKey, voterKey]` and writes no account data (`Allocated`). The rest of the
    instruction is `allocTail`: SDK `Transfer`, `Allocate` and `Assign` calls, and every invocation in the CPI
    trace names `sysProg.key`. No token-program call exists on this path, so it cannot mint or move coins, and by
    `WritesOnly.escrow_kept` no `GovRealm` or `VoteEscrow` byte is written by the program. -/
theorem gov_allocVoteRecord_system_only_and_canonical_pda (input : Ptr) (s s' : SvmState)
    (hLo : 616 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleAllocVoteRecord input s = .ok () s') :
    CpiHandlerFree (allocVotePrefix input) ∧
    handleAllocVoteRecord input = (allocVotePrefix input >>= fun a =>
      allocTail a.1 a.2.1 a.2.2.1 a.2.2.2.1 VoteRecord.size a.2.2.2.2.1 a.2.2.2.2.2) ∧
    ∃ n payer ix progId voteRec sysProg args mid, parseIxOnly input s = .ok (n, payer, ix, progId) s ∧
      nextCursor payer s = .ok voteRec s ∧ nextCursor voteRec s = .ok sysProg s ∧
      allocVotePrefix input s = .ok args mid ∧ args.2.1 = voteRec ∧ args.2.2.1 = sysProg ∧
      Allocated s mid s' voteRec sysProg progId TAG_GOV_VOTE (ix.ptr + 9) (ix.ptr + 41) 32 := by
  refine ⟨by cpi_free, rfl, ?_⟩
  obtain ⟨args, mid, pre, tail⟩ := (bind_ok_iff ..).mp h
  have run := pre
  unfold allocVotePrefix at pre
  svm_symexec pre
  obtain ⟨buf, u, alloc, done⟩ := (bind_ok_iff ..).mp pre
  obtain ⟨ret, same⟩ := SvmStep.ok.inj (show SvmStep.ok _ u = _ from done)
  subst ret same
  exact ⟨n, payer, ix, progId, voteRec, sysProg, _, _, hparse, hcursor, hcursor_1, run, rfl, rfl,
    allocated hLo hHi alloc tail⟩
/-- `story_theorem name := a ∧ b ∧ c` states and proves the conjunction of the listed theorems under one name. -/
syntax (docComment)? "story_theorem " ident " := " sepBy1(ident, " ∧ ") : command
macro_rules
  | `($[$doc:docComment]? story_theorem $name := $[$parts]∧*) => do
    let mut ty ← `(type_of% @$(parts.back!))
    let mut pf ← `(@$(parts.back!))
    for part in parts.pop.reverse do
      ty ← `(type_of% @$part ∧ $ty)
      pf ← `(And.intro @$part $pf)
    `($[$doc]? theorem $name : $ty := $pf)
/-- User story: a voter cannot lose tokens. No instruction reduces or redirects another voter's escrow
    (`gov_participation_risk_free`, including the fresh-escrow owner readback of `Locked`), the single unfreezable
    vault covers every escrow at once (`gov_escrow_solvency_trace`), the exit destination needs no delegate or
    close-authority condition (`gov_unlock_destination_only_adds_vault_checks`), the program holds no mint
    authority or treasury (`gov_no_mint_authority_or_treasury`), and record allocation calls only the System
    program (`gov_allocVoteRecord_system_only_and_canonical_pda`). -/
story_theorem story_gov_voter_cannot_lose_tokens := gov_participation_risk_free ∧ gov_escrow_solvency_trace ∧
  gov_unlock_destination_only_adds_vault_checks ∧ gov_no_mint_authority_or_treasury ∧
  gov_allocVoteRecord_system_only_and_canonical_pda
/-- User story: no vote counts twice. A vote needs the unused record at the one canonical address of
    `(proposal, voter)` and marks it, one key tuple has one canonical address, and allocating that record only
    calls the System program, which cannot reset a program-owned record. -/
story_theorem story_gov_no_vote_counts_twice := gov_castVote_no_double_vote_and_locks_past_end ∧
  canonicalPda_unique ∧ gov_allocVoteRecord_system_only_and_canonical_pda
/-- User story: a proposal passes only with a strict coin majority, and time cannot be gamed. Finalization needs
    `2 * yes > max(snapshot, live)` inside the voting window, a vote locks its coins past the window end, and an
    escrow can exit only once every proposal it voted on is closed for voting. -/
story_theorem story_gov_majority_and_no_time_attack := gov_finalize_requires_strict_majority_and_window ∧
  strictMajority_iff ∧ gov_castVote_no_double_vote_and_locks_past_end ∧
  gov_unlock_owner_only_and_disjoint_from_voting
end Percolator.Verify.TypedGovernanceSpecs
