import LeanSVM.Verify.DispatchWaveAuto
import LeanSVM.Verify.TxCpiWallAuto
import LeanSVM.Verify.CpiLoopSpecs

/-! Old theorems that no page and no certificate uses any more, moved here from the main branch at 80c727bf
(percolator-lean#415): `PromiseCompanionFootprints`.
Each follows from the sentences of the pages, or speaks about a model only. -/

/-
  Percolator.Verify.PromiseCompanionFootprints
  Write footprints of compiled companion programs (#176): `OwnData`/`HandlerFoot` kit on top of
  `LeanSVM.Verify.TxCpiFrameAuto` (`ActFrame`, `Rec`, `off_rec`) and `LeanSVM.Verify.TxCpiWallAuto`.
  PROVED here:
  * Kit. `rec_close` and `foot_go` over `TxCpiFrameAuto.ActFrame`, `OwnData s input accs ixLen` (data bytes of
    REAL non-duplicate serialized slots whose owner field equals the running program id in `s`), and
    `HandlerFoot room m`. `HandlerFoot.kept` / `.txPreserves` / `.exec` lift through `commitTx` and
    `executeChainTxnWithCpi`: every funded account owned by another program stays equal in the account database.
  * Generic CPI write-wall theorems (`InWindow`, `cpi_wall`, `cpi_wall_direct`, `cpi_keeps_meta`) live in
    `LeanSVM.Verify.TxCpiWallAuto`.
  NOT proved here: a CPI write window in `OwnData` (a `HandlerFoot` can only hold for a program whose successful
  runs perform no state-changing CPI). Accounts absent before the transaction (`commitTx` materializes absent
  writable keys). ANY handler or dispatch statement of the six CPI-bearing companions (`InsuranceModule`,
  `IncentivesModule`, `GovernanceModule`, `RewardModule`, `OracleAdapter`, `EwmaOracle`).
  `ForeignKept` is false for them: their CPIs change callee-owned accounts, and some init handlers write accounts
  that start system-owned.
-/
namespace Percolator.Verify.PromiseCompanionFootprints

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DispatchWaveAuto LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.TxCpiWallAuto

/-! ### Walls -/
/-- `x` is a data byte of a real non-duplicate slot `k` of the serialized input whose owner field in `s` equals the
    program id serialized after the instruction data. Slots are indexed, so a forged header cannot qualify. -/
def OwnData (s : SvmState) (input : Ptr) (accs : List SerializedAccSpec) (ixLen : UInt64) (x : Ptr) : Prop :=
  ∃ k, ∃ hk : k < accs.length, (accs[k]'hk).isDup = false ∧
    readPubkey s (AccountView.ownerPtr (accPtr input accs k)) = readPubkey s (afterAccsPtr input accs + 8 + ixLen) ∧
    (x - AccountView.dataPtr (accPtr input accs k)).toNat <
      (s.readU64 (accPtr input accs k + ABI.accDataLenOffset)).toNat
/-- Program-specific span rule for `rec_close`. A program leaf extends it with `macro_rules`. -/
syntax "rec_span" : tactic
macro_rules | `(tactic| rec_span) => `(tactic| fail "rec_span: no program span rule applies")
/-- Close `W x → Rec d n x` for a union `W` of written spans. -/
macro "rec_close" : tactic => `(tactic| (
  repeat' with_reducible refine or_imp.mpr ⟨?_, ?_⟩
  all_goals first
    | rec_span
    | (with_reducible refine off_rec ?_
       first
         | decide
         | omega
         | (simp only [UInt64.toNat_add, UInt64.toNat_ofNat]
            omega))
    | with_reducible exact id
    | exact False.elim))

/-! ### Structural footprints via `TxCpiFrameAuto.ActFrame` -/
theorem act_mulDiv {W : Ptr → Prop} {a b c : UInt64} : ActFrame W 8 (Math.mulDiv64 a b c) :=
  fun s r t hr e => by
    have cfg : CfgEq s t := (mulDiv64_state_eq a b c r s t e).elim
      (fun h => h ▸ CfgEq.refl _) (fun h => h ▸ CfgEq.refl _)
    svm_symexec e
    exact ⟨AccountFrameAuto.StepFrame.of_symexec (hframe.weaken fun _ => False.elim) hstack, cfg⟩

theorem act_mulDivCeil {W : Ptr → Prop} {a b c : UInt64} :
    ActFrame W 8 (Math.mulDiv64Ceil a b c) := by
  unfold Math.mulDiv64Ceil
  exact (ActFrame.bind (ActFrame.pureOp _) fun _ => ActFrame.ite (fun _ => ActFrame.pureOp _) fun _ =>
    ActFrame.bind act_mulDiv fun _ => ActFrame.ite (fun _ => ActFrame.ite (fun _ => ActFrame.pureOp _)
      fun _ => ActFrame.pureOp _) fun _ => ActFrame.ite (fun _ => ActFrame.pureOp _)
      fun _ => ActFrame.pureOp _).start (by decide)

open Lean Meta Elab Tactic in
/-- Peel a leading `have`/`let` of the program in an `ActFrame W k _` goal: a join point (a function into
    `SolanaM`) is analysed ONCE and becomes an opaque local with its `ActFrame` hypothesis. Any other binding is
    inlined. The continuation proof sits behind `id`, so instantiation does not substitute the join point into it. -/
elab "foot_let" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  unless tgt.isAppOfArity ``ActFrame 4 do throwError "foot_let: not an `ActFrame` goal"
  let .letE n ty v b _ := tgt.appArg!.consumeMData | throwError "foot_let: no leading binding"
  let withProg (e : Expr) : Expr := mkApp tgt.appFn! e
  if ty.isForall && ty.getForallBody.isAppOf ``SolanaM then
    let kj ← mkFreshExprMVar (mkConst ``Nat)
    let spec (jp : Expr) : MetaM Expr := forallTelescope ty fun xs _ => do
      mkForallFVars xs (← mkAppM ``ActFrame #[tgt.getArg! 0, kj, (mkAppN jp xs).headBeta])
    let hv ← mkFreshExprSyntheticOpaqueMVar (← spec v)
    let hbTy ← withLocalDeclD n ty fun jp => do
      withLocalDeclD `hjp (← spec jp) fun h => mkForallFVars #[jp, h] (withProg (b.instantiate1 jp))
    let hb ← mkFreshExprSyntheticOpaqueMVar hbTy
    g.assign (mkApp2 (← mkAppM ``id #[hb]) v hv)
    replaceMainGoal [hv.mvarId!, hb.mvarId!]
  else
    replaceMainGoal [← g.replaceTargetDefEq (withProg (b.instantiate1 v))]
open Lean Elab Tactic in
/-- Close a join-point call `ActFrame W k (jp xs)` by the `ActFrame` hypothesis recorded for `jp`. -/
elab "foot_call" : tactic => withMainContext do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  let jp := tgt.appArg!.getAppFn
  unless tgt.isAppOfArity ``ActFrame 4 && jp.isFVar do throwError "foot_call: not a join-point call"
  for d in ← getLCtx do
    let body := d.type.getForallBody
    if body.isAppOfArity ``ActFrame 4 && body.appArg!.getAppFn == jp then
      evalTactic (← `(tactic| with_reducible exact $(mkIdent d.userName) ..))
      return
  throwError "foot_call: no ActFrame hypothesis for this join point"
open Lean Elab Tactic in
/-- `apply` an `ActFrame` rule, leaving its stack budgets as metavariables for later unification. -/
elab "foot_rule " t:term : tactic => do
  evalTactic (← `(tactic| with_reducible apply $t))
  setGoals (← (← getGoals).filterM fun g => do return !(← g.getType).isConstOf ``Nat)
/-- Structural footprint analysis of an `ActFrame W ?k m` goal, with extra rules `rs` for helpers `m` calls. -/
syntax "foot_go" (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| foot_go) => `(tactic| foot_go [])
  | `(tactic| foot_go [$rs,*]) => `(tactic| repeat' first
      | with_reducible intro _
      | foot_let
      | foot_call
      | foot_rule ActFrame.bind
      | (foot_rule ActFrame.ite
         all_goals (
           intro hc
           try simp only [Bool.and_eq_true, decide_eq_true_eq] at hc))
      | (foot_rule ActFrame.storeU8
         intro x
         rec_close)
      | (foot_rule ActFrame.storeU16
         intro x
         rec_close)
      | (foot_rule ActFrame.storeU32
         intro x
         rec_close)
      | (foot_rule ActFrame.storeU64
         intro x
         rec_close)
      | (foot_rule ActFrame.pubkeyCopy
         intro x
         rec_close)
      | (foot_rule ActFrame.zeroWords
         intro x
         rec_close)
      | with_reducible exact act_mulDiv
      | with_reducible exact act_mulDivCeil
      | with_reducible exact ActFrame.pureOp _
      $[| with_reducible exact $rs]*)

/-! ### Handler walls on a serialized input -/
variable {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64} {s t : SvmState}
/-- A frame inside the first `m` data bytes of slot `k`, whose owner is the program and whose data length is at
    least `m`, is an `OwnData` frame. -/
theorem own_frame {W : Ptr → Prop} {n : UInt64} {k m : Nat} (fr : SymFrame W s t) (hk : k < accs.length)
    (nd : (accs[k]'hk).isDup = false)
    (own : readPubkey s (AccountView.ownerPtr (accPtr input accs k)) =
      readPubkey s (afterAccsPtr input accs + 8 + ixLen))
    (len : s.readU64 (accPtr input accs k + ABI.accDataLenOffset) = n) (le : m ≤ n.toNat)
    (sub : ∀ x, W x → Rec (AccountView.dataPtr (accPtr input accs k)) m x) :
    SymFrame (OwnData s input accs ixLen) s t :=
  fr.weaken fun x hx => ⟨k, hk, nd, own, by
    have := Rec.iff_sub.mp (sub x hx)
    rw [len]
    omega⟩
/-- Slot 0 of a strictly parsed input is a real non-duplicate slot and `pid` is the program-id pointer. -/
def Slot0 (input : Ptr) (accs : List SerializedAccSpec) (ixLen : UInt64) (a0 pid : Ptr) : Prop :=
  ∃ hk : 0 < accs.length, a0 = accPtr input accs 0 ∧ pid = afterAccsPtr input accs + 8 + ixLen ∧
    (accs[0]'hk).isDup = false
theorem slot2 (hv : ValidSerializedInput s input accs ixLen) {e : UInt64} {a0 a1 pid : Ptr}
    {ix : LeanSVM.ByteSlice} {s' : SvmState} (h : parseStrict2 input e s = .ok (a0, a1, ix, pid) s') :
    Slot0 input accs ixLen a0 pid :=
  have ⟨_, _, e0, _, _, ep, nd, _⟩ := hv.parseStrict2_ok h
  ⟨by omega, e0, ep, nd⟩
theorem slot3 (hv : ValidSerializedInput s input accs ixLen) {e : UInt64} {a0 a1 a2 pid : Ptr}
    {ix : LeanSVM.ByteSlice} {s' : SvmState} (h : parseStrict3 input e s = .ok (a0, a1, a2, ix, pid) s') :
    Slot0 input accs ixLen a0 pid :=
  have ⟨_, _, e0, _, _, _, ep, nd, _⟩ := hv.parseStrict3_ok h
  ⟨by omega, e0, ep, nd⟩
theorem slot4 (hv : ValidSerializedInput s input accs ixLen) {e : UInt64} {a0 a1 a2 a3 pid : Ptr}
    {ix : LeanSVM.ByteSlice} {s' : SvmState} (h : parseStrict4 input e s = .ok (a0, a1, a2, a3, ix, pid) s') :
    Slot0 input accs ixLen a0 pid :=
  have ⟨_, _, e0, _, _, _, _, ep, nd, _⟩ := hv.parseStrict4_ok h
  ⟨by omega, e0, ep, nd⟩
/-- Close `SymFrame (OwnData ..) s t` after `svm_symexec`: all writes sit in the first `n` data bytes of slot 0,
    whose owner and data-length guards are in context. `p` is the `Slot0` fact of the handler's parse. -/
macro "own_done " n:num p:term : tactic => `(tactic| (
  obtain ⟨hk, e0, ep, nd⟩ := $p
  subst e0 ep
  first
    | exact (show _ = _ from by assumption) ▸ SymFrame.refl _ _
    | (refine own_frame (m := $n) (by assumption) hk nd (by assumption) (by assumption) (by decide) fun x => ?_
       rec_close)))
/-- `m` writes only program-owned data of real slots: on every valid serialized input with `room` stack bytes, a
    successful run preserves all memory at or above the stack pointer outside `OwnData`. -/
def HandlerFoot (room : Nat) (m : Ptr → SolanaM Unit) : Prop :=
  ∀ {input accs ixLen s t}, ValidSerializedInput s input accs ixLen → room ≤ s.stackSp.toNat →
    m input s = .ok () t → SymFrame (OwnData s input accs ixLen) s t

/-! ### Lift through `commitTx` -/
/-- Every funded account that exists before the transaction and is owned by another program is unchanged. -/
def ForeignKept (progId : Pubkey) (c c' : Chain) : Prop :=
  ∀ k a, c.accts k = some a → a.owner ≠ progId → a.lamports ≠ 0 → c'.accts k = some a
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
  {hCpi : VerifyCpiHandler} {sPost : SvmState} {room : Nat} {m : Ptr → SolanaM Unit}
/-- **Memory wall of a footprint**: after a successful run, a byte of account memory changed only if it is a data
    byte (within the serialized length) of a real non-duplicate slot whose account is owned by `progId`. -/
theorem _root_.Percolator.Verify.Promise6ProgRg.foot_mem (foot : HandlerFoot room m) (hroom : room ≤ STACK_MEM_HI.toNat)
    (hB : AgaveTxBounds c metas signers ix)
    (run : m ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) {x : UInt64}
    (hx : ACC_MEM_LO.toNat ≤ x.toNat)
    (out : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(Nat.lt_of_lt_of_eq hj
        (txAccSpecs_length c metas signers).symm)).isDup = false →
      (c.acctOrEmpty (metas[j]'hj).key).owner = progId →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 88)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x) :
    sPost.mem x = (serializeTx c metas signers ix progId).mem x := by
  have fr := foot (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB) hroom run
  refine fr.mem x ?_
  rintro (lt | ⟨j, hj, nd, own, hin⟩)
  · exact absurd lt (Nat.not_lt.mpr (Nat.le_trans (show STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat by decide) hx))
  · have hj' : j < metas.length := by rwa [txAccSpecs_length] at hj
    obtain ⟨-, hi, -, -, ow, -, len, -⟩ := serializeTx_slot_info c metas signers ix progId hB hj' nd
    have dp := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
    rw [serializeTxWithCpi_readPubkey, serializeTxWithCpi_readPubkey, ow,
      serializeTx_progId_eq c metas signers ix progId hB] at own
    refine out j hj' nd own ?_
    have sz : (UInt64.ofNat (c.acctOrEmpty (metas[j]'hj').key).data.size).toNat ≤
        (c.acctOrEmpty (metas[j]'hj').key).data.size := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_le _ _
    rw [serializeTxWithCpi_readU64, len, UInt64.toNat_sub, dp] at hin
    have := x.toNat_lt
    simp only [inSpanNat, UInt64.toNat_add, UInt64.toNat_ofNat]
    omega

/-- **Commit lift**: a successful transaction of a program with a `HandlerFoot` keeps each funded foreign account. -/
theorem HandlerFoot.kept (foot : HandlerFoot room m) (hroom : room ≤ STACK_MEM_HI.toNat)
    (hB : AgaveTxBounds c metas signers ix)
    (run : m ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∀ k a, c.accts k = some a → a.owner ≠ progId → (metaIsWritable metas k = true → a.lamports ≠ 0) →
      (commitTx c metas signers sPost).accts k = some a := by
  intro k a hOld hOwn live
  refine commitTx_unchanged_of_not_dirtyKey_some c metas signers ix progId sPost
    (fun k => (c.acctOrEmpty k).owner = progId) hB (fun x hx hnd => ?_) ?_ hOld live
  · refine Promise6ProgRg.foot_mem foot hroom hB run hx fun j hj nd ow hin => hnd j hj nd ow ?_
    obtain ⟨-, hi, -⟩ := serializeTx_slot_info c metas signers ix progId hB hj nd
    simp only [inSpanNat, UInt64.toNat_add, UInt64.toNat_ofNat] at hin
    unfold inSlotFull inSpanNat
    omega
  · simp only [Chain.acctOrEmpty, hOld]
    exact hOwn
/-- The same as a `DispatchWaveAuto.TxPreserves` over every instruction of the program. -/
theorem HandlerFoot.txPreserves (foot : HandlerFoot room m) (hroom : room ≤ STACK_MEM_HI.toNat)
    (progId : Pubkey) : TxPreserves progId (m ACC_MEM_LO) (fun _ => True) (fun _ => ForeignKept progId) :=
  fun _ _ _ _ _ _ _ hB _ run k a h ow live => foot.kept hroom hB run k a h ow (fun _ => live)
/-- **Chain step**: `executeChainTxnWithCpi` keeps each funded foreign account. -/
theorem HandlerFoot.exec (foot : HandlerFoot room m) (hroom : room ≤ STACK_MEM_HI.toNat)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi) :
    ForeignKept progId c (executeChainTxnWithCpi c progId m metas signers ix hCpi) :=
  (foot.txPreserves hroom progId).exec (fun _ _ _ _ h _ _ => h) trivial hB hPol

/-! ### `sysSha256` -/
theorem sha_frame {v n o rc : UInt64} {s t : SvmState} (nw : o.toNat + 32 ≤ 2 ^ 64)
    (e : sysSha256 v n o s = .ok rc t) : SymFrame (WSpan o 32) s t ∧ StackStep s t 0 := by
  unfold sysSha256 at e
  split at e
  · cases e
  · cases e
    refine ⟨⟨fun x hx => ?_, Nat.le_refl _, rfl⟩, StackStep.refl _ _⟩
    have len := Sha256.hash_length (s.readSliceVec v n.toNat)
    refine SvmState.writeBytes_mem_outside s o _ x (len ▸ nw) ?_
    simp only [WSpan, not_or, len] at hx ⊢
    omega

end Percolator.Verify.PromiseCompanionFootprints
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCompanionFootprints."
