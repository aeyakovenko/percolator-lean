import Percolator.Audit.Program
import Percolator.Oracles.Proofs.EwmaOracleCrankPost
import Percolator.Oracles.Proofs.EwmaOracleSettle
import Percolator.Oracles.Proofs.EwmaOracleNV
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Audit.ProgramInstancesOracle

`ProgramContract` over the real `Percolator.EwmaOracle.dispatch`, for one configuration account
`key` with initialized view `v0`.
- `Inv`: `key` still holds a configuration whose birth-immutable fields equal those of `v0`.
- `Post`: exact account frame of each op and preservation of the immutable fields.
- `Adm`: serialization bounds, funded writable accounts, and `key` not passed as the market account.
- `Env`: external steps that keep the data of `key`.
The contract has no forward (liveness) witness: the oracle audit promises are backward.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslLiveness Percolator Percolator.EwmaOracle Percolator.Oracles.Audit
open Percolator.Oracles.Proofs

/-- The compiled EWMA oracle with the default CPI runtime. -/
def ewmaProgram : ProgramDispatch := { entrypoint := Percolator.EwmaOracle.dispatch }

theorem ewmaProgram_exec (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) :
    ewmaProgram.exec c pid ms sg ix = ewmaDispatchWith c pid ms sg ix defaultCpiHandler := rfl

theorem ewmaProgram_ok (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : ewmaProgram.ok c pid ms sg ix = ewmaOk c pid ms sg ix := by
  unfold ProgramDispatch.ok ProgramDispatch.exec ewmaOk
  rw [show ewmaProgram.cpiHandler = defaultCpiHandler from rfl, serializeTxWithCpi_default]
  rfl

theorem ewmaProgram_run (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : ewmaProgram.run c pid ms sg ix = runEwma c pid ms sg ix := by
  unfold ProgramDispatch.run ProgramDispatch.exec runEwma executeChainTxn
  rw [show ewmaProgram.cpiHandler = defaultCpiHandler from rfl, serializeTxWithCpi_default]
  rfl

/-- Opcode routing of the EWMA oracle. -/
def ewmaHandler (op : UInt8) (input : Ptr) : SolanaM Unit :=
  if op == 0 then handleInitEwmaOracle input
  else if op == 1 then EwmaOracle.handleCrank input
  else if op == 2 then handleTriggerSettle input
  else SolanaM.fail PErr.invalidInstruction

/-- Per-op effect on the accounts: `cfg` is the first account, the market is the second. -/
def EwmaPost (op : UInt8) (c : Chain) (ms : List TxAccMeta) (post : Pubkey → Option ChainAcct) :
    Prop :=
  ∃ cfg rest, ms = cfg :: rest ∧
    (op = 0 → (readEwma (c.acctOrEmpty cfg.key).data).magic = 0) ∧
    (op ≠ 0 → ∃ a', post cfg.key = some a' ∧
      EwmaImmutableEq (readEwma a'.data) (readEwma (c.acctOrEmpty cfg.key).data)) ∧
    (∀ k, k ≠ cfg.key → (op = 1 → ∀ m, ms[1]? = some m → k ≠ m.key) → post k = c.accts k)

theorem ewma_post {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {op : UInt8} (hMem : op ∈ [0, 1, 2]) (hB : AgaveTxBounds c ms sg ix)
    (live : EwmaLive c ms) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    (ok : ewmaOk c pid ms sg ix = true) : EwmaPost op c ms (runEwma c pid ms sg ix).accts := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl
  · obtain ⟨cfg, _, _, _, _, rest, _, hMs, _, _, _, _, _, hMagic, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, hPost⟩ := ewmaInitAuthAndBudget_proved c pid ms sg ix hB live hPos hOp ok
    have hFrame := hPost.2.2
    refine ⟨cfg, _, hMs, fun _ => hMagic, fun h => absurd rfl h, fun k hk _ => ?_⟩
    exact hFrame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k hk
  · cases hEx : ewmaDispatchWith c pid ms sg ix defaultCpiHandler with
    | err e t =>
      rw [← ewmaProgram_ok, ProgramDispatch.ok, ewmaProgram_exec, hEx] at ok
      cases ok
    | ok u post =>
      cases u
      obtain ⟨cfg, mkt, liveFeed, ewoPda, percProg, rest, inv, hMs, _, _, _, hPost⟩ :=
        ewmaCrankGuardAndBounds_proved c pid ms sg ix defaultCpiHandler post hB hPos hOp hEx
      have hRun : (runEwma c pid ms sg ix).accts = (commitTx c ms sg post).accts := by
        rw [← ewmaProgram_run, ProgramDispatch.run, ewmaProgram_exec, hEx]
        rfl
      obtain ⟨a', ha, hImm, _, _, _, _, hFrame⟩ := hPost.2.2.2.2.2.2.2.2.2.2.2.2 live
      rw [hRun]
      refine ⟨cfg, _, hMs, fun h => by simp at h, fun _ => ⟨a', ha, hImm⟩, fun k hk hMkt => ?_⟩
      have hm : ms[1]? = some mkt := by
        rw [hMs]
        rfl
      exact hFrame k hk (hMkt rfl mkt hm)
  · obtain ⟨cfg, mkt, settleFeed, percProg, rest, a', hMs, _, _, _, hPost⟩ :=
      ewmaTriggerSettleMonotonicAndFrame_proved c pid ms sg ix hB live hPos hOp ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ha, hImm, hRest⟩ := hPost
    refine ⟨cfg, _, hMs, fun h => by simp at h, fun _ => ⟨a', ha, hImm⟩, fun k hk _ => ?_⟩
    exact hRest.2.2.2.2.2.2.2.2 k hk

private theorem immutable_refl (v : EwmaView) : EwmaImmutableEq v v := by
  simp only [EwmaImmutableEq, and_self]

private theorem immutable_trans {v2 v1 v0 : EwmaView} (h21 : EwmaImmutableEq v2 v1)
    (h10 : EwmaImmutableEq v1 v0) : EwmaImmutableEq v2 v0 := by
  unfold EwmaImmutableEq at *
  simp only [h21, h10, and_self]

/-- `key` holds a configuration with the birth-immutable fields of the initialized view `v0`. -/
def EwmaBound (key : Pubkey) (v0 : EwmaView) (c : Chain) : Prop :=
  v0.magic ≠ 0 ∧ ∃ a, c.accts key = some a ∧ EwmaImmutableEq (readEwma a.data) v0

theorem EwmaBound.of_post {key : Pubkey} {v0 : EwmaView} {op : UInt8} {c c' : Chain}
    {ms : List TxAccMeta} (inv : EwmaBound key v0 c) (hMkt : ∀ m, ms[1]? = some m → m.key ≠ key)
    (post : EwmaPost op c ms c'.accts) : EwmaBound key v0 c' := by
  obtain ⟨hMagic, a, ha, hImm⟩ := inv
  obtain ⟨cfg, rest, hMs, hInit, hCfg, hFrame⟩ := post
  refine ⟨hMagic, ?_⟩
  by_cases hk : key = cfg.key
  · have hA : c.acctOrEmpty cfg.key = a := by simp [Chain.acctOrEmpty, ← hk, ha]
    rw [hA] at hInit hCfg
    by_cases h0 : op = 0
    · exact absurd (hImm.1.symm.trans (hInit h0)) hMagic
    · obtain ⟨a', ha', hImm'⟩ := hCfg h0
      exact ⟨a', hk ▸ ha', immutable_trans hImm' hImm⟩
  · exact ⟨a, (hFrame key hk fun _ m hm => (hMkt m hm).symm).trans ha, hImm⟩

/-- `ProgramContract` of the EWMA oracle for configuration account `key`. -/
def ewmaContract (pid key : Pubkey) (v0 : EwmaView) : ProgramContract ewmaProgram pid where
  ops := [0, 1, 2]
  handler := ewmaHandler
  route := fun op _ c ms sg ix hB hPos hOp => by
    subst hOp
    refine (ewo_dispatch_with_eq_op (pid := pid) (cpiH := defaultCpiHandler) hB hPos).trans ?_
    unfold ewmaHandler
    split
    · rfl
    · split
      · rfl
      · split
        all_goals rfl
  Adm := fun c ms sg ix => AgaveTxBounds c ms sg ix ∧ EwmaLive c ms ∧
    ∀ m, ms[1]? = some m → m.key ≠ key
  closed := fun c ms sg ix adm h => by
    have hBad : ix.size = 0 ∨ 3 ≤ byteArrayRead ix 0 := h.imp_right fun hNot => by
      refine UInt8.le_iff_toNat_le.mpr (Nat.le_of_not_lt fun hlt => hNot ?_)
      have hlt' : (byteArrayRead ix 0).toNat < 3 := hlt
      rw [← UInt8.ofNat_toNat (x := byteArrayRead ix 0)]
      rcases (by omega : (byteArrayRead ix 0).toNat = 0 ∨ (byteArrayRead ix 0).toNat = 1 ∨
        (byteArrayRead ix 0).toNat = 2) with h | h | h
      all_goals rw [h]
      all_goals decide
    rw [ewmaProgram_ok]
    exact (ewmaUnknownOpRejects_proved c pid ms sg ix defaultCpiHandler adm.1 hBad).2.1
  Post := fun op c ms _ _ post => EwmaPost op c ms post
  step := fun op hMem c ms sg ix adm hPos hOp ok => by
    rw [ewmaProgram_ok] at ok
    rw [ewmaProgram_run]
    exact ewma_post hMem adm.1 adm.2.1 hPos hOp ok
  Inv := EwmaBound key v0
  ledgerVC := fun _ _ _ _ _ _ inv adm _ _ _ post => inv.of_post adm.2.2 post
  Genesis := fun c => ∃ c0 cfg rest sg ix, AgaveTxBounds c0 (cfg :: rest) sg ix ∧
    EwmaLive c0 (cfg :: rest) ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 0 ∧
    ewmaOk c0 pid (cfg :: rest) sg ix = true ∧ cfg.key = key ∧
    c = runEwma c0 pid (cfg :: rest) sg ix ∧ ∀ a, c.accts key = some a → readEwma a.data = v0
  genesis_inv := fun c ⟨c0, cfg, rest, sg, ix, hB, live, hPos, hOp, ok, hKey, hc, hView⟩ => by
    obtain ⟨cfg', _, _, _, _, _, a', hMs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, hPost⟩ := ewmaInitAuthAndBudget_proved c0 pid _ sg ix hB live hPos hOp ok
    obtain ⟨hRun, hNew, _⟩ := hPost
    cases (List.cons.inj hMs).1
    subst hc hKey
    have ha : (runEwma c0 pid (cfg :: rest) sg ix).accts cfg.key = some a' := hRun
    have hv := hView a' ha
    refine ⟨?_, a', ha, hv ▸ immutable_refl _⟩
    rw [← hv, hNew]
    decide
  Env := fun c c' => ∀ a, c.accts key = some a → ∃ a', c'.accts key = some a' ∧ a'.data = a.data
  env_inv := fun c c' ⟨hMagic, a, ha, hImm⟩ env => by
    obtain ⟨a', ha', hData⟩ := env a ha
    exact ⟨hMagic, a', ha', hData ▸ hImm⟩
  tick_inv := fun _ _ inv _ => inv
  footprint := fun op ms => some ((ms.take (if op = 1 then 2 else 1)).map TxAccMeta.key)
  frameVC := fun op hMem c ms sg ix fp hFp adm hPos hOp ok k hk _ => by
    rw [ewmaProgram_ok] at ok
    obtain ⟨cfg, rest, hMs, _, _, hFrame⟩ := ewma_post hMem adm.1 adm.2.1 hPos hOp ok
    cases hFp
    rw [ewmaProgram_run]
    refine hFrame k (fun h => hk ?_) fun h1 m hm hEq => hk ?_
    · rw [hMs, h]
      split
      all_goals exact List.mem_cons_self
    · rw [ite_eq_left h1, hEq]
      refine List.mem_map_of_mem (List.mem_of_getElem? (i := 1) ?_)
      rw [List.getElem?_take_of_lt (by decide)]
      exact hm

/-- Across every contract trace from a successful `InitEwmaOracle`, the configuration keeps its
    birth-immutable fields (market, program, feeds, limits, expiry). -/
theorem ewma_binding_trace {pid key : Pubkey} {v0 : EwmaView} {isOffCurve : IsOffCurvePda}
    {isProgPda allowed : Pubkey → Prop} {c0 cN : Chain} {tr : List LivenessEvent}
    (hGen : (ewmaContract pid key v0).Genesis c0)
    (h : ReachChain ((ewmaContract pid key v0).Step isOffCurve isProgPda allowed) c0 cN tr) :
    EwmaBound key v0 cN :=
  (ewmaContract pid key v0).trace hGen h

/-- The oracle genesis predicate is inhabited by the state after a concrete successful
    `InitEwmaOracle`. -/
theorem ewma_genesis_nonempty : ∃ c0 pid cfg rest sg ix,
    ewmaOk c0 pid (cfg :: rest) sg ix = true ∧
    let c := runEwma c0 pid (cfg :: rest) sg ix
    (ewmaContract pid cfg.key (readEwma (c.acctOrEmpty cfg.key).data)).Genesis c := by
  obtain ⟨c, pid, cfg, ewoPda, percProg, mkt, liveFeed, ix, _, hB, live, hSize, hOp, _, ok, _⟩ :=
    ewmaInitAuthAndBudgetNV_proved
  refine ⟨c, pid, ⟨cfg, true⟩, _, [cfg], ix, ok, c, ⟨cfg, true⟩, _, [cfg], ix, hB, live, by omega,
    hOp, ok, rfl, rfl, fun a h => ?_⟩
  simp [Chain.acctOrEmpty, h]

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Audit."

end Percolator.Audit
