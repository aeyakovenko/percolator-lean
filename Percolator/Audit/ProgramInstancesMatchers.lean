import Percolator.Audit.Program
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Audit.ProgramInstancesMatchers

What the matcher instances of `ProgramContract` share: frame facts of a program that changes only its first account,
and entry by CPI (`ProgramContract.CalleeStep.cpi`, the way Core calls a matcher). OracleAmmMatcher is in
`ProgramInstancesOracleAmm`. The PropAMM and the Limit book are declared handlers: their sentences over histories are
in `Matchers/Audit/PropAmm` and `Matchers/Audit/LimitBook`.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslLiveness Percolator

theorem byte_ge_of_unassigned {n : Nat} {b : UInt8}
    (h : b ∉ (List.range n).map UInt8.ofNat) : n ≤ b.toNat :=
  Nat.le_of_not_lt fun hlt =>
    h (List.mem_map.mpr ⟨_, List.mem_range.mpr hlt, UInt8.ofNat_toNat⟩)

/-- Every account other than the first one is unchanged. -/
def CtxOnly (c : Chain) (ms : List TxAccMeta) (post : Pubkey → Option ChainAcct) : Prop :=
  ∃ ctx rest, ms = ctx :: rest ∧ ∀ k, k ≠ ctx.key → post k = c.accts k

theorem CtxOnly.frame {c : Chain} {ms : List TxAccMeta} {post : Pubkey → Option ChainAcct}
    (h : CtxOnly c ms post) {k : Pubkey} (hk : k ∉ (ms.take 1).map TxAccMeta.key) :
    post k = c.accts k := by
  obtain ⟨ctx, rest, rfl, hFrame⟩ := h
  exact hFrame k (by simpa using hk)

theorem acctOrEmpty_of_accts {c : Chain} {k : Pubkey} {a : ChainAcct}
    (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  simp [Chain.acctOrEmpty, h]

/-- Per-op effect on the context account `ms[0]`, and the account frame. `magic` reads the return
    magic and `Held v` says the data holds a context with identity `v`. Op 0 starts from a zero
    magic. Every other op keeps the account's owner and every identity it held. -/
def CtxPost {V : Type} (magic : ByteArray → UInt32) (Held : V → ByteArray → Prop) (op : UInt8)
    (c : Chain) (ms : List TxAccMeta) (post : Pubkey → Option ChainAcct) : Prop :=
  CtxOnly c ms post ∧ ∃ ctx rest, ms = ctx :: rest ∧
    (op = 0 → magic (c.acctOrEmpty ctx.key).data = 0) ∧
    (op ≠ 0 → ∃ a', post ctx.key = some a' ∧ a'.owner = (c.acctOrEmpty ctx.key).owner ∧
      ∀ v, Held v (c.acctOrEmpty ctx.key).data → Held v a'.data)

/-- "`key` is owned by `pid` and holds identity `v`" survives every op satisfying `CtxPost`. -/
theorem CtxPost.bound {V : Type} {magic : ByteArray → UInt32} {Held : V → ByteArray → Prop}
    (hMagic : ∀ v d, Held v d → magic d ≠ 0) {pid key : Pubkey} {v : V} {op : UInt8}
    {c c' : Chain} {ms : List TxAccMeta}
    (inv : ∃ a, c.accts key = some a ∧ a.owner = pid ∧ Held v a.data)
    (post : CtxPost magic Held op c ms c'.accts) :
    ∃ a, c'.accts key = some a ∧ a.owner = pid ∧ Held v a.data := by
  obtain ⟨a, ha, hOwn, held⟩ := inv
  obtain ⟨⟨ctx, rest, hMs, hFrame⟩, ctx2, rest2, hMs2, hInit, hStep⟩ := post
  cases (List.cons.inj (hMs.symm.trans hMs2)).1
  by_cases hk : key = ctx.key
  · have hA := acctOrEmpty_of_accts (hk ▸ ha)
    rw [hA] at hInit hStep
    by_cases h0 : op = 0
    · exact absurd (hInit h0) (hMagic v _ held)
    · obtain ⟨a', ha', hOwn', keep⟩ := hStep h0
      exact ⟨a', hk ▸ ha', hOwn'.trans (hA ▸ hOwn), keep v held⟩
  · exact ⟨a, (hFrame key hk).trans ha, hOwn, held⟩

/-! ### 2. Entry by CPI -/

namespace ProgramContract

variable {P : ProgramDispatch} {pid : Pubkey} (K : ProgramContract P pid)
  {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}

/-- A contract step, or a successful run of the program entered by CPI from a caller such as Core
    Op 23 `TradeWithMatcher`.

    `cpi` runs the entrypoint on any account metas, signer set and data that satisfy `K.Adm`. It does
    not require the signers to be allowed or on curve, because a caller can sign for its own program
    addresses. This includes more runs than a real caller can make, so an invariant proved over these
    steps also holds for the real ones. The caller's own writes before and after the call are
    separate `top` steps (`outsideStep`).

    **NOT covered:** the callee input here is the chain-level serialization of `c`, not the memory
    that `calleeLinkedProgramCpiHandler` marshals from the caller. The `*_cpi_returns_ok` theorems
    speak about that memory and are not composed with these steps. -/
inductive CalleeStep (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop) :
    Chain → LivenessEvent → Chain → Prop where
  | top {c c' : Chain} {ev : LivenessEvent}
      (h : K.Step isOffCurve isProgPda allowedSigners c ev c') :
      CalleeStep isOffCurve isProgPda allowedSigners c ev c'
  | cpi (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (adm : K.Adm c ms sg ix) (ok : P.ok c pid ms sg ix = true) :
      CalleeStep isOffCurve isProgPda allowedSigners c (.tx ms sg ix) (P.run c pid ms sg ix)

/-- The ledger invariant is preserved by contract steps and by runs entered by CPI. -/
theorem calleeStep_inv {c c' : Chain} {ev : LivenessEvent} (hInv : K.Inv c)
    (h : K.CalleeStep isOffCurve isProgPda allowedSigners c ev c') : K.Inv c' := by
  cases h with
  | top h => exact K.step_inv hInv h
  | cpi ms sg ix adm ok =>
    obtain ⟨hPos, hMem⟩ := K.assigned_of_ok adm ok
    exact K.ledgerVC _ hMem c ms sg ix hInv adm hPos rfl ok (K.step _ hMem c ms sg ix adm hPos rfl ok)

/-- **Trace with CPI entry**: from any genesis state, the ledger invariant holds at the end. -/
theorem callee_trace {c0 cN : Chain} {tr : List LivenessEvent} (hGen : K.Genesis c0)
    (h : ReachChain (K.CalleeStep isOffCurve isProgPda allowedSigners) c0 cN tr) : K.Inv cN :=
  h.preserves (fun _ _ _ hInv hs => K.calleeStep_inv hInv hs) (K.genesis_inv _ hGen)

end ProgramContract

/-- An account whose bytes decode to a non-zero return magic is live. -/
theorem accts_of_data {c : Chain} {k : Pubkey} {P : ByteArray → Prop} (h : P (c.acctOrEmpty k).data)
    (hEmpty : ¬ P ByteArray.empty) : ∃ a, c.accts k = some a ∧ P a.data := by
  cases ha : c.accts k with
  | some a => exact ⟨a, rfl, acctOrEmpty_of_accts ha ▸ h⟩
  | none =>
    rw [show (c.acctOrEmpty k).data = ByteArray.empty by simp [Chain.acctOrEmpty, ha]] at h
    exact absurd h hEmpty

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Audit."

end Percolator.Audit
