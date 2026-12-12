import Percolator.Verify.TypedGovernanceSpecs

open LeanSVM LeanSVM.CPI LeanSVM.Verify Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovernanceSpecs (gov_no_mint_authority_or_treasury)

namespace Percolator.Verify.TypedGovCpiDisjoint

/-- The three CPI classes a governance opcode can belong to. -/
inductive GovCpiClass
  | cpiFree
  | splTransfer
  | systemAlloc
  deriving DecidableEq

/-- Classify every `GovernanceModule.dispatch` opcode (`0..10`):
    * ops 1, 2 (`LockVoteCoins`, `UnlockVoteCoins`): SPL `TransferChecked` only.
    * op 6 (`AllocVoteRecord`): canonical-PDA System (conditional transfer, allocate, assign) only.
    * ops 0, 3, 4, 5, 7, 8, 9, 10: strictly CPI-free. -/
def govOpcodeClass (op : UInt8) : Option GovCpiClass :=
  if op == 1 || op == 2 then some .splTransfer
  else if op == 6 then some .systemAlloc
  else if op.toNat < 11 then some .cpiFree
  else none

/-- Every dispatch opcode `< 11` has a unique CPI class matching the handler family. -/
theorem gov_class_of (op : UInt8) (h : op.toNat < 11) :
    ∃ c : GovCpiClass, govOpcodeClass op = some c ∧
      (c = .cpiFree ∨ c = .splTransfer ∨ c = .systemAlloc) ∧
      (c = .splTransfer → op = 1 ∨ op = 2) ∧ (c = .systemAlloc → op = 6) := by
  have hCases : op.toNat = 0 ∨ op.toNat = 1 ∨ op.toNat = 2 ∨ op.toNat = 3 ∨ op.toNat = 4 ∨ op.toNat = 5 ∨
      op.toNat = 6 ∨ op.toNat = 7 ∨ op.toNat = 8 ∨ op.toNat = 9 ∨ op.toNat = 10 := by omega
  have hEq : op = UInt8.ofNat op.toNat := UInt8.ofNat_toNat.symm
  rcases hCases with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
  all_goals rw [hEq, h0]
  all_goals exact ⟨_, rfl, by decide, by decide, by decide⟩

/-- **Astra W61:** Dispatch-exhaustive CPI classification across all 11 opcodes of
    `GovernanceModule.dispatch`: all 8 administrative / voting / closure / veto handlers are
    CPI-free, `LockVoteCoins`/`UnlockVoteCoins` only execute SPL `TransferChecked` after a
    CPI-free prefix, and `AllocVoteRecord` only executes System `allocTail` after a CPI-free
    prefix. -/
theorem gov_dispatch_cpi_exhaustive (input : Ptr) :
    CpiHandlerFree (handleInitGovRealm input) ∧ CpiHandlerFree (handleCreateProposal input) ∧
    CpiHandlerFree (handleCastVote input) ∧ CpiHandlerFree (handleFinalizeProposal input) ∧
    CpiHandlerFree (handleCloseVoteEscrow input) ∧ CpiHandlerFree (handleCloseVoteRecord input) ∧
    CpiHandlerFree (handleCloseProposal input) ∧ CpiHandlerFree (handleVetoProposal input) ∧
    CpiHandlerFree (lockPrefix input) ∧ CpiHandlerFree (unlockPrefix input) ∧
    CpiHandlerFree (allocVotePrefix input) ∧
    handleLockVoteCoins input = (lockPrefix input >>= fun a =>
      tokenTransferChecked a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2) ∧
    handleUnlockVoteCoins input = (unlockPrefix input >>= fun a =>
      tokenTransferCheckedSigned a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1
        a.2.2.2.2.2.2.1 TAG_GOV_ESCROW a.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2) ∧
    handleAllocVoteRecord input = (allocVotePrefix input >>= fun a =>
      allocTail a.1 a.2.1 a.2.2.1 a.2.2.2.1 VoteRecord.size a.2.2.2.2.1 a.2.2.2.2.2) := by
  obtain ⟨h0, h3, h4, h5, hL, hU, hLock, hUnlock⟩ := gov_no_mint_authority_or_treasury input
  exact ⟨h0, h3, h4, h5, by cpi_free, by cpi_free, by cpi_free, by cpi_free,
    hL, hU, by cpi_free, hLock, hUnlock, rfl⟩

/-- Corollary: every opcode `< 11` maps to its unique CPI class, and all four closure/veto
    handlers (`CloseVoteEscrow`, `CloseVoteRecord`, `CloseProposal`, `VetoProposal`) are
    strictly `CpiHandlerFree`. -/
theorem gov_close_and_veto_cpi_free_and_classified (input : Ptr) :
    (∀ op : UInt8, op.toNat < 11 →
      ∃ c : GovCpiClass, govOpcodeClass op = some c ∧
        (c = .splTransfer → op = 1 ∨ op = 2) ∧ (c = .systemAlloc → op = 6)) ∧
    CpiHandlerFree (handleCloseVoteEscrow input) ∧ CpiHandlerFree (handleCloseVoteRecord input) ∧
    CpiHandlerFree (handleCloseProposal input) ∧ CpiHandlerFree (handleVetoProposal input) := by
  obtain ⟨_, _, _, _, h7, h8, h9, h10, _⟩ := gov_dispatch_cpi_exhaustive input
  exact ⟨fun op h => let ⟨c, hc, _, h1, h2⟩ := gov_class_of op h
    ⟨c, hc, h1, h2⟩, h7, h8, h9, h10⟩


private theorem bindAssoc' {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ) :
    (m >>= f) >>= g = m >>= fun a => f a >>= g := by
  funext s
  rcases hm : m s with ⟨a, s1⟩ | ⟨c, s1⟩
  all_goals simp only [Bind.bind, SolanaM.bind, hm]

private theorem cfIte {p : Prop} [Decidable p] {a b : SolanaM Unit}
    (ha : p → CpiHandlerFree a) (hb : ¬p → CpiHandlerFree b) : CpiHandlerFree (if p then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›
def govOpPrefix (input : Ptr) : SolanaM UInt8 := do
  let (_, _, ix, _) ← LeanSVM.Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  loadU8 ix.ptr 0
def govRoute (op : UInt8) (input : Ptr) : SolanaM Unit :=
  if op == 0 then handleInitGovRealm input else if op == 1 then handleLockVoteCoins input
  else if op == 2 then handleUnlockVoteCoins input else if op == 3 then handleCreateProposal input
  else if op == 4 then handleCastVote input else if op == 5 then handleFinalizeProposal input
  else if op == 6 then handleAllocVoteRecord input else if op == 7 then handleCloseVoteEscrow input
  else if op == 8 then handleCloseVoteRecord input else if op == 9 then handleCloseProposal input
  else if op == 10 then handleVetoProposal input else SolanaM.fail GErr.badOp

theorem dispatch_eq_prefix_route (x : Ptr) : dispatch x = govOpPrefix x >>= fun op => govRoute op x := by
  unfold dispatch govOpPrefix govRoute
  simp only [bindAssoc']

theorem govRoute_cpiFree {op : UInt8} (input : Ptr) (h : govOpcodeClass op = some .cpiFree) :
    CpiHandlerFree (govRoute op input) := by
  obtain ⟨h0, h3, h4, h5, h7, h8, h9, h10, -⟩ := gov_dispatch_cpi_exhaustive input
  unfold govRoute
  exact cfIte (fun _ => h0) fun _ => cfIte (fun _ => by simp_all [govOpcodeClass]) fun _ =>
    cfIte (fun _ => by simp_all [govOpcodeClass]) fun _ => cfIte (fun _ => h3) fun _ =>
    cfIte (fun _ => h4) fun _ => cfIte (fun _ => h5) fun _ => cfIte (fun _ => by simp_all [govOpcodeClass]) fun _ =>
    cfIte (fun _ => h7) fun _ => cfIte (fun _ => h8) fun _ => cfIte (fun _ => h9) fun _ =>
    cfIte (fun _ => h10) fun _ => fun _ _ _ _ hm => by simp [SolanaM.fail] at hm

theorem gov_dispatch_cpi_free_handler_invariant {input : Ptr} {s s1 sPost : SvmState} {op : UInt8}
    (hP : govOpPrefix input s = .ok op s1) (hC : govOpcodeClass op = some .cpiFree)
    (hOk : dispatch input s = .ok () sPost) (h2 : VerifyCpiHandler) :
    dispatch input { s with cpiHandler := h2 } = .ok () { sPost with cpiHandler := h2 } := by
  have hP2 := (show CpiHandlerFree (govOpPrefix input) by cpi_free) h2 s s1 op hP
  simp only [dispatch_eq_prefix_route, Bind.bind, SolanaM.bind, hP, hP2] at hOk ⊢
  exact govRoute_cpiFree input hC h2 s1 sPost () hOk

/-- **Astra W61:** every accepted `GovernanceModule.dispatch` routes `op < 11` with a unique CPI class. -/
theorem gov_dispatch_routes_cpi_class {input : Ptr} {s sPost : SvmState} (hOk : dispatch input s = .ok () sPost) :
    ∃ (op : UInt8) (s1 : SvmState) (c : GovCpiClass), govOpPrefix input s = .ok op s1 ∧ op.toNat < 11 ∧
      govOpcodeClass op = some c ∧ (c = .cpiFree → dispatch input s = govRoute op input s1 ∧
        CpiHandlerFree (govRoute op input) ∧
        ∀ h2 : VerifyCpiHandler, dispatch input { s with cpiHandler := h2 } = .ok () { sPost with cpiHandler := h2 }) ∧
      (c = .splTransfer → op = 1 ∨ op = 2) ∧ (c = .systemAlloc → op = 6) := by
  rcases hP : govOpPrefix input s with ⟨op, s1⟩ | ⟨code, s1⟩
  · have hlt : op.toNat < 11 := Decidable.byContradiction fun hge => by
      have hne : ∀ k, k.toNat < 11 → (op == k) = false := fun k hk => beq_eq_false_iff_ne.2 fun e => hge (e ▸ hk)
      simp [dispatch_eq_prefix_route, Bind.bind, SolanaM.bind, hP, govRoute, SolanaM.fail, hne] at hOk
    obtain ⟨c, hc, -, h1, h6⟩ := gov_class_of op hlt
    refine ⟨op, s1, c, rfl, hlt, hc, fun hcf => ?_, h1, h6⟩
    subst hcf
    exact ⟨by simp only [dispatch_eq_prefix_route, Bind.bind, SolanaM.bind, hP], govRoute_cpiFree input hc,
      fun h2 => gov_dispatch_cpi_free_handler_invariant hP hc hOk h2⟩
  · simp [dispatch_eq_prefix_route, Bind.bind, SolanaM.bind, hP] at hOk

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovCpiDisjoint."

end Percolator.Verify.TypedGovCpiDisjoint
