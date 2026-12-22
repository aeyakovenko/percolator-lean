import Percolator.Audit.ProgramInstancesOracle
import Percolator.Governance.Proofs.GovernanceNV
import Percolator.Governance.Abi.Governance
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Audit.ProgramInstances

`ProgramContract` over the real `Percolator.GovernanceModule.dispatch`, for one realm (`realm`,
`vault`, escrow authority `auth`). The EWMA oracle instance is in `ProgramInstancesOracle`.
- `Inv`: `RealmEscrowSolvent` (vault SPL balance covers the sum of live vote escrows).
- `Post`: a live escrow whose owner did not sign keeps its owner and bytes (owner-only frame).
- `Adm`: `GovTxBounds` (distinct keys), `auth` not a signer, no escrow PDA collision.
- `Env` (`GovEnv`): a transaction of any other program, in which `auth` does not sign. Accounts
  owned by `pid` keep owner and data, no account becomes a non-zero `pid`-owned account, and the
  vault keeps its token fields and at least its token balance.
- `footprint`: claimed for ops 5 (`FinalizeProposal`) and 10 (`VetoProposal`) only.
Ops 5 and 10 also get `ExitStepIff` instances, and Op 5 a liveness stage through it.
Op 2 gets a forward wait-then-unlock liveness.
`gov_funded_voter_trace` is a concrete trace from `InitGovRealm`: an external token transfer funds
a new voter, who then locks.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslEvent LeanSVM.Verify.DslLiveness
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslTrailAndMatcher
open Percolator Percolator.GovernanceModule Percolator.Governance.Impl Percolator.Governance.Audit
open Percolator.Governance.Proofs Percolator.Governance.Abi LeanSVM.Verify.DslLedger
open LeanSVM.Svm.WitnessKit (mkZeroBytes)

/-- The compiled Governance module with the default CPI runtime. -/
def govProgram : ProgramDispatch := { entrypoint := Percolator.GovernanceModule.dispatch }

theorem govProgram_exec (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) :
    govProgram.exec c pid ms sg ix = GovernanceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  unfold ProgramDispatch.exec
  rw [show govProgram.cpiHandler = defaultCpiHandler from rfl, serializeTxWithCpi_default]
  rfl

theorem govProgram_ok (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : govProgram.ok c pid ms sg ix = govOk c pid ms sg ix := by
  unfold ProgramDispatch.ok govOk
  rw [govProgram_exec]

theorem govProgram_run (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : govProgram.run c pid ms sg ix = runGov c pid ms sg ix := by
  unfold ProgramDispatch.run runGov executeChainTxn
  rw [govProgram_exec]
  rfl

/-- Opcode routing of the Governance module. -/
def govHandler (op : UInt8) (input : Ptr) : SolanaM Unit :=
  if op == 0 then handleInitGovRealm input
  else if op == 1 then handleLockVoteCoins input
  else if op == 2 then handleUnlockVoteCoins input
  else if op == 3 then handleCreateProposal input
  else if op == 4 then handleCastVote input
  else if op == 5 then handleFinalizeProposal input
  else if op == 6 then handleAllocVoteRecord input
  else if op == 7 then handleCloseVoteEscrow input
  else if op == 8 then handleCloseVoteRecord input
  else if op == 9 then handleCloseProposal input
  else if op == 10 then handleVetoProposal input
  else SolanaM.fail GErr.badOp

theorem gov_route (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) :
    govProgram.exec c pid ms sg ix =
      govHandler (byteArrayRead ix 0) ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  rw [govProgram_exec]
  exact dispatch_eq_of_tag (pid := pid) hB hPos

/-! ### 1. `ExitStepIff` instances: Op 5 and Op 10 -/

/-- Op 5 (`FinalizeProposal`) as an `ExitStepIff` over the real dispatcher. -/
theorem gov_finalize_exitStep : ExitStepIff govProgram 5 (fun _ : Fin 3 => .distinct)
    (fun _ _ _ => True)
    (fun x s c => (finalizeProposalHandler.model x c.slot).Enabled (fun _ _ => False) s c.acctOrEmpty)
    none (fun x s c => (finalizeProposalHandler.model x c.slot).commit s c) := by
  refine exitStep_iff_strictParse govProgram 5 GErr.aliased (finalizeProposalHandler.run getClockSlot)
    (fun x c => finalizeProposalHandler.model x c.slot) (by decide)
    (fun c pid ms sg ix hB hPos hOp => ?_) (fun c pid ms sg ix S hLen hPos hOp => ?_)
  · rw [gov_route c pid ms sg ix hB hPos, hOp, show govProgram.cpiHandler = defaultCpiHandler from rfl,
      serializeTxWithCpi_default]
    change handleFinalizeProposal ACC_MEM_LO _ = _
    rw [handleFinalizeProposal_eq]
    rfl
  · obtain ⟨w, hClk⟩ := clock_exec (pid := pid) S.bounds
    have hv := (finalizeProposalHandler.verify_prefix finalizeProposalHandler_safe
      finalizeProposalHandler_bounded S GErr.aliased STACK_MEM_HI c.slot hLen hClk).valid
    have hEq := dispatch_eq_op5 (pid := pid) S.bounds hPos hOp
    have hPre : { S.slots.sPre with stackSp := STACK_MEM_HI } = S.slots.sPre := rfl
    rw [hPre, ← hEq] at hv
    rw [govProgram_ok, govProgram_run]
    exact Contract.refines (prog := GovernanceModule.dispatch) (ix := ix) hv

/-- Op 10 (`VetoProposal`) as an `ExitStepIff` over the real dispatcher. -/
theorem gov_veto_exitStep : ExitStepIff govProgram 10 (fun _ : Fin 4 => .distinct)
    (fun _ _ _ => True)
    (fun x s c => (vetoProposalHandler.model x c.slot).Enabled (fun _ _ => False) s c.acctOrEmpty)
    none (fun x s c => (vetoProposalHandler.model x c.slot).commit s c) := by
  refine exitStep_iff_strictParse govProgram 10 GErr.aliased (vetoProposalHandler.run getClockSlot)
    (fun x c => vetoProposalHandler.model x c.slot) (by decide)
    (fun c pid ms sg ix hB hPos hOp => ?_) (fun c pid ms sg ix S hLen hPos hOp => ?_)
  · rw [gov_route c pid ms sg ix hB hPos, hOp, show govProgram.cpiHandler = defaultCpiHandler from rfl,
      serializeTxWithCpi_default]
    change handleVetoProposal ACC_MEM_LO _ = _
    rw [handleVetoProposal_eq]
    rfl
  · obtain ⟨w, hClk⟩ := clock_exec (pid := pid) S.bounds
    have hv := (vetoProposalHandler.verify_prefix vetoProposalHandler_safe
      vetoProposalHandler_bounded S GErr.aliased STACK_MEM_HI c.slot hLen hClk).valid
    have hEq := dispatch_eq_op10 (pid := pid) S.bounds hPos hOp
    have hPre : { S.slots.sPre with stackSp := STACK_MEM_HI } = S.slots.sPre := rfl
    rw [hPre, ← hEq] at hv
    rw [govProgram_ok, govProgram_run]
    exact Contract.refines (prog := GovernanceModule.dispatch) (ix := ix) hv

/-! ### 2. The Governance `ProgramContract` -/

/-- A live vote escrow whose owner did not sign keeps its program owner and its bytes. -/
def GovOwnerFrame (pid : Pubkey) (c : Chain) (sg : List Pubkey)
    (post : Pubkey → Option ChainAcct) : Prop :=
  ∀ k a, c.accts k = some a → a.owner = pid → a.data.size = VoteEscrow.size.toNat →
    (VoteEscrow.readBytes a.data).magic = GOV_ESCROW_MAGIC → a.lamports ≠ 0 →
    (VoteEscrow.readBytes a.data).owner ∉ sg →
    ∃ a', post k = some a' ∧ a'.owner = pid ∧ a'.data = a.data ∧ a'.lamports ≠ 0

/-- What a transaction of a program other than `pid`, not signed by `auth`, leaves in place under
    the runtime rules. `owned` and `fresh`: only `pid` changes the data of its accounts, and an
    account handed to `pid` arrives zeroed. `vaultKept`: the SPL Token program moves a balance out
    of `auth`'s undelegated account, or changes its fields, only with `auth`'s authority. A close
    authority set on the vault is assumed not to close it. -/
structure GovEnv (pid vault auth : Pubkey) (c c' : Chain) : Prop where
  owned : ∀ k a, c.accts k = some a → a.owner = pid →
    ∃ lam, a.lamports.toNat ≤ lam.toNat ∧ c'.accts k = some { a with lamports := lam }
  fresh : ∀ k a', c'.accts k = some a' → a'.owner = pid →
    (∃ a, c.accts k = some a ∧ a.owner = pid) ∨
      ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0
  vaultKept : ∀ a, c.accts vault = some a → a.owner = splTokenProgId → a.splOwner = auth →
    a.splDelegateOpt = 0 → a.lamports ≠ 0 → ∃ a', c'.accts vault = some a' ∧ a'.owner = a.owner ∧
      a'.data.size = a.data.size ∧ a'.lamports ≠ 0 ∧ a'.splMint = a.splMint ∧
      a'.splOwner = a.splOwner ∧ a'.splDelegateOpt = a.splDelegateOpt ∧
      a'.splDelegate = a.splDelegate ∧ a'.splCloseAuthOpt = a.splCloseAuthOpt ∧
      a'.splCloseAuth = a.splCloseAuth ∧ a'.splIsNative = a.splIsNative ∧
      a'.splState = a.splState ∧ a.splAmount.toNat ≤ a'.splAmount.toNat

private theorem escrowContrib_zeroed {pid realm k : Pubkey} {a : ChainAcct}
    (h : ∀ i, i < a.data.size → byteArrayRead a.data i = 0) :
    escrowContrib pid realm k (some a) = 0 := by
  unfold escrowContrib
  dsimp only
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have hz : ∀ i, i < 4 → byteArrayRead a.data (VoteEscrow.magicOff.toNat + i) = 0 := fun i hi => by
      refine h _ ?_
      rw [hc.2]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (by decide)
    have hMagic : (VoteEscrow.readBytes a.data).magic = 0 := by
      change byteArrayReadU32 a.data VoteEscrow.magicOff.toNat = 0
      have h0 := hz 0 (by decide)
      rw [Nat.add_zero] at h0
      unfold byteArrayReadU32
      rw [h0, hz 1 (by decide), hz 2 (by decide), hz 3 (by decide)]
      rfl
    rw [hMagic, show ((0 : UInt32) == GOV_ESCROW_MAGIC) = false by decide]
    rfl
  · rfl

private theorem escrowContrib_foreign {pid realm k : Pubkey} {a : ChainAcct} (h : a.owner ≠ pid) :
    escrowContrib pid realm k (some a) = 0 := by
  simp [escrowContrib, h]

private theorem sumKeys_le {κ α : Type} {contrib : κ → α → Nat} {db db' : κ → α}
    (h : ∀ k, contrib k (db' k) ≤ contrib k (db k)) (ks : List κ) :
    sumKeys contrib ks db' ≤ sumKeys contrib ks db := by
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k rest ih => exact Nat.add_le_add (h k) ih

/-- `RealmEscrowSolvent` survives every `GovEnv` step. -/
theorem GovEnv.solvent {pid realm vault auth : Pubkey} {c c' : Chain}
    (inv : RealmEscrowSolvent pid realm vault auth c.accts) (env : GovEnv pid vault auth c c') :
    RealmEscrowSolvent pid realm vault auth c'.accts := by
  obtain ⟨⟨rA, hr, hrO, hrS, hrM, hrV, hrL⟩, ⟨vA, hv, hvO, hvS, hvA, hvD, hvN, hvSt, hvL⟩,
    ks, hNd, hCov, hSolv⟩ := inv
  have le : ∀ k, escrowContrib pid realm k (c'.accts k) ≤ escrowContrib pid realm k (c.accts k) := by
    intro k
    cases h' : c'.accts k with
    | none => exact Nat.zero_le _
    | some a' =>
      by_cases hOwn : a'.owner = pid
      · rcases env.fresh k a' h' hOwn with ⟨a, ha, haO⟩ | hZero
        · obtain ⟨lam, _, hPost⟩ := env.owned k a ha haO
          cases Option.some.inj (h'.symm.trans hPost)
          rw [ha]
          exact Nat.le_refl _
        · rw [escrowContrib_zeroed hZero]
          exact Nat.zero_le _
      · rw [escrowContrib_foreign hOwn]
        exact Nat.zero_le _
  obtain ⟨lam, hLam, hr'⟩ := env.owned realm rA hr hrO
  obtain ⟨vA', hv', hO, hS, hL, _, hA, hD, _, _, _, hN, hSt, hAmt⟩ :=
    env.vaultKept vA hv hvO hvA hvD hvL
  refine ⟨⟨_, hr', hrO, hrS, hrM, hrV, fun h0 => hrL ?_⟩,
    ⟨vA', hv', hO.trans hvO, hS.trans hvS, hA.trans hvA, hD.trans hvD, hN.trans hvN,
      hSt.trans hvSt, hL⟩,
    ks, hNd, fun k hk => hCov k (Nat.ne_of_gt
      (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hk) (le k))), ?_⟩
  · have h0' : lam = 0 := h0
    rw [h0'] at hLam
    exact UInt64.toNat_inj.mp (Nat.le_zero.mp hLam)
  · refine Nat.le_trans (sumKeys_le le ks) (Nat.le_trans hSolv ?_)
    unfold vaultSplBalance
    rw [hv, hv']
    exact hAmt

private def govOps : List UInt8 := (List.range 11).map UInt8.ofNat

/-- `ProgramContract` of the Governance module for one realm. -/
def govContract (pid realm vault auth : Pubkey) : ProgramContract govProgram pid where
  ops := govOps
  handler := govHandler
  route := fun op _ c ms sg ix hB hPos hOp => by
    subst hOp
    rw [show govProgram.cpiHandler = defaultCpiHandler from rfl, serializeTxWithCpi_default]
    exact gov_route c pid ms sg ix hB hPos
  Adm := fun c ms sg ix => GovTxBounds c ms sg ix ∧ auth ∉ sg ∧
    NoEscrowPdaCollision c pid realm auth ms
  closed := fun c ms sg ix adm h => by
    have hBad : ix.size = 0 ∨ 11 ≤ (byteArrayRead ix 0).toNat := h.imp_right fun hNot => by
      refine Nat.le_of_not_lt fun hlt => hNot ?_
      exact List.mem_map.mpr ⟨_, List.mem_range.mpr hlt, UInt8.ofNat_toNat⟩
    rw [govProgram_ok]
    exact (governanceRejectsUnknownOpcode_proved c pid ms sg ix adm.1 hBad).1
  Post := fun _ c _ sg _ post => GovOwnerFrame pid c sg post
  step := fun _ _ c ms sg ix adm _ _ _ k a ha hOwn hSize hMagic hLive hSign => by
    rw [govProgram_run]
    rcases escrowBytesOnlyOwnerOrVoteLock_proved c pid ms sg ix k a adm.1 ha hOwn hSize hMagic hLive with
      hSame | hSigned
    · exact hSame
    · exact absurd hSigned.1 hSign
  Inv := fun c => RealmEscrowSolvent pid realm vault auth c.accts
  ledgerVC := fun _ _ c ms sg ix inv adm _ _ _ _ => by
    rw [govProgram_run]
    exact escrowGenesisAndPreservation_proved.2 c pid realm vault auth ms sg ix adm.1 adm.2.1 adm.2.2 inv
  Genesis := fun c => ∃ c0 mint tok rest sg ix,
    let ms : List TxAccMeta := ⟨realm, true⟩ :: mint :: ⟨vault, false⟩ :: tok :: rest
    GovTxBounds c0 ms sg ix ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 0 ∧ govOk c0 pid ms sg ix = true ∧
    (c0.acctOrEmpty realm).lamports ≠ 0 ∧ (c0.acctOrEmpty vault).lamports ≠ 0 ∧
    (c0.acctOrEmpty vault).splIsNative = 0 ∧ (∀ k, escrowContrib pid realm k (c0.accts k) = 0) ∧
    (c0.acctOrEmpty vault).splOwner = auth ∧ c = runGov c0 pid ms sg ix
  genesis_inv := fun c ⟨c0, mint, tok, rest, sg, ix, hB, hPos, hOp, ok, hr, hv, hn, hz, hAuth, hc⟩ => by
    subst hc hAuth
    exact escrowGenesisAndPreservation_proved.1 c0 pid ⟨realm, true⟩ mint ⟨vault, false⟩ tok rest sg ix
      hB hPos hOp ok hr hv hn hz
  Env := GovEnv pid vault auth
  env_inv := fun _ _ inv env => env.solvent inv
  tick_inv := fun _ _ inv _ => inv
  footprint := fun op ms =>
    if op = 5 then some ((ms.take 1).map TxAccMeta.key)
    else if op = 10 then some ((ms.take 2).map TxAccMeta.key) else none
  frameVC := fun op _ c ms sg ix fp hFp adm hPos hOp ok k hk live => by
    rw [govProgram_ok] at ok
    rw [govProgram_run]
    have hLen := dispatch_min_accts_core adm.1 hPos ok
    have keep : ∀ d : Chain, d.accts k = c.accts k ∨ (d.accts k = none ∧ (c.acctOrEmpty k).lamports = 0) →
        d.accts k = c.accts k := fun _ h => h.resolve_right fun dead => live dead.2
    by_cases h5 : op = 5
    · subst h5
      cases hFp
      have h3 : 3 ≤ ms.length := hLen.2.2.2.2.2.1 hOp
      rcases ms with _ | ⟨prop, _ | ⟨r, _ | ⟨mint, rest⟩⟩⟩
      all_goals simp only [List.length_nil, List.length_cons] at h3
      all_goals try omega
      exact keep _ ((finalize_step_frame adm.1 hPos hOp ok).2 k (by simpa using hk))
    · by_cases h10 : op = 10
      · subst h10
        cases hFp
        have h4 : 4 ≤ ms.length := hLen.2.2.2.2.2.2.2.2.2.2 hOp
        rcases ms with _ | ⟨vp, _ | ⟨orig, _ | ⟨r, _ | ⟨mint, rest⟩⟩⟩⟩
        all_goals simp only [List.length_nil, List.length_cons] at h4
        all_goals try omega
        have hk' : k ≠ vp.key ∧ k ≠ orig.key := by simpa using hk
        exact keep _ ((veto_step_frame adm.1 hPos hOp ok).2.2 k hk'.1 hk'.2)
      · simp [h5, h10] at hFp

/-- Escrow solvency across every Governance trace from a successful `InitGovRealm`. -/
theorem gov_solvency_trace {pid realm vault auth : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowed : Pubkey → Prop} {c0 cN : Chain} {tr : List LivenessEvent}
    (hGen : (govContract pid realm vault auth).Genesis c0)
    (h : ReachChain ((govContract pid realm vault auth).Step isOffCurve isProgPda allowed) c0 cN tr) :
    RealmEscrowSolvent pid realm vault auth cN.accts :=
  (govContract pid realm vault auth).trace hGen h

/-- The Governance genesis predicate is inhabited by the state after a concrete successful
    `InitGovRealm`. -/
theorem gov_genesis_nonempty : ∃ c0 pid realm mint vault tok sg ix,
    let ms : List TxAccMeta := [⟨realm, true⟩, mint, ⟨vault, false⟩, tok]
    govOk c0 pid ms sg ix = true ∧
    (govContract pid realm vault (c0.acctOrEmpty vault).splOwner).Genesis (runGov c0 pid ms sg ix) := by
  obtain ⟨c0, _, pid, realm, mint, vault, auth, _, hB, ok, hr, hv, hn, hAuth, hz, _⟩ :=
    escrowGenesisAndPreservationNV_proved
  refine ⟨c0, pid, realm, ⟨mint, false⟩, vault, ⟨splTokenProgId, false⟩, [realm], _, ok, c0,
    ⟨mint, false⟩, ⟨splTokenProgId, false⟩, [], [realm], _, hB, ?_, ?_, ok, hr, hv, hn, hz, rfl, rfl⟩
  · exact Nat.succ_pos _
  · rfl

/-- Frame corollary: `FinalizeProposal` changes no funded account other than the proposal. -/
theorem gov_finalize_frame {pid realm vault auth k : Pubkey} {c : Chain} {prop : TxAccMeta}
    {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (adm : (govContract pid realm vault auth).Adm c (prop :: rest) sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 5) (hk : k ≠ prop.key) (live : (c.acctOrEmpty k).lamports ≠ 0) :
    (govProgram.run c pid (prop :: rest) sg ix).accts k = c.accts k :=
  (govContract pid realm vault auth).frame (op := 5) (fp := [prop.key])
    (show (5 : UInt8) ∈ govOps by decide) rfl adm hPos hOp (by simpa using hk) live

/-- Liveness stage through the Op 5 `ExitStepIff`: an enabled `FinalizeProposal` is a contract step
    that commits exactly the handler model. -/
theorem gov_finalize_liveness (pid realm vault auth : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hLen : 3 ≤ ms.length) {isOffCurve : IsOffCurvePda}
    {isProgPda allowed : Pubkey → Prop} (hSign : ∀ k ∈ sg, allowed k ∧ ¬ isOffCurve k)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 5) :
    let K := govContract pid realm vault auth
    let model := fun c : Chain =>
      finalizeProposalHandler.model (Query.inputs c ms sg ix pid (prefixIndex 3 hLen)) c.slot
    LivenessStage (K.Step isOffCurve isProgPda allowed)
      (fun c => K.Adm c ms sg ix ∧ (model c).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty)
      (fun _ => True) (fun c c' => c'.accts = (model c).commit ⟨pid, ms, sg⟩ c) := by
  intro K model
  refine K.exitStage gov_finalize_exitStep (fun _ => ms) (fun _ => sg) (fun _ => ix) fun c h => ?_
  exact ⟨h.1, hSign, PrefixWithDup.ofStrict (strictPrefix h.1.1) hLen, hPos, hOp, trivial, h.2, trivial,
    fun _ hAccts _ => ⟨trivial, hAccts⟩⟩

/-! ### 3. Liveness: wait for the time lock, then unlock -/

/-- Premises of `UnlockVoteCoinsForward` (all but the time lock) together with contract admissibility. -/
structure UnlockReady (pid realm vault auth escrow owner ownerTok mint : Pubkey) (sg : List Pubkey)
    (amount : UInt64) (dec : UInt8) (c : Chain) : Prop where
  setup : LocalTxSetup c (unlockVoteMetas realm escrow owner ownerTok mint vault auth) sg
    (unlockVoteIx amount) pid
  signed : owner ∈ sg
  noAuthSig : auth ∉ sg
  noCollision : NoEscrowPdaCollision c pid realm auth
    (unlockVoteMetas realm escrow owner ownerTok mint vault auth)
  realmAcct : (c.acctOrEmpty realm).owner = pid ∧ (c.acctOrEmpty realm).data.size = GovRealm.size.toNat ∧
    (GovRealm.readBytes (c.acctOrEmpty realm).data).magic = GOV_REALM_MAGIC ∧
    (GovRealm.readBytes (c.acctOrEmpty realm).data).mint = mint ∧
    (GovRealm.readBytes (c.acctOrEmpty realm).data).escrowVault = vault
  escrowAcct : (c.acctOrEmpty escrow).owner = pid ∧
    (c.acctOrEmpty escrow).data.size = VoteEscrow.size.toNat ∧ (c.acctOrEmpty escrow).lamports ≠ 0 ∧
    (VoteEscrow.readBytes (c.acctOrEmpty escrow).data).magic = GOV_ESCROW_MAGIC ∧
    (VoteEscrow.readBytes (c.acctOrEmpty escrow).data).realm = realm ∧
    (VoteEscrow.readBytes (c.acctOrEmpty escrow).data).owner = owner
  amountOk : 0 < amount ∧ amount ≤ (VoteEscrow.readBytes (c.acctOrEmpty escrow).data).amount
  live : (c.acctOrEmpty vault).lamports ≠ 0 ∧ (c.acctOrEmpty ownerTok).lamports ≠ 0
  spl : SplTransferFacts (c.acctOrEmpty vault) (c.acctOrEmpty mint) (c.acctOrEmpty ownerTok) mint auth
    amount dec
  pda : pdaDerive (pda3SeedsBytes TAG_GOV_ESCROW realm
    (GovRealm.readBytes (c.acctOrEmpty realm).data).escAuthBump) (pubkeyToBytes pid) = pubkeyToBytes auth
  offCurve : ConcreteIsOffCurvePda auth

/-- Exact token movement of an unlock of `amount` from `vault` to `ownerTok`. -/
def Unlocked (vault ownerTok : Pubkey) (amount : UInt64) (c c' : Chain) : Prop :=
  (c'.acctOrEmpty vault).splAmount = (c.acctOrEmpty vault).splAmount - amount ∧
  (c'.acctOrEmpty ownerTok).splAmount = (c.acctOrEmpty ownerTok).splAmount + amount

/-- From a locked escrow: advance the clock to `unlockSlot`, then `UnlockVoteCoins` succeeds with the
    exact token movement and the realm stays solvent. -/
theorem gov_wait_unlock_liveness (pid realm vault auth escrow owner ownerTok mint : Pubkey)
    (sg : List Pubkey) (amount unlockSlot : UInt64) (dec : UInt8) {isOffCurve : IsOffCurvePda}
    {isProgPda allowed : Pubkey → Prop} (hSign : ∀ k ∈ sg, allowed k ∧ ¬ isOffCurve k) :
    let Ready := UnlockReady pid realm vault auth escrow owner ownerTok mint sg amount dec
    let K := govContract pid realm vault auth
    LivenessStage (K.Step isOffCurve isProgPda allowed)
      (fun c => (Ready c ∧ c.slot ≤ unlockSlot ∧
        (VoteEscrow.readBytes (c.acctOrEmpty escrow).data).unlockSlot = unlockSlot) ∧ K.Inv c)
      (fun c => True ∧ K.Inv c) (Unlocked vault ownerTok amount) := by
  intro Ready K
  refine K.liveness (P1 := fun c => Ready c ∧
      (VoteEscrow.readBytes (c.acctOrEmpty escrow).data).unlockSlot ≤ c.slot)
    (K.waitStage (fun _ => unlockSlot) (fun c h => UInt64.le_iff_toNat_le.mp h.2.1) fun c h => ?_)
    (K.txStage (Rel := Unlocked vault ownerTok amount)
      (fun _ => unlockVoteMetas realm escrow owner ownerTok mint vault auth) (fun _ => sg)
      (fun _ => unlockVoteIx amount) fun c h => ?_)
    (fun _ _ _ _ _ _ hWait hUnlock => by
      subst hWait
      exact hUnlock)
  · exact ⟨{ h.1 with setup := ⟨h.1.setup.sizes, h.1.setup.count, h.1.setup.packet, h.1.setup.keys⟩ },
      h.2.2 ▸ UInt64.le_refl _⟩
  · obtain ⟨r, hSlot⟩ := h
    have hFwd := unlockVoteCoinsForward_proved c pid realm escrow owner ownerTok mint vault auth sg
      amount dec r.setup r.signed r.realmAcct.1 r.realmAcct.2.1 r.realmAcct.2.2.1 r.realmAcct.2.2.2.1
      r.realmAcct.2.2.2.2 r.escrowAcct.1 r.escrowAcct.2.1 r.escrowAcct.2.2.1 r.escrowAcct.2.2.2.1
      r.escrowAcct.2.2.2.2.1 r.escrowAcct.2.2.2.2.2 r.amountOk.1 r.amountOk.2 hSlot r.live.1 r.live.2
      r.spl r.pda r.offCurve
    refine ⟨⟨⟨r.setup.bounds, r.setup.keys⟩, r.noAuthSig, r.noCollision⟩, hSign, ?_, trivial, ?_⟩
    · rw [govProgram_ok]
      exact hFwd.1
    · rw [govProgram_run]
      exact ⟨hFwd.2.2.1, hFwd.2.2.2.1⟩

/-! ### 4. Witness: a voter funded by another program after `InitGovRealm`, then locking -/

@[instance_reducible]
private def chainAcctDecEq : DecidableEq ChainAcct := fun a b =>
  decidable_of_iff (a.key = b.key ∧ a.owner = b.owner ∧ a.lamports = b.lamports ∧ a.data = b.data ∧
    a.executable = b.executable) (by
    cases a
    cases b
    simp)

attribute [local instance] chainAcctDecEq

private abbrev funderKey : Pubkey := ⟨201, 202, 203, 204⟩
private abbrev funderTokKey : Pubkey := ⟨205, 206, 207, 208⟩
private abbrev payerKey : Pubkey := ⟨209, 210, 211, 212⟩

/-- The system account that pays the rent of the two accounts the external transaction creates. -/
private def payerAcct (lamports : UInt64) : ChainAcct :=
  ⟨payerKey, systemProgId, lamports, mkZeroBytes 0, false⟩

private def fundedC0 : Chain := Svm.WitnessKit.mkChain
  [ (abiRealmKey, mkFreshRealmAcct)
  , (abiMintKey, mkMintAcct 1000)
  , (abiVaultKey, mkSplTokAcct abiVaultKey abiEscAuthKey 0)
  , (splTokenProgId, abiSplProgAcct)
  , (funderTokKey, mkSplTokAcct funderTokKey funderKey 1000)
  , (payerKey, payerAcct 3_000_000) ]
  10

private def fundedC1 : Chain := Svm.WitnessKit.mkChain
  [ (abiRealmKey, mkRealmAcct 50)
  , (abiMintKey, mkMintAcct 1000)
  , (abiVaultKey, mkSplTokAcct abiVaultKey abiEscAuthKey 0)
  , (splTokenProgId, abiSplProgAcct)
  , (funderTokKey, mkSplTokAcct funderTokKey funderKey 1000)
  , (payerKey, payerAcct 3_000_000) ]
  10

/-- The external transaction: 300 tokens move from the funder into a new voter token account, a
    zeroed escrow account is allocated to the program, and the payer is debited 2,000,000 lamports,
    1,000,000 for each new account. -/
private def fundedC2 : Chain := Svm.WitnessKit.mkChain
  [ (abiRealmKey, mkRealmAcct 50)
  , (abiMintKey, mkMintAcct 1000)
  , (abiVaultKey, mkSplTokAcct abiVaultKey abiEscAuthKey 0)
  , (splTokenProgId, abiSplProgAcct)
  , (funderTokKey, mkSplTokAcct funderTokKey funderKey 700)
  , (abiOwnTokKey, mkSplTokAcct abiOwnTokKey abiOwnerKey 300)
  , (abiEscrowKey, ⟨abiEscrowKey, abiGovPid, 1_000_000, mkZeroBytes VoteEscrow.size.toNat, false⟩)
  , (payerKey, payerAcct 1_000_000) ]
  10

private theorem fundedInit_bounds :
    GovTxBounds fundedC0 initRealmMs [abiRealmKey] initRealmIx50 :=
  ⟨⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem fundedInit_ok :
    govOk fundedC0 abiGovPid initRealmMs [abiRealmKey] initRealmIx50 = true := by
  decide +kernel

private theorem chain_ext {a b : Chain} (h : a.accts = b.accts) (hs : a.slot = b.slot)
    (he : a.epochStartTimestamp = b.epochStartTimestamp) (hp : a.epoch = b.epoch)
    (hl : a.leaderScheduleEpoch = b.leaderScheduleEpoch) (hu : a.unixTimestamp = b.unixTimestamp)
    (hr : a.rent = b.rent) : a = b := by
  cases a
  cases b
  subst h hs he hp hl hu hr
  rfl

/-- `InitGovRealm` writes only the realm account. -/
private theorem fundedInit_run :
    runGov fundedC0 abiGovPid initRealmMs [abiRealmKey] initRealmIx50 = fundedC1 := by
  have hRealm : (runGov fundedC0 abiGovPid initRealmMs [abiRealmKey] initRealmIx50).accts
      abiRealmKey = fundedC1.accts abiRealmKey := by
    decide +kernel
  have hOk := fundedInit_ok
  unfold govOk at hOk
  unfold runGov executeChainTxn at hRealm ⊢
  dsimp only at hRealm ⊢
  cases hEx : GovernanceModule.dispatch ACC_MEM_LO
      (serializeTx fundedC0 initRealmMs [abiRealmKey] initRealmIx50 abiGovPid) with
  | err e t =>
    rw [hEx] at hOk
    cases hOk
  | ok u sPost =>
    rw [hEx] at hRealm
    refine chain_ext (funext fun k => ?_) rfl rfl rfl rfl rfl rfl
    change (commitTx fundedC0 initRealmMs [abiRealmKey] sPost).accts k = _
    by_cases hk : k = abiRealmKey
    · subst hk
      exact hRealm
    · have hSame : fundedC1.accts k = fundedC0.accts k := by
        unfold fundedC0 fundedC1 Svm.WitnessKit.mkChain
        simp [List.find?, beq_false_of_ne (Ne.symm hk)]
      rcases commitTx_accts_cases fundedC0 initRealmMs [abiRealmKey] sPost k with
        h | ⟨j, _, _, hW, _⟩
      · exact h.trans hSame.symm
      · simp [initRealmMs, metaIsWritable, Ne.symm hk] at hW

private theorem fundedGenesis :
    (govContract abiGovPid abiRealmKey abiVaultKey abiEscAuthKey).Genesis fundedC1 := by
  have hZero : ∀ k, escrowContrib abiGovPid abiRealmKey k (fundedC0.accts k) = 0 := by
    intro k
    by_cases h0 : k = abiRealmKey
    · subst h0
      decide +kernel
    cases ha : fundedC0.accts k with
    | none => rfl
    | some a =>
      refine escrowContrib_foreign ?_
      unfold fundedC0 Svm.WitnessKit.mkChain at ha
      simp only [List.find?, beq_false_of_ne (Ne.symm h0), Option.map_eq_some_iff] at ha
      obtain ⟨e, he, rfl⟩ := ha
      revert he
      repeat' split
      all_goals intro he
      all_goals cases he
      all_goals decide +kernel
  exact ⟨fundedC0, ⟨abiMintKey, false⟩, ⟨splTokenProgId, false⟩, [], [abiRealmKey], initRealmIx50,
    fundedInit_bounds, by decide, by decide, fundedInit_ok, by decide, by decide, by decide +kernel,
    hZero, by decide +kernel, fundedInit_run.symm⟩

/-- Every `fundedC1` account other than the funder's and the payer is unchanged by the external transaction. -/
private theorem funded_kept (k : Pubkey) (a : ChainAcct) (h : fundedC1.accts k = some a)
    (hk : k ≠ funderTokKey) (hPay : k ≠ payerKey) : fundedC2.accts k = some a := by
  have hNew : ∀ x, fundedC1.accts x = none → k ≠ x := fun x hx hkx => by
    rw [hkx, hx] at h
    cases h
  have h1 := hNew abiOwnTokKey (by decide +kernel)
  have h2 := hNew abiEscrowKey (by decide +kernel)
  rw [← h]
  unfold fundedC1 fundedC2 Svm.WitnessKit.mkChain
  simp [List.find?, beq_false_of_ne (Ne.symm hk), beq_false_of_ne (Ne.symm h1),
    beq_false_of_ne (Ne.symm h2), beq_false_of_ne (Ne.symm hPay)]

/-- The accounts the external transaction adds or rewrites. -/
private theorem funded_changed (k : Pubkey) (a' : ChainAcct) (h : fundedC2.accts k = some a')
    (hOwn : a'.owner = abiGovPid) :
    fundedC1.accts k = some a' ∨
      (fundedC1.accts k = none ∧ ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0) := by
  by_cases hF : k = funderTokKey
  · subst hF
    have hA : fundedC2.accts funderTokKey = some (mkSplTokAcct funderTokKey funderKey 700) := by
      decide +kernel
    cases Option.some.inj (h.symm.trans hA)
    exact absurd hOwn (by decide +kernel)
  by_cases hT : k = abiOwnTokKey
  · subst hT
    have hA : fundedC2.accts abiOwnTokKey = some (mkSplTokAcct abiOwnTokKey abiOwnerKey 300) := by
      decide +kernel
    cases Option.some.inj (h.symm.trans hA)
    exact absurd hOwn (by decide +kernel)
  by_cases hE : k = abiEscrowKey
  · subst hE
    have hA : fundedC2.accts abiEscrowKey = some ⟨abiEscrowKey, abiGovPid, 1_000_000,
        mkZeroBytes VoteEscrow.size.toNat, false⟩ := by
      decide +kernel
    cases Option.some.inj (h.symm.trans hA)
    refine .inr ⟨by decide +kernel, ?_⟩
    change ∀ i, i < (mkZeroBytes VoteEscrow.size.toNat).size →
      byteArrayRead (mkZeroBytes VoteEscrow.size.toNat) i = 0
    decide +kernel
  by_cases hP : k = payerKey
  · subst hP
    have hA : fundedC2.accts payerKey = some (payerAcct 1_000_000) := by
      decide +kernel
    cases Option.some.inj (h.symm.trans hA)
    exact absurd hOwn (by decide +kernel)
  refine .inl ?_
  rw [← h]
  unfold fundedC1 fundedC2 Svm.WitnessKit.mkChain
  simp [List.find?, beq_false_of_ne (Ne.symm hF), beq_false_of_ne (Ne.symm hT),
    beq_false_of_ne (Ne.symm hE), beq_false_of_ne (Ne.symm hP)]

private theorem funded_funder_owner (a : ChainAcct) (h : fundedC1.accts funderTokKey = some a) :
    a.splOwner = funderKey := by
  have hA : fundedC1.accts funderTokKey = some (mkSplTokAcct funderTokKey funderKey 1000) := by
    decide +kernel
  cases Option.some.inj (h.symm.trans hA)
  decide +kernel

private theorem funded_payer (a : ChainAcct) (h : fundedC1.accts payerKey = some a) :
    a = payerAcct 3_000_000 := by
  have hA : fundedC1.accts payerKey = some (payerAcct 3_000_000) := by
    decide +kernel
  exact Option.some.inj (h.symm.trans hA)

private theorem funded_env : GovEnv abiGovPid abiVaultKey abiEscAuthKey fundedC1 fundedC2 := by
  refine ⟨fun k a h hOwn => ?_, fun k a' h hOwn => ?_, fun a h _ _ _ hLive => ?_⟩
  · have hk : k ≠ funderTokKey := fun hk => by
      subst hk
      have hA : fundedC1.accts funderTokKey = some (mkSplTokAcct funderTokKey funderKey 1000) := by
        decide +kernel
      cases Option.some.inj (h.symm.trans hA)
      exact absurd hOwn (by decide +kernel)
    have hPay : k ≠ payerKey := fun hPay => by
      subst hPay
      cases funded_payer a h
      exact absurd hOwn (by decide +kernel)
    exact ⟨a.lamports, Nat.le_refl _, funded_kept k a h hk hPay⟩
  · rcases funded_changed k a' h hOwn with hSame | ⟨_, hZero⟩
    · exact .inl ⟨a', hSame, hOwn⟩
    · exact .inr hZero
  · exact ⟨a, funded_kept _ a h (by decide) (by decide), rfl, rfl, hLive, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, Nat.le_refl _⟩

/-- The same pair of states is also a runtime external step, with the escrow authority as the only
    key that cannot sign. -/
private theorem funded_benign : DslChainStep abiGovPid govProgram.entrypoint govProgram.cpiHandler
    (· = abiEscAuthKey) (· = abiEscAuthKey) (fun _ => True) fundedC1 .externalBenign fundedC2 := by
  refine .externalBenign (fun k a h hOwn => ?_) (fun k a' hNone h hOwn => ?_)
    (fun k a h hTok hNo _ _ => ?_)
    (Nat.le_of_eq (by simp only [fundedC1, fundedC2, Svm.WitnessKit.mkChain]))
  · obtain ⟨lam, hLam, hPost⟩ := funded_env.owned k a h hOwn
    exact ⟨lam, hLam, hPost⟩
  · rcases funded_changed k a' h hOwn with hSame | ⟨_, hZero⟩
    · rw [hNone] at hSame
      cases hSame
    · exact hZero
  · have hk : k ≠ funderTokKey := fun hk => by
      subst hk
      rw [funded_funder_owner a h] at hNo
      rcases hNo with ⟨hOff, _⟩ | ⟨_, hNot⟩
      · exact absurd hOff (by decide)
      · exact hNot trivial
    have hPay : k ≠ payerKey := fun hPay => by
      subst hPay
      cases funded_payer a h
      exact absurd hTok.1 (by decide +kernel)
    exact ⟨a, funded_kept k a h hk hPay, hTok, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩

private abbrev fundedSg : List Pubkey := [abiOwnerKey, abiEscrowKey]

private theorem fundedLock_ok :
    govOk fundedC2 abiGovPid lockMs fundedSg (lockVoteIx 100) = true := by
  decide +kernel

private theorem fundedLock_adm :
    (govContract abiGovPid abiRealmKey abiVaultKey abiEscAuthKey).Adm fundedC2 lockMs fundedSg
      (lockVoteIx 100) := by
  refine ⟨⟨⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩, by decide,
    fun m hm hNe a hOwn hSize _ _ => ?_⟩
  simp only [lockMs, lockVoteMetas, List.mem_cons, List.not_mem_nil, or_false] at hm hOwn hSize
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hNe
  all_goals revert hOwn hSize
  all_goals decide +kernel

private abbrev fundedK := govContract abiGovPid abiRealmKey abiVaultKey abiEscAuthKey

private abbrev fundedStep : Chain → LivenessEvent → Chain → Prop :=
  fundedK.Step (· = abiEscAuthKey) (· = abiEscAuthKey) (fun _ => True)

private abbrev fundedEv : LivenessEvent := .tx lockMs fundedSg (lockVoteIx 100)

private def fundedC3 : Chain := govProgram.run fundedC2 abiGovPid lockMs fundedSg (lockVoteIx 100)

private theorem funded_facts : fundedC1.accts abiOwnTokKey = none ∧
    (fundedC2.acctOrEmpty abiOwnTokKey).splAmount = 300 := by
  decide +kernel

private theorem funded_post : (fundedC3.acctOrEmpty abiVaultKey).splAmount = 100 ∧
    (fundedC3.acctOrEmpty abiOwnTokKey).splAmount = 200 := by
  unfold fundedC3
  rw [govProgram_run]
  decide +kernel

/-- The external transaction conserves lamports: what the payer loses is what the two new accounts
    hold. -/
private theorem funded_lamports :
    (fundedC1.acctOrEmpty payerKey).lamports.toNat = 3_000_000 ∧
    (fundedC1.acctOrEmpty abiOwnTokKey).lamports.toNat = 0 ∧
    (fundedC1.acctOrEmpty abiEscrowKey).lamports.toNat = 0 ∧
    (fundedC2.acctOrEmpty payerKey).lamports.toNat +
      (fundedC2.acctOrEmpty abiOwnTokKey).lamports.toNat +
      (fundedC2.acctOrEmpty abiEscrowKey).lamports.toNat = 3_000_000 := by
  decide +kernel

attribute [local irreducible] fundedC0 fundedC1 fundedC2

private theorem funded_sign : ∀ k ∈ fundedSg, True ∧ ¬ k = abiEscAuthKey := fun k hk =>
  ⟨trivial, fun h => by
    subst h
    exact absurd hk (by decide)⟩

private theorem funded_env_step : fundedStep fundedC1 .externalBenign fundedC2 :=
  .env funded_benign funded_env

private theorem funded_tx_step : fundedStep fundedC2 fundedEv fundedC3 := by
  unfold fundedC3
  exact .tx _ _ _ _ fundedLock_adm funded_sign ((govProgram_ok ..).trans fundedLock_ok)

/-- **Non-vacuity of `GovEnv`**: from a successful `InitGovRealm` (`c1`), one external step moves 300
    tokens into a token account that did not exist and allocates the voter's zeroed escrow account.
    That voter's `LockVoteCoins` of 100 then succeeds in a contract trace. The final state is solvent
    with 100 tokens in the vault. The external step conserves lamports across the payer, the voter
    token account and the escrow. -/
theorem gov_funded_voter_trace : ∃ c1 c2 c3 : Chain,
    let K := govContract abiGovPid abiRealmKey abiVaultKey abiEscAuthKey
    let step := K.Step (· = abiEscAuthKey) (· = abiEscAuthKey) (fun _ => True)
    K.Genesis c1 ∧ c1.accts abiOwnTokKey = none ∧
    (c2.acctOrEmpty abiOwnTokKey).splAmount = 300 ∧
    step c1 .externalBenign c2 ∧ step c2 (.tx lockMs [abiOwnerKey, abiEscrowKey] (lockVoteIx 100)) c3 ∧
    ReachChain step c1 c3 [.externalBenign, .tx lockMs [abiOwnerKey, abiEscrowKey] (lockVoteIx 100)] ∧
    (c3.acctOrEmpty abiVaultKey).splAmount = 100 ∧
    (c3.acctOrEmpty abiOwnTokKey).splAmount = 200 ∧ K.Inv c3 ∧
    ∃ payer : Pubkey, (c1.acctOrEmpty payer).lamports.toNat = 3_000_000 ∧
      (c1.acctOrEmpty payer).lamports.toNat + (c1.acctOrEmpty abiOwnTokKey).lamports.toNat +
          (c1.acctOrEmpty abiEscrowKey).lamports.toNat =
        (c2.acctOrEmpty payer).lamports.toNat + (c2.acctOrEmpty abiOwnTokKey).lamports.toNat +
          (c2.acctOrEmpty abiEscrowKey).lamports.toNat := by
  have hReach : ReachChain fundedStep fundedC1 fundedC3 [.externalBenign, fundedEv] :=
    .cons funded_env_step (.cons funded_tx_step (.nil _))
  exact ⟨fundedC1, fundedC2, fundedC3, fundedGenesis, funded_facts.1, funded_facts.2,
    funded_env_step, funded_tx_step, hReach, funded_post.1, funded_post.2,
    gov_solvency_trace fundedGenesis hReach, payerKey, funded_lamports.1, by
      rw [funded_lamports.1, funded_lamports.2.1, funded_lamports.2.2.1, funded_lamports.2.2.2]⟩

end Percolator.Audit

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Audit."
