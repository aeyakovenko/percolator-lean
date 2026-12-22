import Percolator.Audit.Program
import Percolator.Incentives.Proofs.IncentivesEpochInv
import Percolator.Incentives.Proofs.IncentivesClaimFwd
import Percolator.Incentives.Proofs.IncentivesOp2NV
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Audit.ProgramInstancesIncentives

`ProgramContract` over the real `Percolator.IncentivesModule.dispatch` (default CPI runtime), for
one configuration account `cfgKey` and one `epoch`.
- `Inv`: some live target and pool lists satisfy `EpochCapState`.
- Cap trace: the pools' `totalMinted` sum is at most the epoch base mint and
  `terminalEpochMint`. This bounds the module's ledger field, not the SPL mint supply.
- `Post` / `footprint`: a successful op changes only the accounts in named slots. Op 0 may also
  initialize target accounts that had no magic, so it has no key footprint.
- `Adm`: `LocalTxSetup` (distinct instruction keys) and funded writable accounts. The aliased
  Op 6 layout `dest = owner` is therefore not covered.
- `Env`: external steps that keep accounts and slot.
Liveness: wait until the claim window opens, then `ClaimEpoch`. There is no forward theorem for
`SubmitReceipt`, so Submit and Claim are witnessed separately and not composed.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslLiveness LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit Percolator.Incentives.Proofs Percolator.Incentives.Abi
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.TypedCertifiedIncentivesModule

/-- The compiled Incentives module under the default CPI runtime. -/
abbrev incProgram : ProgramDispatch := plainProgram Percolator.IncentivesModule.dispatch

private def incHandler (op : UInt8) (input : Ptr) : SolanaM Unit :=
  if op == 0 then handleInitWithGenesisTargets input
  else if op == 1 then handleInitEpochPool input
  else if op == 2 then handleSubmitReceipt input
  else if op == 3 then handleClaimEpoch input
  else if op == 4 then handleApplyGovProposal input
  else if op == 5 then handleAllocRecord input
  else if op == 6 then handleCloseReceiptCheckpoint input
  else if op == 7 then handleCloseAppliedProposal input
  else if op == 8 then handleVetoPendingActivation input
  else SolanaM.fail IErr.badOp

private def incOps : List UInt8 := (List.range 9).map UInt8.ofNat

/-! ### 1. Per-op account frame -/

/-- Instruction account slots each op may change. -/
def incWrites : UInt8 → List Nat
  | 1 => [2]
  | 2 => [2, 3]
  | 3 => [1, 2, 4, 5]
  | 4 => [0, 2, 3]
  | 5 => [0, 1]
  | 6 => [1, 3]
  | 7 => [2, 3]
  | 8 => [0, 2]
  | _ => []

/-- Keys an op may change. Op 0 has no key footprint: its targets are selected by instruction
    data. -/
def incFootprint (op : UInt8) (ms : List TxAccMeta) : Option (List Pubkey) :=
  if op = 0 then none else some ((incWrites op).filterMap fun i => ms[i]?.map TxAccMeta.key)

/-- The keyed frame of ops 1-8, and the Op 0 rule: besides the configuration it writes only
    accounts that did not yet decode as anything with a target magic. -/
def IncPost (op : UInt8) (c : Chain) (ms : List TxAccMeta) (post : Pubkey → Option ChainAcct) :
    Prop :=
  (∀ fp, incFootprint op ms = some fp → ∀ k ∉ fp, post k = c.accts k) ∧
  (op = 0 → ∃ cfg rest, ms = cfg :: rest ∧
    ∀ k, k ≠ cfg.key → (tgtOf c k).magic ≠ 0 → post k = c.accts k)

private theorem IncPost.of_frame {op : UInt8} {c : Chain} {ms : List TxAccMeta}
    {post : Pubkey → Option ChainAcct} (hOp : op ≠ 0)
    (h : ∀ k, k ∉ (incWrites op).filterMap (fun i => ms[i]?.map TxAccMeta.key) → post k = c.accts k) :
    IncPost op c ms post := by
  refine ⟨fun fp hFp k hk => ?_, fun h0 => absurd h0 hOp⟩
  rw [incFootprint, ite_eq_right hOp] at hFp
  cases hFp
  exact h k hk

theorem inc_post {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {op : UInt8} (hMem : op ∈ incOps) (S : LocalTxSetup c ms sg ix pid)
    (live : IncLive c ms) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    (ok : incOk c pid ms sg ix = true) : IncPost op c ms (runInc c pid ms sg ix).accts := by
  have hMem' : op ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8] := hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem'
  rcases hMem' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨cfg, mint, tokProg, rest, targets, hMs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT, _,
      hFrame⟩ := op0_epoch_inv_spec S live hPos hOp ok
    refine ⟨fun _ h => by simp [incFootprint] at h, fun _ => ⟨cfg, _, hMs, fun k hk hMagic => ?_⟩⟩
    exact hFrame k hk fun hT' => hMagic (hT k hT').1
  · obtain ⟨cfg, target, pool, rest, hMs, _, hRest⟩ := op1_epoch_inv_spec S live hPos hOp ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFrame⟩ := hRest
    refine .of_frame (by decide) fun k hk => hFrame k ?_
    simpa [incWrites, hMs] using hk
  · obtain ⟨cfg, target, pool, chk, receipt, owner, rest, hMs, _, hRest⟩ :=
      op2_epoch_inv_spec S live hPos hOp ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hFrame⟩ := hRest
    refine .of_frame (by decide) fun k hk => ?_
    have h : k ≠ pool.key ∧ k ≠ chk.key := by simpa [incWrites, hMs] using hk
    exact hFrame k h.1 h.2
  · obtain ⟨cfg, pool, chk, owner, mint, destTok, incAuth, tokProg, rest, hMs, hRest⟩ :=
      op3_epoch_inv_spec S live hPos hOp ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFrame⟩ := hRest
    refine .of_frame (by decide) fun k hk => ?_
    have h : k ≠ pool.key ∧ k ≠ chk.key ∧ k ≠ mint.key ∧ k ≠ destTok.key := by
      simpa [incWrites, hMs] using hk
    exact hFrame k h.1 h.2.1 h.2.2.1 h.2.2.2
  · obtain ⟨cfg, prop, applied, target, rest, hMs, hRest⟩ := op4_epoch_inv_spec S live hPos hOp ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFrame⟩ := hRest
    refine .of_frame (by decide) fun k hk => ?_
    have h : k ≠ cfg.key ∧ k ≠ applied.key ∧ k ≠ target.key := by simpa [incWrites, hMs] using hk
    exact hFrame k h.1 h.2.1 h.2.2
  · obtain ⟨payer, record, sysProg, rest, hMs, _, hRest⟩ := op5_epoch_inv_spec S live hPos hOp ok
    refine .of_frame (by decide) fun k hk => ?_
    have h : k ≠ payer.key ∧ k ≠ record.key := by simpa [incWrites, hMs] using hk
    have hOp5 := (op5_allocRecord_proved.2.2.1 c pid payer record sysProg rest sg ix (hMs ▸ S)
      (hMs ▸ live) (by omega) hOp (hMs ▸ ok)).2.2.2.2.2.2 k h.1 h.2
    exact hMs ▸ hOp5
  · obtain ⟨cfg, chk, owner, dest, rest, hMs, hRest⟩ := op6_epoch_inv_spec S live hPos hOp ok
    obtain ⟨_, _, _, _, _, hFrame⟩ := hRest
    refine .of_frame (by decide) fun k hk => ?_
    have h : k ≠ chk.key ∧ k ≠ dest.key := by simpa [incWrites, hMs] using hk
    exact hFrame k h.1 h.2
  · obtain ⟨cfg, prop, applied, dest, rest, hMs, hRest⟩ := op7_epoch_inv_spec S live hPos hOp ok
    obtain ⟨_, _, _, _, _, hFrame⟩ := hRest
    refine .of_frame (by decide) fun k hk => ?_
    have h : k ≠ applied.key ∧ k ≠ dest.key := by simpa [incWrites, hMs] using hk
    exact hFrame k h.1 h.2
  · obtain ⟨cfg, origProp, target, rest, hMs, hRest⟩ := op8_epoch_inv_spec S live hPos hOp ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hFrame⟩ := hRest
    refine .of_frame (by decide) fun k hk => ?_
    have h : k ≠ cfg.key ∧ k ≠ target.key := by simpa [incWrites, hMs] using hk
    exact hFrame k h.1 h.2

/-! ### 2. The Incentives `ProgramContract` -/

/-- The epoch cap state of `cfgKey` holds for some live target and pool lists. -/
def IncBound (pid cfgKey : Pubkey) (epoch : UInt64) (c : Chain) : Prop :=
  ∃ targets pools, EpochCapState c pid cfgKey epoch targets pools

private theorem epochCapState_congr {c c' : Chain} (hA : c'.accts = c.accts) (hS : c'.slot = c.slot)
    {pid cfgKey : Pubkey} {epoch : UInt64} {targets : List Pubkey} {pools : List (Pubkey × Pubkey)}
    (h : EpochCapState c pid cfgKey epoch targets pools) :
    EpochCapState c' pid cfgKey epoch targets pools := by
  unfold EpochCapState cfgOf tgtOf poolOf Chain.acctOrEmpty at h ⊢
  rw [hA, hS]
  exact h

/-- `ProgramContract` of the Incentives module for configuration `cfgKey` and `epoch`. -/
def incContract (pid cfgKey : Pubkey) (epoch : UInt64) : ProgramContract incProgram pid where
  ops := incOps
  handler := incHandler
  route := fun op _ c ms sg ix hB hPos hOp => by
    rw [show incProgram.cpiHandler = defaultCpiHandler from rfl, serializeTxWithCpi_default,
      plainProgram_exec]
    exact dispatch_eq_of_opcode (opcodeInput_of_bounds hB op hPos hOp)
  Adm := fun c ms sg ix => LocalTxSetup c ms sg ix pid ∧ IncLive c ms
  closed := fun c ms sg ix adm h => by
    rw [plainProgram_ok]
    have hBad : ix.size = 0 ∨ 9 ≤ (byteArrayRead ix 0).toNat := h.imp_right fun hNot =>
      Nat.le_of_not_lt fun hlt =>
        hNot (List.mem_map.mpr ⟨_, List.mem_range.mpr hlt, UInt8.ofNat_toNat⟩)
    exact (unknownOpcodeRejects_proved c pid ms sg ix adm.1.bounds hBad).1
  Post := fun op c ms _ _ post => IncPost op c ms post
  step := fun _ hMem c ms sg ix adm hPos hOp ok => by
    rw [plainProgram_ok] at ok
    rw [plainProgram_run]
    exact inc_post hMem adm.1 adm.2 hPos hOp ok
  Inv := IncBound pid cfgKey epoch
  ledgerVC := fun _ _ c ms sg ix ⟨targets, pools, hSt⟩ adm _ _ _ _ => by
    rw [plainProgram_run]
    obtain ⟨targets', pools', hSt', _⟩ :=
      epochCapSumInv_proved.2.2.1 c pid cfgKey epoch targets pools ms sg ix hSt adm.1 adm.2
    exact ⟨targets', pools', hSt'⟩
  Genesis := fun c => ∃ c0 cfg mint tokProg rest sg ix,
    let ms : List TxAccMeta := cfg :: mint :: tokProg :: rest
    pid ≠ systemProgId ∧ LocalTxSetup c0 ms sg ix pid ∧ IncLive c0 ms ∧ 113 ≤ ix.size ∧
    byteArrayRead ix 0 = 0 ∧ incOk c0 pid ms sg ix = true ∧
    (∀ tk, (c0.acctOrEmpty tk).owner = pid →
      (c0.acctOrEmpty tk).data.size = IncentiveTarget.size.toNat →
      (tgtOf c0 tk).magic = INC_TARGET_MAGIC → (tgtOf c0 tk).cfg ≠ cfg.key) ∧
    (∀ pk, (c0.acctOrEmpty pk).owner = pid → (c0.acctOrEmpty pk).data.size = EpochPool.size.toNat →
      (poolOf c0 pk).magic = INC_POOL_MAGIC → (poolOf c0 pk).cfg ≠ cfg.key) ∧
    cfg.key = cfgKey ∧ c = runInc c0 pid ms sg ix
  genesis_inv := fun c ⟨c0, cfg, mint, tokProg, rest, sg, ix, hPid, S, live, hLen, hOp, ok, hT, hP,
      hKey, hc⟩ => by
    obtain ⟨targets, hSt⟩ := epochCapSumInv_proved.1 c0 pid cfg mint tokProg rest sg ix epoch
      hPid S live hLen hOp ok hT hP
    subst hc hKey
    exact ⟨targets, [], hSt⟩
  Env := fun c c' => c'.accts = c.accts ∧ c'.slot = c.slot
  env_inv := fun c c' ⟨targets, pools, hSt⟩ env =>
    ⟨targets, pools, epochCapState_congr env.1 env.2 hSt⟩
  tick_inv := fun c slot ⟨targets, pools, hSt⟩ hGe =>
    ⟨targets, pools, epochCapSumInv_proved.2.1 c pid cfgKey epoch targets pools slot hSt hGe⟩
  footprint := incFootprint
  frameVC := fun op hMem c ms sg ix fp hFp adm hPos hOp ok k hk _ => by
    rw [plainProgram_ok] at ok
    rw [plainProgram_run]
    exact (inc_post hMem adm.1 adm.2 hPos hOp ok).1 fp hFp k hk

/-- **Mint cap**: across every contract trace from a successful `InitIncentives`, the epoch's pools
    have together recorded at most the epoch base mint, itself at most `terminalEpochMint`. -/
theorem inc_cap_trace {pid cfgKey : Pubkey} {epoch : UInt64} {isOffCurve : IsOffCurvePda}
    {isProgPda allowed : Pubkey → Prop} {c0 cN : Chain} {tr : List LivenessEvent}
    (hGen : (incContract pid cfgKey epoch).Genesis c0)
    (h : ReachChain ((incContract pid cfgKey epoch).Step isOffCurve isProgPda allowed) c0 cN tr) :
    ∃ targets pools, EpochCapState cN pid cfgKey epoch targets pools ∧
      let cfg := cfgOf cN cfgKey
      let base := incBaseMint cfg.initEpochMint.toNat cfg.rampStep.toNat
        cfg.terminalEpochMint.toNat epoch.toNat
      (pools.map fun tp => (poolOf cN tp.2).totalMinted.toNat).sum ≤ base ∧
      base ≤ cfg.terminalEpochMint.toNat := by
  obtain ⟨targets, pools, hSt⟩ := (incContract pid cfgKey epoch).trace hGen h
  have hCap := epochCapSumInv_proved.2.2.2 cN pid cfgKey epoch targets pools hSt
  exact ⟨targets, pools, hSt, hCap.2.2.1, hCap.2.1⟩

/-- Cross-user frame: a successful `ClaimEpoch` changes only its pool, checkpoint, mint and
    destination token account. -/
theorem inc_claim_frame {pid cfgKey k : Pubkey} {epoch : UInt64} {c : Chain}
    {cfg pool chk owner mint destTok : TxAccMeta} {rest : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray}
    (adm : (incContract pid cfgKey epoch).Adm c
      (cfg :: pool :: chk :: owner :: mint :: destTok :: rest) sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 3)
    (hk : k ∉ [pool.key, chk.key, mint.key, destTok.key]) (live : (c.acctOrEmpty k).lamports ≠ 0) :
    (incProgram.run c pid (cfg :: pool :: chk :: owner :: mint :: destTok :: rest) sg ix).accts k =
      c.accts k :=
  (incContract pid cfgKey epoch).frame (op := 3) (fp := [pool.key, chk.key, mint.key, destTok.key])
    (show (3 : UInt8) ∈ incOps by decide) rfl adm hPos hOp hk live

/-! ### 3. Liveness: wait for the claim window, then claim -/

/-- Slot at which the claim window of `pool`'s epoch opens. -/
def claimOpen (cfg pool : Pubkey) (c : Chain) : Nat :=
  incClaimOpenSlot (cfgOf c cfg).genesisSlot.toNat (cfgOf c cfg).epochLenSlots.toNat
    (poolOf c pool).epoch.toNat

/-- `floor(epochScore * epochMintCap / totalScore)` of checkpoint `chk` in `pool`. -/
def claimPayout (pool chk : Pubkey) (c : Chain) : Nat :=
  (chkOf c chk).epochScore.toNat * (poolOf c pool).epochMintCap.toNat / (poolOf c pool).totalScore.toNat

/-- Premises of `Op3ClaimEpochForward`, all but the time lock. -/
structure ClaimReady (pid : Pubkey) (cfg pool chk owner mint destTok incAuth tokProg : TxAccMeta)
    (sg : List Pubkey) (c : Chain) : Prop where
  setup : LocalTxSetup c [cfg, pool, chk, owner, mint, destTok, incAuth, tokProg] sg ⟨#[3]⟩ pid
  live : IncLive c [cfg, pool, chk, owner, mint, destTok, incAuth, tokProg]
  writable : ∀ m ∈ [pool, chk, mint, destTok],
    metaIsWritable [cfg, pool, chk, owner, mint, destTok, incAuth, tokProg] m.key = true
  cfgAcct : (c.acctOrEmpty cfg.key).owner = pid ∧ (c.acctOrEmpty cfg.key).data.size = 208 ∧
    (cfgOf c cfg.key).magic = INC_CFG_MAGIC ∧ (cfgOf c cfg.key).mint = mint.key
  poolAcct : (c.acctOrEmpty pool.key).owner = pid ∧ (c.acctOrEmpty pool.key).data.size = 104 ∧
    (poolOf c pool.key).magic = INC_POOL_MAGIC ∧ (poolOf c pool.key).cfg = cfg.key ∧
    (poolOf c pool.key).target = (chkOf c chk.key).target
  chkAcct : (c.acctOrEmpty chk.key).owner = pid ∧ (c.acctOrEmpty chk.key).data.size = 160 ∧
    (chkOf c chk.key).magic = INC_CHK_MAGIC ∧ (chkOf c chk.key).cfg = cfg.key ∧
    (chkOf c chk.key).owner = owner.key ∧
    (chkOf c chk.key).lastEpoch = (poolOf c pool.key).epoch ∧ (chkOf c chk.key).hasClaimed = 0
  signed : owner.key ∈ sg
  token : tokProg.key = splTokenProgId
  noOverflow : (poolOf c pool.key).epoch.toNat * (cfgOf c cfg.key).epochLenSlots.toNat < 2 ^ 64 ∧
    (cfgOf c cfg.key).genesisSlot.toNat +
      (poolOf c pool.key).epoch.toNat * (cfgOf c cfg.key).epochLenSlots.toNat +
      (cfgOf c cfg.key).epochLenSlots.toNat + (cfgOf c cfg.key).epochLenSlots.toNat / 2 < 2 ^ 64
  amounts : 0 < (chkOf c chk.key).epochScore.toNat ∧ 0 < (poolOf c pool.key).totalScore.toNat ∧
    0 < (poolOf c pool.key).epochMintCap.toNat ∧
    (poolOf c pool.key).epochMintCap.toNat ≤ (cfgOf c cfg.key).terminalEpochMint.toNat ∧
    claimPayout pool.key chk.key c < 2 ^ 64 ∧
    (poolOf c pool.key).totalMinted.toNat + claimPayout pool.key chk.key c ≤
      (poolOf c pool.key).epochMintCap.toNat
  mintAcct : (c.acctOrEmpty mint.key).owner = splTokenProgId ∧
    (c.acctOrEmpty mint.key).data.size = 82 ∧ (c.acctOrEmpty mint.key).executable = false ∧
    splMintInit (c.acctOrEmpty mint.key) = 1 ∧ splMintAuthOpt (c.acctOrEmpty mint.key) = 1 ∧
    splMintAuth (c.acctOrEmpty mint.key) = incAuth.key ∧
    (splMintSupply (c.acctOrEmpty mint.key)).toNat + claimPayout pool.key chk.key c < 2 ^ 64
  destAcct : (c.acctOrEmpty destTok.key).owner = splTokenProgId ∧
    (c.acctOrEmpty destTok.key).data.size = 165 ∧ (c.acctOrEmpty destTok.key).executable = false ∧
    byteArrayRead (c.acctOrEmpty destTok.key).data 108 = 1 ∧
    byteArrayReadPubkey (c.acctOrEmpty destTok.key).data 0 = mint.key ∧
    (c.acctOrEmpty destTok.key).splAmount.toNat + claimPayout pool.key chk.key c < 2 ^ 64
  pda : pdaDerive (pda3SeedsBytes TAG_INC_MINT cfg.key (cfgOf c cfg.key).pdaBump) (pubkeyToBytes pid) =
      pubkeyToBytes incAuth.key ∧ Ed25519.isOffCurveBytes (pubkeyToBytes incAuth.key) = true

/-- Exact effect of a claim: the checkpoint is spent and ledger, supply and destination each grow
    by the payout. -/
def Claimed (pool chk mint destTok : Pubkey) (c c' : Chain) : Prop :=
  (chkOf c' chk).hasClaimed = 1 ∧
  (poolOf c' pool).totalMinted.toNat = (poolOf c pool).totalMinted.toNat + claimPayout pool chk c ∧
  (splMintSupply (c'.acctOrEmpty mint)).toNat =
    (splMintSupply (c.acctOrEmpty mint)).toNat + claimPayout pool chk c ∧
  (c'.acctOrEmpty destTok).splAmount.toNat =
    (c.acctOrEmpty destTok).splAmount.toNat + claimPayout pool chk c

/-- From a settled, unclaimed checkpoint: advance the clock to the claim window, then `ClaimEpoch`
    succeeds with the exact payout and the cap state is preserved. -/
theorem inc_wait_claim_liveness (pid cfgKey : Pubkey) (epoch : UInt64)
    (cfg pool chk owner mint destTok incAuth tokProg : TxAccMeta) (sg : List Pubkey)
    {isOffCurve : IsOffCurvePda} {isProgPda allowed : Pubkey → Prop}
    (hSign : ∀ k ∈ sg, allowed k ∧ ¬ isOffCurve k) :
    let Ready := ClaimReady pid cfg pool chk owner mint destTok incAuth tokProg sg
    let K := incContract pid cfgKey epoch
    LivenessStage (K.Step isOffCurve isProgPda allowed)
      (fun c => (Ready c ∧ c.slot.toNat ≤ claimOpen cfg.key pool.key c) ∧ K.Inv c)
      (fun c => True ∧ K.Inv c) (Claimed pool.key chk.key mint.key destTok.key) := by
  intro Ready K
  have target : ∀ c, Ready c →
      (UInt64.ofNat (claimOpen cfg.key pool.key c)).toNat = claimOpen cfg.key pool.key c :=
    fun c r => by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt r.noOverflow.2
  refine K.liveness (P1 := fun c => Ready c ∧ claimOpen cfg.key pool.key c ≤ c.slot.toNat)
    (K.waitStage (fun c => UInt64.ofNat (claimOpen cfg.key pool.key c))
      (fun c h => (target c h.1).symm ▸ h.2) fun c h => ?_)
    (K.txStage (Rel := Claimed pool.key chk.key mint.key destTok.key)
      (fun _ => [cfg, pool, chk, owner, mint, destTok, incAuth, tokProg]) (fun _ => sg)
      (fun _ => ⟨#[3]⟩) fun c h => ?_)
    (fun _ _ _ _ _ _ hWait hClaim => by
      subst hWait
      exact hClaim)
  · have r := h.1
    exact ⟨{ r with setup := ⟨r.setup.sizes, r.setup.count, r.setup.packet, r.setup.keys⟩ },
      Nat.le_of_eq (target c r).symm⟩
  · obtain ⟨r, hOpen⟩ := h
    have hFwd := op3_claimEpochForward_proved c pid cfg pool chk owner mint destTok incAuth tokProg []
      sg ⟨#[3]⟩ r.setup r.live (by decide) rfl r.cfgAcct.1 r.cfgAcct.2.1 r.cfgAcct.2.2.1
      r.poolAcct.1 r.poolAcct.2.1 r.poolAcct.2.2.1 (r.writable pool (by simp)) r.chkAcct.1
      r.chkAcct.2.1 r.chkAcct.2.2.1 (r.writable chk (by simp)) r.signed r.token r.poolAcct.2.2.2.1
      r.poolAcct.2.2.2.2 r.chkAcct.2.2.2.1 r.chkAcct.2.2.2.2.1 r.cfgAcct.2.2.2 r.noOverflow.1
      r.noOverflow.2 hOpen r.chkAcct.2.2.2.2.2.1 r.chkAcct.2.2.2.2.2.2 r.amounts.1 r.amounts.2.1
      r.amounts.2.2.1 r.amounts.2.2.2.1 r.amounts.2.2.2.2.1 r.amounts.2.2.2.2.2
      (r.writable mint (by simp)) (r.writable destTok (by simp)) r.mintAcct.1 r.mintAcct.2.1
      r.mintAcct.2.2.1 r.destAcct.1 r.destAcct.2.1 r.destAcct.2.2.1 r.mintAcct.2.2.2.1
      r.mintAcct.2.2.2.2.1 r.mintAcct.2.2.2.2.2.1 r.destAcct.2.2.2.1 r.destAcct.2.2.2.2.1 r.pda.1
      r.pda.2 r.mintAcct.2.2.2.2.2.2 r.destAcct.2.2.2.2.2
    refine ⟨⟨r.setup, r.live⟩, hSign, ?_, trivial, ?_⟩
    · rw [plainProgram_ok]
      exact hFwd.1
    · rw [plainProgram_run]
      exact ⟨hFwd.2.1, hFwd.2.2.1, hFwd.2.2.2.1, hFwd.2.2.2.2.1⟩

/-! ### 4. Non-vacuity -/

private theorem cOp0_no_account_of_size (tk : Pubkey) (n : Nat) (hn : n = 144 ∨ n = 104)
    (h : (cOp0.acctOrEmpty tk).data.size = n) : False := by
  have hAll : ∀ a ∈ [mkFreshAcct incCfgKey incPid IncentiveConfig.size.toNat, mkSplMintAcct],
      a.data.size ≠ 144 ∧ a.data.size ≠ 104 := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    all_goals decide +kernel
  cases hA : cOp0.accts tk with
  | none =>
    rw [show (cOp0.acctOrEmpty tk).data = ByteArray.empty by simp [Chain.acctOrEmpty, hA]] at h
    rcases hn with rfl | rfl
    all_goals cases h
  | some a =>
    rw [show cOp0.acctOrEmpty tk = a by simp [Chain.acctOrEmpty, hA]] at h
    unfold cOp0 WitnessAuto.mkChain at hA
    have hMem := hAll a (List.mem_of_find?_eq_some (by simpa only using hA))
    rcases hn with rfl | rfl
    · exact hMem.1 h
    · exact hMem.2 h

/-- The state after a concrete successful `InitIncentives` satisfies `Genesis` and `Inv`. -/
theorem inc_genesis_nonempty (epoch : UInt64) :
    let c := runInc cOp0 incPid msOp0 [incCfgKey] ixOp0
    (incContract incPid incCfgKey epoch).Genesis c ∧ (incContract incPid incCfgKey epoch).Inv c := by
  have ok : incOk cOp0 incPid msOp0 [incCfgKey] ixOp0 = true := by decide +kernel
  have gen : (incContract incPid incCfgKey epoch).Genesis
      (runInc cOp0 incPid msOp0 [incCfgKey] ixOp0) :=
    ⟨cOp0, ⟨incCfgKey, true⟩, ⟨incMintKey, false⟩, ⟨splTokenProgId, false⟩, [], [incCfgKey], ixOp0,
      by decide, mk_localTxSetup (by decide +kernel) (by decide) (by decide) (by decide),
      live_of_mkChain _ _ _ (by decide), by decide, rfl, ok,
      fun tk _ h => (cOp0_no_account_of_size tk _ (.inl rfl) h).elim,
      fun pk _ h => (cOp0_no_account_of_size pk _ (.inr rfl) h).elim, rfl, rfl⟩
  exact ⟨gen, (incContract incPid incCfgKey epoch).genesis_inv _ gen⟩

/-- An admissible successful `SubmitReceipt` on the same `incContract`. -/
theorem inc_submit_nonempty (epoch : UInt64) : ∃ c pid cfg rest sg ix,
    let ms : List TxAccMeta := cfg :: rest
    (incContract pid cfg.key epoch).Adm c ms sg ix ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧
      incProgram.ok c pid ms sg ix = true := by
  obtain ⟨c, pid, cfg, target, pool, chk, receipt, owner, _, _, S, _, live, ok, _⟩ := op2_nv_proved
  refine ⟨c, pid, ⟨cfg, false⟩, _, [owner], ⟨#[2, 0]⟩, ⟨S, live⟩, by decide, rfl, ?_⟩
  rw [plainProgram_ok]
  exact ok

/-- An admissible successful `ClaimEpoch` with a positive payout on the same `incContract`. -/
theorem inc_claim_nonempty (epoch : UInt64) : ∃ c pid cfg pool chk rest sg ix,
    let ms : List TxAccMeta := cfg :: pool :: chk :: rest
    (incContract pid cfg.key epoch).Adm c ms sg ix ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 3 ∧
      incProgram.ok c pid ms sg ix = true ∧ 0 < claimPayout pool.key chk.key c := by
  obtain ⟨c, pid, cfg, pool, chk, owner, mint, destTok, incAuth, _, _, _, S, live, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPay, _, _, _, _, ok, _⟩ := op3_claimEpochForward_nv_proved
  refine ⟨c, pid, ⟨cfg, false⟩, ⟨pool, true⟩, ⟨chk, true⟩, _, [owner], ⟨#[3]⟩, ⟨S, live⟩, by decide,
    rfl, ?_, hPay⟩
  rw [plainProgram_ok]
  exact ok

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Audit."

end Percolator.Audit
