import LeanSVM.Verify.CallLamports
import Percolator.HistoryEffect
import Percolator.Reward.Proofs.HistoryVault
import Percolator.Reward.Proofs.ClaimArrivesRule
import Percolator.Reward.Proofs.ClaimArrivesStart
import Percolator.Reward.Proofs.InitRewardWitness

/-!
# Percolator.Reward.Proofs.HistoryWitness

The premises of the money sentences hold together with a running epoch, so they are not empty: from a chain on which
the program owns nothing, the accounts of a reward are made, `InitReward` sets it up, `StartEpoch` claims 500,000 from
Percolator Core, and the epoch ends.

One thing is assumed: the program's addresses do not include Core's vault. It is true unless SHA-256 has a collision,
and no computation can show it.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.HistoryWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History
open Percolator.Core.Abi
open Percolator.Core.Audit.PotPayout (exampleDex)
open Percolator.Reward.Proofs.StartEpoch (wPid wConfig wEpoch wAuthority)
open Percolator.Reward.Proofs.InitReward (wTargetMint wTargetEscrow mintData vaultData)
open Percolator.Reward.Proofs.ClaimArrivesWitness (market cpi claimAccounts)

/-- The accounts that others own: Core, its DEX, market and vault, the quote mint and the reward's two empty token
    accounts. -/
def others : List ChainAcct :=
  [⟨abiVaultPid, Pubkey.zero, 1, ByteArray.empty, true⟩, exampleDex, market,
    ⟨wAuthority, Pubkey.zero, 0, ByteArray.empty, false⟩, abiMintAcct, openVaultAcct,
    mkTokAcct abiWDestKey wAuthority 0, ⟨wTargetMint, splTokenProgId, 1000, mintData, false⟩,
    ⟨wTargetEscrow, splTokenProgId, 1000, vaultData wTargetMint, false⟩]

def blankEpoch : ChainAcct := ⟨wEpoch, wPid, 1000, ⟨⟨List.replicate 112 0⟩⟩, false⟩

def withConfig (data : List UInt8) : Chain :=
  WitnessAuto.mkChain 60 (⟨wConfig, wPid, 1000, ⟨⟨data⟩⟩, false⟩ :: blankEpoch :: others)

def c₀ : Chain := WitnessAuto.mkChain 60 others
def c₁ : Chain := withConfig (List.replicate 408 0)
def c₂ : Chain := withConfig (Audit.InitReward.record 253 6 6 abiVaultPid abiDexKey abiWMktKey abiWMintKey abiWDestKey
  wTargetMint wTargetEscrow splTokenProgId 100 1000 1000000 0)

def dep : Deployment :=
  { progId := wPid, entrypoint := dispatch,
    isOffCurve := fun k => Ed25519.isOffCurveBytes (pubkeyToBytes k) = true,
    isProgPda := fun k => ∃ seeds, DslPdaQuery.pdaMatchesBytes seeds wPid k = true,
    userSigns := fun _ => True, pdaSigns := fun _ => False }

theorem addresses : ProgramAddresses dep := fun seeds _ matched =>
  ⟨⟨seeds, matched⟩, ((DslPdaQuery.pdaMatchesBytes_eq_true_iff ..).mp matched).2, fun h => h⟩

/-! ### The accounts are made -/

private theorem made : AgaveExternalIxStep systemProgId dep.isOffCurve dep.isProgPda dep.userSigns c₀ c₁ := by
  have apart : ∀ a ∈ others, a.key ≠ wConfig ∧ a.key ≠ wEpoch := by decide +kernel
  have kept : ∀ k a, c₀.accts k = some a → c₁.accts k = some a := fun k a was => by
    have found : others.find? (fun a => a.key == k) = some a := was
    have key : a.key = k := c₀.keysConsistent k a was
    have out := apart a (List.mem_of_find?_eq_some found)
    rw [c₁, withConfig, WitnessAuto.mkChain_accts,
      List.find?_cons_of_neg (by simpa only [beq_iff_eq, ← key] using Ne.symm out.1),
      List.find?_cons_of_neg (by simpa only [beq_iff_eq, ← key, blankEpoch] using Ne.symm out.2)]
    exact found
  refine
    { slotMono := Nat.le_refl _
      ownerRule := fun k a was _ => ⟨a.lamports, Nat.le_refl _, kept k a was⟩
      assignZeroInit := fun target k a' _ before now owned i inside => ?_
      splTokenRule := fun is => absurd is (by decide) }
  rw [c₁, withConfig, WitnessAuto.mkChain_accts] at now
  have listed := List.mem_of_find?_eq_some now
  have zeros (n i : Nat) : byteArrayRead ⟨⟨List.replicate n 0⟩⟩ i = 0 := by
    unfold byteArrayRead
    split
    · exact List.getElem_replicate ..
    · rfl
  rcases List.mem_cons.mp listed with rfl | listed
  · exact zeros 408 i
  rcases List.mem_cons.mp listed with rfl | listed
  · exact zeros 112 i
  have was : c₀.accts k = some a' := by
    have key : a'.key = k := by
      have found := List.find?_some now
      rcases List.mem_cons.mp (List.mem_of_find?_eq_some now) with rfl | tail
      · simpa using found
      rcases List.mem_cons.mp tail with rfl | _
      · simpa using found
      · simpa using found
    subst key
    simp only [others, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rfl
  rcases before with none_ | ⟨a, is, other⟩
  · exact absurd (none_.symm.trans was) (by simp)
  obtain rfl : a = a' := Option.some.inj (is.symm.trans was)
  exact absurd owned other

private theorem madeStep : EntryStep dep c₀ (.other systemProgId) c₁ :=
  .other (by change systemProgId ≠ wPid; decide) made rfl

/-! ### `InitReward` -/

private def initMetas : List TxAccMeta :=
  [⟨wConfig, true⟩, ⟨abiVaultPid, false⟩, ⟨abiDexKey, false⟩, ⟨abiWMktKey, false⟩, ⟨wAuthority, false⟩,
    ⟨abiWMintKey, false⟩, ⟨abiWDestKey, false⟩, ⟨wTargetMint, false⟩, ⟨wTargetEscrow, false⟩,
    ⟨splTokenProgId, false⟩]

private noncomputable def init : Audit.InitReward.Call :=
  { c := c₁, pid := wPid, sg := [wConfig], ix := Percolator.Reward.Proofs.InitReward.initIx, metas := initMetas,
    cpi := cpi, linked := [], returns := fun _ _ => none, enough := by decide,
    fits := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, opcode := by decide +kernel,
    policy := Percolator.Reward.Proofs.ClaimArrivesWitness.policy, unlinked := unlinked_nil }

private theorem initReady : Percolator.Reward.Audit.InitReward.Ready init := by
  refine
    { usual := ⟨rfl, by unfold Attempt.Distinct; decide +kernel, by decide +kernel⟩
      funded := fun a listed => ?_
      config := ⟨List.mem_singleton.mpr rfl, by change metaIsWritable initMetas wConfig = true; decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
      dex := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
      market := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
      authority := ⟨253, by unfold CanonicalBump; decide +kernel⟩
      vaults := ⟨by decide +kernel, ?_, ?_⟩
      mints := ?_
      numbers := by unfold Audit.InitReward.LimitsOk; decide +kernel }
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · unfold Audit.InitReward.EmptyVault
    decide +kernel
  · unfold Audit.InitReward.EmptyVault
    decide +kernel
  · unfold Audit.InitReward.IsMint Audit.InitReward.NoFreeze Audit.InitReward.TargetAllowed
    decide +kernel

private theorem initOk : init.ok := Percolator.Reward.Proofs.InitReward.setUpWorks _ initReady

/-- Said of any such call, because the kernel would run the program to compare the one above. -/
private theorem leavesConfig (d : Audit.InitReward.Call) (ok : d.ok) (on : d.c = c₁) (metas : d.metas = initMetas)
    (configKey : d.config.key = wConfig) (known : CanonicalBump d.seeds d.pid d.authority.key 253)
    (bytes : Audit.InitReward.record 253 (Audit.InitReward.decimals d.quoteMint.old)
      (Audit.InitReward.decimals d.targetMint.old) d.core.key d.dex.key d.market.key d.quoteMint.key d.quoteVault.key
      d.targetMint.key d.targetEscrow.key d.token.key d.epochSlots d.minBatch d.rate d.market.before.marketId =
      (c₂.acctOrEmpty wConfig).data.data.toList) : d.committed = c₂ := by
  obtain ⟨bump, canonical, data⟩ := Percolator.Reward.Proofs.InitReward.configRecords _ ok
  obtain ⟨shape, _, _⟩ := Percolator.Reward.Proofs.InitReward.nothingElseChanges _ ok
  obtain rfl : bump = 253 := (Prod.mk.inj (Option.some.inj (canonical.symm.trans known))).2
  change d.committed.acctOrEmpty d.config.key =
    { d.c.acctOrEmpty d.config.key with data := (d.committed.acctOrEmpty d.config.key).data } at shape
  have lives : (d.committed.acctOrEmpty d.config.key).lamports ≠ 0 := by
    rw [shape, on, configKey]
    change (c₁.acctOrEmpty wConfig).lamports ≠ 0
    decide +kernel
  have after : d.config.after = (d.committed.acctOrEmpty d.config.key).data :=
    congrArg (·.data) (Attempt.after_acct ok (.inl lives))
  rw [after, bytes] at data
  rw [ByteArray.ext (Array.toList_inj.mp data), on, configKey] at shape
  rw [configKey] at lives
  refine HistoryKit.committed_accts ok (by rw [on]; rfl) (funext fun k => ?_)
  by_cases is : k = wConfig
  · subst is
    rw [HistoryKit.accts_of lives, shape]
    rfl
  have readonly : metaIsWritable d.metas k = false := by
    simp [metas, metaIsWritable, initMetas, Ne.symm is]
  have same : d.committed.accts k = c₁.accts k := by
    obtain ⟨post, left⟩ := HistoryKit.committed_eq ok
    rw [left, Handler.commitIx_untouched post k readonly, on]
  have skip (data : List UInt8) : (withConfig data).accts k = (blankEpoch :: others).find? (fun a => a.key == k) := by
    rw [withConfig, WitnessAuto.mkChain_accts,
      List.find?_cons_of_neg (by simpa only [beq_iff_eq] using Ne.symm is)]
  rw [same, c₁, c₂, skip, skip]

/-- What `InitReward` leaves is the chain with the record in the config. -/
private theorem initLeaves : init.committed = c₂ :=
  leavesConfig init initOk rfl rfl rfl (by unfold CanonicalBump; decide +kernel) (by decide +kernel)

/-! ### `StartEpoch` -/

private noncomputable def start : Audit.StartEpoch.Call :=
  { c := c₂, pid := wPid, sg := [], ix := ⟨⟨[1]⟩⟩, metas := Percolator.Reward.Proofs.ClaimArrivesWitness.metas,
    cpi := cpi, linked := [pubkeyToBytes abiVaultPid], returns := fun _ _ => none, enough := by decide +kernel,
    fits := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, opcode := by decide +kernel,
    policy := Percolator.Reward.Proofs.ClaimArrivesWitness.policy,
    unlinked := by unfold PinnedUnlinked; decide +kernel }

private theorem claims : start.claim = 500000 := by decide +kernel

private theorem startOk : start.ok := by
  refine Percolator.Reward.Proofs.StartEpoch.works start ?_ (fun _ => ?_) ?_
  · refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_,
      ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
    all_goals
      first
        | decide +kernel
        | (unfold Attempt.Distinct
           decide +kernel)
        | (unfold IsRecord
           decide +kernel)
        | (change metaIsWritable _ _ = true
           decide +kernel)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
        | decide +kernel
        | (change metaIsWritable _ _ = true
           decide +kernel)
  · exact Percolator.Reward.Proofs.ClaimArrivesWitness.accepts_of start rfl (by decide +kernel) claims
      (by decide +kernel) (fun a member => by
        simp only [claimAccounts, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals rfl) (by decide +kernel)

/-! ### The history -/

/-- A successful call of the program is a step, if what the sentences assume about other programs holds for it. -/
private theorem stepOf {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (ok : d.ok) (ours : d.pid = wPid)
    (good : CalleeKeepsTokenRule dep d.cpi ∧
      CoreRuns dep wConfig d.c (.ours d.metas d.sg d.ix d.calls) d.cpi d.linked)
    (signers : ExtendedSignerOk dep.isOffCurve dep.userSigns dep.pdaSigns d.sg) :
    MoneyStep dep wConfig d.c (.ours d.metas d.sg d.ix d.calls) d.committed ∧ d.committed.slot = d.c.slot := by
  obtain ⟨post, ran⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [ran]
  have calls : post.cpiCalls = d.calls := by
    unfold Attempt.calls
    rw [ran]
  have policy := d.policy
  have start : d.start = { serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi with
      linkedCalleeProgs := d.linked, cpiReturnDataHandler := d.returns } := rfl
  rw [start] at ran
  rw [ours] at ran policy
  exact ⟨⟨d.cpi, d.linked, d.returns, post, good, policy, signers, d.fits, d.unlinked, ran, calls, committed⟩,
    by rw [committed]; rfl⟩

private theorem nobody : ∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId := fun k => by
  have each : ∀ a ∈ others, a.owner ≠ wPid := by decide +kernel
  unfold Chain.acctOrEmpty
  cases found : c₀.accts k with
  | none => exact (by decide : (Pubkey.zero : Pubkey) ≠ wPid)
  | some a =>
    rw [c₀, WitnessAuto.mkChain_accts] at found
    exact each a (List.mem_of_find?_eq_some found)

/-- The premises after any `StartEpoch` on this chain. The kernel would run the program for the one below. -/
private theorem afterStart (d : Audit.StartEpoch.Call) (ok : d.ok) (on : d.c = c₂) (ours : d.pid = wPid)
    (configKey : d.config.key = wConfig) (epochKey : d.epoch.key = wEpoch) (pot : d.pot = 500000)
    (ends : (d.c.slot + d.config.before.epochSlots).toNat ≤ 200)
    {es : List TxEntry} (path : HistoryPath (MoneyStep dep wConfig) c₀ es c₂) (before : Began dep c₂)
    (step : MoneyStep dep wConfig c₂ (.ours d.metas d.sg d.ix d.calls) d.committed)
    (slot : d.committed.slot = d.c.slot) :
    ∃ dep c cfg e, Backed dep cfg c ∧ ProgramAddresses dep ∧ IsReward c dep.progId cfg ∧
      OwnAuthority c dep.progId cfg ∧ IsEpochOf c dep.progId cfg e ∧ (epochAt c e).settled = 0 ∧
      (rewardAt c cfg).activeEpochAcc = e ∧ (rewardAt c cfg).activeQuote ≠ 0 ∧
      (epochAt c e).endSlot.toNat ≤ c.slot.toNat := by
  have notSystem : dep.progId ≠ systemProgId := by change wPid ≠ systemProgId; decide
  have notToken : dep.progId ≠ splTokenProgId := by change wPid ≠ splTokenProgId; decide
  have inv := Percolator.Reward.Proofs.History.inv_of_began before
  have blank := Percolator.Reward.Proofs.History.step_blank rfl notSystem (EntryStepWhere.step step) inv
  have config := Percolator.Reward.Proofs.StartEpoch.nothingElseChanges _ ok
  have opened := Percolator.Reward.Proofs.StartEpoch.opensTheNextEpoch _ ok
  have shared := Percolator.Reward.Proofs.StartEpoch.potIsConserved _ ok
  have kept (k : Pubkey) (old : (d.c.acctOrEmpty k).lamports ≠ 0)
      (data : d.after.acctOrEmpty k = { d.c.acctOrEmpty k with data := (d.after.acctOrEmpty k).data }) :
      d.after.acctOrEmpty k = d.committed.acctOrEmpty k :=
    Attempt.after_survivor ok (by rw [data]; exact old)
  have configKept := kept d.config.key (by rw [on, configKey]; decide +kernel) config.2.1.2.1
  have epochKept := kept d.epoch.key (by rw [on, epochKey]; decide +kernel) config.2.2.2.1.2.1
  have rewardNow : rewardAt { d.committed with slot := 200 } wConfig = d.config.after := by
    rw [← configKey]
    exact (congrArg (fun a => Rec.Reward.readBytes a.data) configKept).symm
  have record : epochAt { d.committed with slot := 200 } wEpoch = d.epoch.after := by
    rw [← epochKey]
    exact (congrArg (fun a => Rec.Epoch.readBytes a.data) epochKept).symm
  have reward : IsReward { d.committed with slot := 200 } wPid wConfig := by
    have now : IsRecord (d.after.acctOrEmpty d.config.key) d.pid Rec.Reward.size Rec.Reward.marker := config.2.2.1
    rw [configKept, configKey, ours] at now
    exact now
  have epoch : IsRecord (d.committed.acctOrEmpty wEpoch) wPid Rec.Epoch.size Rec.Epoch.marker := by
    have now : IsRecord (d.after.acctOrEmpty d.epoch.key) d.pid Rec.Epoch.size Rec.Epoch.marker := opened.2
    rw [epochKept, epochKey, ours] at now
    exact now
  have whole : HistoryPath (MoneyStep dep wConfig) c₀ _ { d.committed with slot := 200 } :=
    HistoryKit.append path (.entry step (HistoryKit.waited _ (by rw [slot, on]; decide) (.nil _)))
  refine ⟨dep, { d.committed with slot := 200 }, wConfig, wEpoch,
    ⟨rfl, notSystem, notToken, c₀, _, nobody, whole⟩, addresses, reward, ?_, ⟨epoch, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro g _ isReward _ _
    have is : IsReward { d.committed with slot := 200 } wPid g := isReward
    by_cases owned : (c₂.acctOrEmpty g).owner = wPid
    rotate_left
    · exact absurd ((blank g owned is.2.1).symm.trans is.2.2.2) (by decide)
    have each : ∀ a ∈ (⟨wConfig, wPid, 1000, ByteArray.empty, false⟩ : ChainAcct) :: blankEpoch :: others,
        a.owner = wPid → a.key = wConfig ∨ a.key = wEpoch := by decide +kernel
    have which : g = wConfig ∨ g = wEpoch := by
      by_cases config : g = wConfig
      · exact .inl config
      by_cases isEpoch : g = wEpoch
      · exact .inr isEpoch
      have same : c₂.accts g = c₀.accts g := by
        rw [c₂, c₀, withConfig, WitnessAuto.mkChain_accts, WitnessAuto.mkChain_accts,
          List.find?_cons_of_neg (by simpa only [beq_iff_eq] using Ne.symm config),
          List.find?_cons_of_neg (by simpa only [beq_iff_eq, blankEpoch] using Ne.symm isEpoch)]
      have : (c₂.acctOrEmpty g).owner = (c₀.acctOrEmpty g).owner := by unfold Chain.acctOrEmpty; rw [same]
      exact absurd (this.symm.trans owned) (nobody g)
    rcases which with rfl | rfl
    · rfl
    exact absurd (is.2.2.2.symm.trans epoch.2.2.2) (by decide)
  · rw [record, opened.1]
    exact configKey
  · rw [record, opened.1]
  · rw [rewardNow, config.1]
    exact epochKey
  · intro zero
    have value := shared.1
    rw [← rewardNow, zero, pot] at value
    exact absurd value (by decide)
  · rw [record, opened.1]
    exact ends

theorem premisesTogether
    (vault : ∀ seeds, DslPdaQuery.pdaMatchesBytes seeds wPid abiVaultKey ≠ true) :
    ∃ dep c cfg e, Backed dep cfg c ∧ ProgramAddresses dep ∧ IsReward c dep.progId cfg ∧
      OwnAuthority c dep.progId cfg ∧ IsEpochOf c dep.progId cfg e ∧ (epochAt c e).settled = 0 ∧
      (rewardAt c cfg).activeEpochAcc = e ∧ (rewardAt c cfg).activeQuote ≠ 0 ∧
      (epochAt c e).endSlot.toNat ≤ c.slot.toNat := by
  have rule : CalleeKeepsTokenRule dep cpi :=
    Percolator.Reward.Proofs.ClaimArrivesWitness.keeps_token_rule dep fun cannot => by
      rcases cannot with ⟨-, seeds, matched⟩ | ⟨_, no⟩
      · exact vault seeds matched
      · exact no trivial
  have signers : ExtendedSignerOk dep.isOffCurve dep.userSigns dep.pdaSigns [wConfig] := fun k listed => by
    obtain rfl := List.mem_singleton.mp listed
    exact .inl ⟨trivial, show ¬ Ed25519.isOffCurveBytes (pubkeyToBytes wConfig) = true by decide +kernel⟩
  have blankConfig : ¬ IsReward c₁ wPid wConfig := by
    unfold IsReward IsRecord
    decide +kernel
  have initStep : MoneyStep dep wConfig c₁ (.ours init.metas init.sg init.ix init.calls) c₂ := by
    have step := (stepOf init initOk rfl
      ⟨rule, fun _ _ _ _ _ _ isReward => absurd isReward blankConfig⟩ signers).1
    rwa [initLeaves] at step
  have isReward₂ : (rewardAt c₂ wConfig).percProg = abiVaultPid := by decide +kernel
  obtain ⟨startStep, slot⟩ := stepOf start startOk rfl ⟨rule, fun _ _ _ _ _ _ _ => by
    rw [show (rewardAt start.c wConfig).percProg = abiVaultPid from isReward₂]
    exact Percolator.Reward.Proofs.ClaimArrivesWitness.deployed⟩ fun _ listed => absurd listed List.not_mem_nil
  have made : MoneyStep dep wConfig c₀ (.other systemProgId) c₁ := madeStep
  have before : Began dep c₂ :=
    ⟨rfl, by decide, by decide, c₀, _, nobody, .entry madeStep <| .entry (EntryStepWhere.step initStep) (.nil _)⟩
  exact afterStart start startOk rfl rfl rfl rfl (by decide +kernel) (by decide +kernel)
    (.entry made (.entry initStep (.nil _))) before startStep slot

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.HistoryWitness."

end Percolator.Reward.Proofs.HistoryWitness
