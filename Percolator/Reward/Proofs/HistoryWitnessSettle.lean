import Percolator.Reward.Proofs.HistoryWitnessBid

/-!
# Percolator.Reward.Proofs.HistoryWitnessSettle

The epoch of the witness history is over with 500,000 tokens bid on it: `SettleEpoch` meets the premises of
`NeverStuck`, succeeds, burns the tokens and owes the bidders 250,000.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.HistoryWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History
open Percolator.Core.Abi
open Percolator.Reward.Proofs.StartEpoch (wPid wConfig wEpoch wAuthority)
open Percolator.Reward.Proofs.InitReward (wTargetMint wTargetEscrow)
open Percolator.Reward.Proofs.ClaimArrivesWitness (cpi)

variable [K : Kind]

/-- Where the burned tokens go: the mint takes them, or the incinerator. -/
def bKey : Pubkey := if K.wrapped then Audit.SettleEpoch.incinerator else wTargetMint

/-- The reward once the epoch is settled: the next rate, and this much owed. -/
def cfg₄ (rate : UInt64) (owed : UInt64) : Rec.Reward :=
  { cfg₃ with rate := rate, activeQuote := 0, rollover := 250000, pendingClaims := owed }

/-- The settled epoch. -/
def ep₄ : Rec.Epoch := { ep₃ 500000 with settled := 1, reserved := 0, reserved2 := 0, quotePaid := 250000 }

def settleMetas : List TxAccMeta :=
  [⟨wConfig, true⟩, ⟨wEpoch, true⟩, ⟨wAuthority, false⟩, ⟨wTargetEscrow, true⟩, ⟨bKey, true⟩,
    ⟨splTokenProgId, false⟩]

/-- The premises of `NeverStuck` on a state whose epoch is over, and what the settlement then does. -/
theorem settling (vault : ∀ seeds, DslPdaQuery.pdaMatchesBytes seeds wPid abiVaultKey ≠ true) {c : Chain}
    (state : State c 200 cfg₃ (ep₃ 500000) 500000 500000 500000 0)
    (mint : c.acctOrEmpty tMint = c₂.acctOrEmpty tMint)
    (inc : K.wrapped = true →
      c.acctOrEmpty Audit.SettleEpoch.incinerator = c₂.acctOrEmpty Audit.SettleEpoch.incinerator) :
    ∃ settle : Audit.SettleEpoch.Call, settle.c = c ∧ settle.config.key = wConfig ∧
      IsReward c dep.progId wConfig ∧ OwnAuthority c dep.progId wConfig ∧ IsEpochOf c dep.progId wConfig wEpoch ∧
      (epochAt c wEpoch).settled = 0 ∧ (epochAt c wEpoch).totalBids = 500000 ∧
      (rewardAt c wConfig).activeEpochAcc = wEpoch ∧ (rewardAt c wConfig).activeQuote ≠ 0 ∧
      (epochAt c wEpoch).endSlot.toNat ≤ c.slot.toNat ∧ settle.ok ∧
      settle.pid = wPid ∧ settle.epoch.key = wEpoch ∧ (settle.sol ↔ K.wrapped = true) ∧
      ∃ rate, State settle.committed 200 (cfg₄ rate 250000) ep₄ 500000 0 500000 0 ∧
        ∀ k ∉ [wConfig, wEpoch, wTargetEscrow, bKey],
          settle.committed.acctOrEmpty k = c.acctOrEmpty k := by
  have facts : cfg₃.activeEpochAcc = wEpoch ∧ cfg₃.activeQuote ≠ 0 ∧ cfg₃.targetEscrow = wTargetEscrow ∧
      cfg₃.targetMint = tMint ∧ cfg₃.percProg = abiVaultPid ∧
      cfg₃.pendingClaims = 0 ∧ cfg₃.rollover = 0 ∧ (60 + cfg₀.epochSlots).toNat ≤ 200 ∧
      DslPdaQuery.pdaMatchesBytes [⟨⟨u32ToLeBytes TAG_REW_AUTH⟩⟩, ⟨⟨pubkeyToBytes wConfig⟩⟩,
        ⟨⟨[cfg₃.pdaBump]⟩⟩] wPid wAuthority = true := by
    cases K with | mk w => cases w <;> decide +kernel
  have incNow : K.wrapped = true → (c.acctOrEmpty Audit.SettleEpoch.incinerator).owner ≠ wPid ∧
      (c.acctOrEmpty Audit.SettleEpoch.incinerator).executable = false ∧
      (c.acctOrEmpty Audit.SettleEpoch.incinerator).data.size = 0 ∧
      (c.acctOrEmpty Audit.SettleEpoch.incinerator).lamports.toNat = 0 := fun w => by
    rw [inc w]
    cases K with | mk v => cases v <;> decide +kernel
  have burnOwn : ¬ K.wrapped = true → bKey = tMint := fun w => by
    unfold bKey tMint
    rw [ite_eq_right w, ite_eq_right w]
  have burnSol : K.wrapped = true → bKey = Audit.SettleEpoch.incinerator := fun w => ite_eq_left w
  have size : ∀ m ∈ settleMetas, (c.acctOrEmpty m.key).data.size = (c₂.acctOrEmpty m.key).data.size := by
    intro m listed
    simp only [settleMetas, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inr.inr.inr.inl =>
      change (c.acctOrEmpty bKey).data.size = (c₂.acctOrEmpty bKey).data.size
      by_cases w : K.wrapped = true
      · rw [burnSol w, inc w]
      · rw [burnOwn w, mint]
    all_goals exact state.sized _ (by simp [fixedKeys])
  let settle : Audit.SettleEpoch.Call :=
    { c := c, pid := wPid, sg := [], ix := ⟨⟨[3]⟩⟩, metas := settleMetas, cpi := cpi,
      linked := [pubkeyToBytes abiVaultPid], returns := fun _ _ => none, enough := Nat.le_refl _,
      fits := fits_of size ⟨by kinds, by kinds, by kinds⟩,
      opcode := by kinds, policy := Percolator.Reward.Proofs.ClaimArrivesWitness.policy,
      unlinked := by unfold PinnedUnlinked; kinds }
  have configNow : settle.config.before = cfg₃ := state.config.now
  have epochNow : settle.epoch.before = ep₃ 500000 := state.epoch.now
  have rewardNow : rewardAt c wConfig = cfg₃ := state.config.now
  have recordNow : epochAt c wEpoch = ep₃ 500000 := state.epoch.now
  have paid : settle.paid = 250000 := by
    unfold Audit.SettleEpoch.Call.paid
    rw [epochNow]
    change (500000 : UInt64).toNat * (500000 : UInt64).toNat /
      ((500000 : UInt64).toNat + (500000 : UInt64).toNat) = 250000
    decide
  have reward : IsReward c dep.progId wConfig := state.config.is
  have isEpoch : IsEpochOf c dep.progId wConfig wEpoch := ⟨state.epoch.is, by rw [recordNow]; rfl⟩
  have open_ : (epochAt c wEpoch).settled = 0 := by
    rw [recordNow]
    rfl
  have active : (rewardAt c wConfig).activeEpochAcc = wEpoch := by
    rw [rewardNow]
    exact facts.1
  have quoted : (rewardAt c wConfig).activeQuote ≠ 0 := by
    rw [rewardNow]
    exact facts.2.1
  have over : (epochAt c wEpoch).endSlot.toNat ≤ c.slot.toNat := by
    rw [recordNow, state.time]
    exact facts.2.2.2.2.2.2.2.1
  have mintFacts : (c₂.acctOrEmpty tMint).lamports ≠ 0 ∧ (c₂.acctOrEmpty tMint).executable = false ∧
      (c₂.acctOrEmpty tMint).owner = splTokenProgId ∧ (c₂.acctOrEmpty tMint).data.size = 82 ∧
      byteArrayRead (c₂.acctOrEmpty tMint).data 45 = 1 ∧
      (500000 : UInt64) ≤ (c₂.acctOrEmpty tMint).splSupply := by
    cases K with | mk w => cases w <;> decide +kernel
  have some : settle.epoch.before.totalBids ≠ 0 := by
    rw [epochNow]
    change (500000 : UInt64) ≠ 0
    decide
  have total : settle.epoch.before.totalBids = 500000 := by
    rw [epochNow]
    rfl
  have solIff : settle.sol ↔ K.wrapped = true := by
    unfold Audit.SettleEpoch.Call.sol
    rw [configNow, facts.2.2.2.1]
    cases K with | mk w => cases w <;> decide +kernel
  have escrowLam : (c.acctOrEmpty wTargetEscrow).lamports.toNat = 1000000 + (if K.wrapped then 500000 else 0) :=
    state.escrowLamports
  have escrowPlain : ¬ K.wrapped = true → (c.acctOrEmpty wTargetEscrow).splIsNative = 0 := fun w =>
    state.escrow_.native_.trans (flag_own w)
  have ok : settle.ok := by
    refine Percolator.Reward.Proofs.History.neverStuck dep settle state.backed addresses rfl reward state.alone
      quoted active over rfl ?_ ?_ ?_ ?_ rfl ?_ (fun notSol _ => ?_) (fun _ => ?_) (fun _ => ?_)
    · change (settleMetas.map TxAccMeta.key).Nodup
      cases K with | mk w => cases w <;> decide +kernel
    · change metaIsWritable settleMetas wConfig = true ∧ metaIsWritable settleMetas wEpoch = true ∧
        metaIsWritable settleMetas wTargetEscrow = true
      cases K with | mk w => cases w <;> decide +kernel
    · rw [configNow]
      exact facts.2.2.1.symm
    · change bKey = Audit.SettleEpoch.burnAccount settle.config.before.targetMint
      rw [configNow, facts.2.2.2.1]
      cases K with | mk w => cases w <;> decide +kernel
    · change DslPdaQuery.pdaMatchesBytes [⟨⟨u32ToLeBytes TAG_REW_AUTH⟩⟩, ⟨⟨pubkeyToBytes wConfig⟩⟩,
        ⟨⟨[settle.config.before.pdaBump]⟩⟩] wPid wAuthority = true
      rw [configNow]
      exact facts.2.2.2.2.2.2.2.2
    · have w : ¬ K.wrapped = true := fun w => notSol (solIff.mpr w)
      change (c.acctOrEmpty bKey).lamports ≠ 0
      rw [burnOwn w, mint]
      exact mintFacts.1
    · change metaIsWritable settleMetas bKey = true ∧ (c.acctOrEmpty bKey).executable = false ∧
        (c.acctOrEmpty wTargetEscrow).executable = false
      refine ⟨by cases K with | mk w => cases w <;> decide +kernel, ?_, state.escrow_.plain⟩
      by_cases w : K.wrapped = true
      · rw [burnSol w]
        exact (incNow w).2.1
      · rw [burnOwn w, mint]
        exact mintFacts.2.1
    · have allowedBy : if (c.acctOrEmpty wTargetEscrow).splDelegateOpt = 1 ∧
          (c.acctOrEmpty wTargetEscrow).splDelegate = wAuthority then
            (500000 : UInt64) ≤ (c.acctOrEmpty wTargetEscrow).splDelegatedAmount
          else (c.acctOrEmpty wTargetEscrow).splOwner = wAuthority := by
        rw [state.escrow_.delegate, ite_eq_right (fun h => absurd h.1 (by decide))]
        exact state.escrow_.holder
      have balance : (500000 : UInt64) ≤ (c.acctOrEmpty wTargetEscrow).splAmount := by
        refine UInt64.le_iff_toNat_le.mpr ?_
        rw [state.escrow_.amount_]
        decide
      by_cases w : K.wrapped = true
      · rw [ite_eq_left (solIff.mpr w), total]
        change SplUnwrap.UnwrapReady c wTargetEscrow bKey wAuthority 500000 ∧
          Audit.SettleEpoch.IncineratorInOrder c 500000
        rw [burnSol w]
        rw [ite_eq_left w] at escrowLam
        have empty : (c.acctOrEmpty Audit.SettleEpoch.incinerator).lamports.toNat + (500000 : UInt64).toNat < 2 ^ 64 :=
          by
          rw [(incNow w).2.2.2]
          decide
        refine ⟨?_, (incNow w).2.1, by rw [(incNow w).2.2.1]; decide, empty⟩
        exact
          { source := ⟨state.escrow_.program, state.escrow_.size, rfl⟩,
            initialized := by rw [state.escrow_.init]; decide,
            native := by
              rw [state.escrow_.native_, flag_wrapped w]
              decide,
            allowed := allowedBy, balance := balance,
            lamports := ⟨UInt64.le_iff_toNat_le.mpr (by
              change 500000 ≤ (c.acctOrEmpty wTargetEscrow).lamports.toNat
              omega), empty⟩ }
      · rw [ite_eq_right (fun sol => w (solIff.mp sol)), total]
        change SplBurn.BurnReady c wTargetEscrow bKey wAuthority 500000
        rw [burnOwn w]
        exact
          { source := ⟨state.escrow_.program, state.escrow_.size, state.escrow_.mint_⟩,
            mintAccount := by rw [mint]; exact ⟨mintFacts.2.2.1, mintFacts.2.2.2.1⟩,
            initialized := by rw [mint]; exact ⟨mintFacts.2.2.2.2.1, state.escrow_.init⟩,
            native := escrowPlain w, allowed := allowedBy, balance := balance,
            supply := by rw [mint]; exact mintFacts.2.2.2.2.2 }
  have kept := Percolator.Reward.Proofs.SettleEpoch.nothingElseChanges _ ok
  have closed := Percolator.Reward.Proofs.SettleEpoch.settlesTheEpoch _ ok
  have shared := Percolator.Reward.Proofs.SettleEpoch.potIsShared _ ok
  have owed : settle.config.after.pendingClaims = 250000 := by
    refine UInt64.toNat_inj.mp ?_
    rw [shared.2.1, configNow, facts.2.2.2.2.2.1, paid]
    rfl
  have rolled : settle.config.after.rollover = 250000 := by
    refine UInt64.toNat_inj.mp ?_
    have potNow : (ep₃ 500000).pot = 500000 := by simp only [ep₃]
    have sum := shared.2.2
    rw [configNow, epochNow, potNow, facts.2.2.2.2.2.2.1, paid] at sum
    have zero : (0 : UInt64).toNat = 0 := rfl
    have whole : (500000 : UInt64).toNat = 250000 + 250000 := rfl
    have half : (250000 : UInt64).toNat = 250000 := rfl
    rw [zero, whole, Nat.zero_add] at sum
    rw [half]
    exact Nat.add_right_cancel sum
  have configAfter : settle.config.after = cfg₄ settle.config.after.rate 250000 := by
    refine kept.1.trans ?_
    rw [configNow, owed, rolled]
    rfl
  have epochAfter : settle.epoch.after = ep₄ := by
    rw [closed.1, epochNow, paid]
    rfl
  have configKept := survives settle ok (k := wConfig) kept.2.1.1 kept.2.1.2.1
  have epochKept := survives settle ok (k := wEpoch) closed.2.1.1 closed.2.1.2.1
  have configIs : IsRecord (settle.committed.acctOrEmpty wConfig) wPid Rec.Reward.size Rec.Reward.marker := by
    rw [configKept]
    exact kept.2.2.1
  have epochIs : IsRecord (settle.committed.acctOrEmpty wEpoch) wPid Rec.Epoch.size Rec.Epoch.marker := by
    rw [epochKept]
    exact closed.2.2
  have frame : ∀ k ∉ [wConfig, wEpoch, wTargetEscrow, bKey],
      settle.committed.acctOrEmpty k = c.acctOrEmpty k := by
    intro k out
    refine kept.2.2.2 k ?_
    rw [ite_eq_right some]
    exact out
  -- the escrow after it, and the mint
  have after : Tok (settle.committed.acctOrEmpty wTargetEscrow) tMint wAuthority 0 flag ∧
      (settle.committed.acctOrEmpty wTargetEscrow).lamports.toNat = 1000000 ∧
      (settle.committed.acctOrEmpty tMint).data.size = (c.acctOrEmpty tMint).data.size := by
    have burned := Percolator.Reward.Proofs.SettleEpoch.tokensAreBurned _ ok some
    have alive (l : UInt64) (more : l.toNat = 1000000) : l ≠ 0 := fun zero => by
      rw [zero] at more
      exact absurd more (by decide)
    have left (now : UInt64) (h : now.toNat + 500000 = 500000) : now.toNat = 0 := by omega
    by_cases w : K.wrapped = true
    · rw [ite_eq_left (solIff.mpr w)] at burned
      rw [ite_eq_left w] at escrowLam
      have five : (500000 : UInt64).toNat = 500000 := rfl
      have spent : (settle.committed.acctOrEmpty wTargetEscrow).lamports.toNat + 500000 =
          (c.acctOrEmpty wTargetEscrow).lamports.toNat := by
        have h := burned.spent
        rwa [total, five] at h
      have lam : (settle.committed.acctOrEmpty wTargetEscrow).lamports.toNat = 1000000 := by omega
      refine ⟨Tok.move settle ok state.escrow_ (alive _ lam) (burned.sourceByOwner state.escrow_.delegate) ?_, lam,
        ?_⟩
      · have h : (settle.committed.acctOrEmpty wTargetEscrow).splAmount.toNat + 500000 =
            (c.acctOrEmpty wTargetEscrow).splAmount.toNat := by
          have h := burned.left
          rwa [total, five] at h
        rw [state.escrow_.amount_] at h
        exact Nat.add_right_cancel (m := 500000) (h.trans (Nat.zero_add _).symm)
      · refine congrArg (·.data.size) (kept.2.2.2 _ ?_)
        rw [ite_eq_right some]
        change tMint ∉ [wConfig, wEpoch] ++ [wTargetEscrow, bKey]
        rw [burnSol w, show tMint = Audit.InitReward.wrappedSol from ite_eq_left w]
        decide +kernel
    · rw [ite_eq_right (fun sol => w (solIff.mp sol))] at burned
      change Burned settle.c settle.after bKey wTargetEscrow wAuthority settle.epoch.before.totalBids at burned
      rw [burnOwn w] at burned
      rw [ite_eq_right w] at escrowLam
      have lives (k : Pubkey) (stays : (settle.after.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports)
          (before : (c.acctOrEmpty k).lamports ≠ 0) : settle.committed.acctOrEmpty k = settle.after.acctOrEmpty k :=
        (settle.after_survivor ok (by rw [stays]; exact before)).symm
      have escrowKept := lives wTargetEscrow burned.lamports.1 state.escrow_.lives
      have mintKept := lives tMint burned.lamports.2 (by rw [mint]; exact mintFacts.1)
      have lam : (settle.committed.acctOrEmpty wTargetEscrow).lamports.toNat = 1000000 := by
        rw [escrowKept, burned.lamports.1]
        exact escrowLam
      refine ⟨Tok.move settle ok state.escrow_ (alive _ lam) ?_ ?_, lam, ?_⟩
      · rw [escrowKept]
        exact burned.sourceByOwner state.escrow_.delegate
      · rw [escrowKept]
        have five : (500000 : UInt64).toNat = 500000 := rfl
        have h : (settle.after.acctOrEmpty wTargetEscrow).splAmount.toNat + 500000 =
            (c.acctOrEmpty wTargetEscrow).splAmount.toNat := by
          have h := burned.left
          rwa [total, five] at h
        rw [state.escrow_.amount_] at h
        exact Nat.add_right_cancel (m := 500000) (h.trans (Nat.zero_add _).symm)
      · rw [mintKept]
        exact burned.mintBytes.2.1
  have burnOwner : (c.acctOrEmpty bKey).owner ≠ wPid := by
    by_cases w : K.wrapped = true
    · rw [burnSol w]
      exact (incNow w).1
    · rw [burnOwn w, mint, mintFacts.2.2.1]
      kinds
  obtain ⟨escrowNow, lamportsNow, mintSize⟩ := after
  have mine : ∀ k ∈ [wConfig, wEpoch, wTargetEscrow, bKey],
      k ∈ ourKeys ∨ (c.acctOrEmpty k).owner ≠ wPid := by
    have spl : splTokenProgId ≠ wPid := by kinds
    intro k listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl
    · exact .inl (by simp [ourKeys])
    · exact .inl (by simp [ourKeys])
    · exact .inr (state.escrow_.program ▸ spl)
    · exact .inr burnOwner
  obtain ⟨-, path, time, owns⟩ := advance settle state ok vault rfl rfl rfl
    (fun _ listed => absurd listed List.not_mem_nil) facts.2.2.2.2.1 [wConfig, wEpoch, wTargetEscrow, bKey]
    frame mine
  have others : ∀ k ∈ [splTokenProgId, wBidder, wAuthority, abiWMintKey, abiWDestKey, wSource, wBidderQuote,
      wReceipt, wReceipt2], settle.committed.acctOrEmpty k = c.acctOrEmpty k := by
    intro k listed
    have out : ∀ k ∈ [splTokenProgId, wBidder, wAuthority, abiWMintKey, abiWDestKey, wSource, wBidderQuote,
        wReceipt, wReceipt2], k ∉ [wConfig, wEpoch, wTargetEscrow, bKey] := by
      cases K with | mk v => cases v <;> decide +kernel
    exact frame k (out k listed)
  have vaultNow := state.vault_.same (others abiWDestKey (by simp))
  have sourceNow := state.source_.same (others wSource (by simp))
  have quoteNow := state.quote_.same (others wBidderQuote (by simp))
  refine ⟨settle, rfl, rfl, reward, state.alone, isEpoch, open_, by rw [recordNow]; rfl, active, quoted, over, ok,
    rfl, rfl, solIff,
    settle.config.after.rate, ?_, frame⟩
  exact
    { path := path, time := time, rent := (keeps_rent settle ok).trans state.rent,
      bump := by first | exact state.bump | rfl | kinds,
      sized := sized_of configIs epochIs vaultNow escrowNow sourceNow quoteNow fun k listed => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
        rcases listed with rfl | rfl | rfl | rfl | rfl
        · exact mintSize.trans (state.sized _ (by simp [fixedKeys]))
        all_goals
          rw [others _ (by simp)]
          exact state.sized _ (by simp [fixedKeys])
      owns := owns
      notReward := by
        unfold IsReward
        rw [others wReceipt (by simp), others wReceipt2 (by simp)]
        exact state.notReward
      config := ⟨configIs, by rw [configKept]; exact configAfter⟩
      epoch := ⟨epochIs, by rw [epochKept]; exact epochAfter⟩
      vault_ := vaultNow, escrow_ := escrowNow, source_ := sourceNow, quote_ := quoteNow
      escrowLamports := by rw [lamportsNow, ite_self]
      sourceLamports := by
        rw [others wSource (by simp)]
        exact state.sourceLamports
      kept := fun k listed => by
        have inside : k ∈ [splTokenProgId, wBidder, wAuthority, abiWMintKey, abiWDestKey, wSource, wBidderQuote,
            wReceipt, wReceipt2] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
          rcases listed with rfl | rfl <;> simp
        exact (others k inside).trans (state.kept k listed) }

end Percolator.Reward.Proofs.HistoryWitness
