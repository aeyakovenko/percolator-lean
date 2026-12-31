import Percolator.Reward.Proofs.ClaimArrives
import Percolator.Reward.Proofs.HistoryWitnessState
import Percolator.Reward.Proofs.SubmitBidWorks

/-!
# Percolator.Reward.Proofs.HistoryWitnessBid

The history of `HistoryWitness` with an open epoch of 500,000, and a bid on it: tokens go to the escrow and the bidder's
receipt counts them.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.HistoryWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History
open Percolator.Core.Abi
open Percolator.Reward.Proofs.StartEpoch (wPid wConfig wEpoch wAuthority wClaim)
open Percolator.Reward.Proofs.InitReward (wTargetEscrow)
open Percolator.Reward.Proofs.ClaimArrivesWitness (cpi)

variable [K : Kind]

theorem flag_wrapped (w : K.wrapped = true) : flag = 1 := ite_eq_left w
theorem flag_own (w : ¬ K.wrapped = true) : flag = 0 := ite_eq_right w

/-! ### The open epoch -/

/-- The reward as `InitReward` wrote it. -/
def cfg₀ : Rec.Reward := Rec.Reward.readBytes (c₂.acctOrEmpty wConfig).data

def cfg₃ : Rec.Reward :=
  { cfg₀ with activeEpochAcc := wEpoch, activeEpochId := cfg₀.activeEpochId + 1, activeQuote := 500000 }

/-- The epoch of 500,000, with this many tokens bid. -/
def ep₃ (bids : UInt64) : Rec.Epoch :=
  { cfg := wConfig, settled := 0, reserved := 0, reserved2 := 0, epochId := cfg₀.activeEpochId + 1, pot := 500000,
    virtBids := 500000, totalBids := bids, quotePaid := 0, startSlot := 60, endSlot := 60 + cfg₀.epochSlots }

theorem tok_of (k mint owner : Pubkey) (amount : Nat) (native : UInt32)
    (h : (c₂.acctOrEmpty k).owner = splTokenProgId ∧ (c₂.acctOrEmpty k).data.size = 165 ∧
      (c₂.acctOrEmpty k).lamports ≠ 0 ∧ (c₂.acctOrEmpty k).executable = false ∧ (c₂.acctOrEmpty k).splMint = mint ∧
      (c₂.acctOrEmpty k).splOwner = owner ∧ byteArrayRead (c₂.acctOrEmpty k).data 108 = 1 ∧
      (c₂.acctOrEmpty k).splIsNative = native ∧ (c₂.acctOrEmpty k).splDelegateOpt = 0 ∧
      (c₂.acctOrEmpty k).splAmount.toNat = amount) : Tok (c₂.acctOrEmpty k) mint owner amount native :=
  let ⟨a, b, c, d, e, f, g, i, j, l⟩ := h
  ⟨a, b, c, d, e, f, g, i, j, l⟩

theorem vaultAt₂ : Tok (c₂.acctOrEmpty abiWDestKey) abiWMintKey wAuthority 0 := tok_of _ _ _ _ _ (by kinds)

theorem escrowAt₂ : Tok (c₂.acctOrEmpty wTargetEscrow) tMint wAuthority 0 flag :=
  tok_of _ _ _ _ _ (by kinds)

theorem sourceAt₂ : Tok (c₂.acctOrEmpty wSource) tMint wBidder 1000000 flag := tok_of _ _ _ _ _ (by kinds)

theorem quoteAt₂ : Tok (c₂.acctOrEmpty wBidderQuote) abiWMintKey wBidder 0 := tok_of _ _ _ _ _ (by kinds)

/-- The program's accounts after the setup. -/
theorem ownedByUs₂ (g : Pubkey) (owned : (c₂.acctOrEmpty g).owner = wPid) : g ∈ ourKeys := by
  refine Classical.byContradiction fun out => ?_
  simp only [ourKeys, List.mem_cons, List.not_mem_nil, or_false, not_or] at out
  have same : c₂.accts g = c₀.accts g := by
    rw [c₂, c₀, withConfig, WitnessAuto.mkChain_accts, WitnessAuto.mkChain_accts,
      List.find?_cons_of_neg (by simpa only [beq_iff_eq] using Ne.symm out.1),
      List.find?_cons_of_neg (by simpa only [beq_iff_eq, blankEpoch] using Ne.symm out.2.1),
      List.find?_cons_of_neg (by simpa only [beq_iff_eq, blankReceipt] using Ne.symm out.2.2.1),
      List.find?_cons_of_neg (by simpa only [beq_iff_eq, blankReceipt] using Ne.symm out.2.2.2)]
  have : (c₂.acctOrEmpty g).owner = (c₀.acctOrEmpty g).owner := by
    unfold Chain.acctOrEmpty
    rw [same]
  exact absurd (this.symm.trans owned) (nobody g)

theorem toSetUp (vault : ∀ seeds, DslPdaQuery.pdaMatchesBytes seeds wPid abiVaultKey ≠ true) :
    ∃ es, HistoryPath (MoneyStep dep wConfig wFloor) c₀ es c₂ := by
  have rule : CalleeKeepsTokenRule dep c₁.rent cpi :=
    Percolator.Reward.Proofs.ClaimArrivesWitness.keeps_token_rule dep _ fun cannot => by
      rcases cannot with ⟨-, seeds, matched⟩ | ⟨_, no⟩
      · exact vault seeds matched
      · exact no trivial
  have blankStart : ¬ IsReward c₀ wPid wConfig := by
    unfold IsReward IsRecord
    kinds
  have blankConfig : ¬ IsReward c₁ wPid wConfig := by
    unfold IsReward IsRecord
    kinds
  have initStep : MoneyStep dep wConfig wFloor c₁ (.ours init.metas init.sg init.ix init.calls) c₂ := by
    obtain ⟨post, ran, accepted⟩ := initOk
    have committed : init.committed = commitIx c₁ init.metas init.sg post := by
      unfold Attempt.committed
      rw [init.result_of_run ran accepted]
      rfl
    have calls : post.cpiCalls = init.calls := by
      unfold Attempt.calls
      rw [init.result_of_run ran accepted]
    refine ⟨?_, fun reward => absurd reward blankConfig, fun _ _ => ⟨fun was => absurd was blankConfig, fun _ => by
      change wFloor ≤ (c₂.acctOrEmpty (rewardAt c₂ wConfig).targetEscrow).lamports.toNat
      unfold wFloor
      kinds⟩⟩
    refine ⟨cpi, [], fun _ _ => none, post, rule,
      init.policy, fun k listed => .inl (signs k ?_), init.fits, unlinked_nil, ran, calls,
      initLeaves.symm.trans committed, accepted⟩
    obtain rfl := List.mem_singleton.mp (show k ∈ [wConfig] from listed)
    exact List.mem_cons_self
  exact ⟨_, .entry (show MoneyStep dep wConfig wFloor c₀ (.other systemProgId) c₁ from
      ⟨madeStep, fun reward => absurd reward blankStart, fun reward => absurd reward blankConfig⟩) <|
    .entry initStep (.nil _)⟩

/-- Whom `Collect` leaves alone. -/
theorem collectKeeps (k : Pubkey) (out : k ∉ [abiWMktKey, abiVaultKey, abiWDestKey]) :
    collect.committed.acctOrEmpty k = c₂.acctOrEmpty k := by
  have claimed : collect.claim ≠ 0 := by rw [claims]; decide
  refine Percolator.Reward.Proofs.Collect.nothingElseChanges _ collectOk k ?_
  rw [ite_eq_right claimed]
  exact out

theorem collectPays : Tok (collect.committed.acctOrEmpty abiWDestKey) abiWMintKey wAuthority 500000 := by
  have claimed : collect.claim ≠ 0 := by rw [claims]; decide
  have arrived := Percolator.Reward.Proofs.Collect.claimArrives collect collectOk claimed
    Percolator.Reward.Proofs.ClaimArrivesWitness.deployed
  refine Tok.move collect collectOk vaultAt₂ (fun zero => vaultAt₂.lives
    ((arrived.1.2.2.1 vaultAt₂.native_).symm.trans zero)) arrived.1 (arrived.2.trans ?_)
  kinds

def startMetas : List TxAccMeta :=
  [⟨wConfig, true⟩, ⟨wEpoch, true⟩, ⟨abiWMktKey, false⟩, ⟨wClaim, false⟩, ⟨abiWDestKey, false⟩,
    ⟨splTokenProgId, false⟩]

theorem startFits : AgaveTxBounds collect.committed startMetas [wEpoch] ⟨⟨[1]⟩⟩ := by
  have claimed : collect.claim ≠ 0 := by rw [claims]; decide
  refine fits_of (fun m listed => ?_) (show AgaveTxBounds c₂ startMetas [wEpoch] ⟨⟨[1]⟩⟩ from
    ⟨by kinds, by kinds, by kinds⟩)
  simp only [startMetas, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  · exact congrArg (·.data.size) (collectKeeps wConfig (by kinds))
  · exact congrArg (·.data.size) (collectKeeps wEpoch (by kinds))
  · exact Percolator.Reward.Proofs.Collect.marketSized collect collectOk claimed
      Percolator.Reward.Proofs.ClaimArrivesWitness.deployed
  · exact congrArg (·.data.size) (collectKeeps wClaim (by kinds))
  · exact collectPays.size.trans vaultAt₂.size.symm
  · exact congrArg (·.data.size) (collectKeeps splTokenProgId (by kinds))

noncomputable def start : Audit.StartEpoch.Call :=
  { c := collect.committed, pid := wPid, sg := [wEpoch], ix := ⟨⟨[1]⟩⟩, metas := startMetas,
    cpi := cpi, linked := [pubkeyToBytes abiVaultPid], returns := fun _ _ => none, enough := Nat.le_refl _,
    fits := startFits, opcode := by kinds,
    policy := Percolator.Reward.Proofs.ClaimArrivesWitness.policy,
    unlinked := by unfold PinnedUnlinked; kinds }

/-- What `StartEpoch` finds, and that it succeeds. -/
theorem startOk : start.ok ∧ start.total = 500000 ∧ start.pot = 500000 ∧ start.virtBids = 500000 := by
  have configHeld : start.config.old = c₂.acctOrEmpty wConfig := collectKeeps wConfig (by kinds)
  have epochHeld : start.epoch.old = c₂.acctOrEmpty wEpoch := collectKeeps wEpoch (by kinds)
  have before : start.config.before = cfg₀ := congrArg (fun a : ChainAcct => Rec.Reward.readBytes a.data) configHeld
  have vaultIs : Tok start.quoteVault.old abiWMintKey wAuthority 500000 := collectPays
  have slot : start.c.slot.toNat = 60 := by
    change collect.committed.slot.toNat = 60
    rw [keeps_slot collect collectOk]
    rfl
  have facts : cfg₀.pendingClaims.toNat = 0 ∧ cfg₀.minBatch.toNat = 1000 ∧ cfg₀.rate.toNat = 1000000 ∧
      cfg₀.epochSlots.toNat = 100 ∧ cfg₀.activeEpochId.toNat + 1 < 2 ^ 64 ∧ cfg₀.activeQuote = 0 ∧
      cfg₀.market = abiWMktKey ∧ cfg₀.quoteVault = abiWDestKey := by kinds
  obtain ⟨pending, batch, rate, slots, next, idle, market, vaultKey⟩ := facts
  have total : start.total = 500000 := by
    unfold Audit.StartEpoch.Call.total
    rw [vaultIs.amount_, before, pending]
  have calm : ¬ start.dust := fun dust => by
    have small := dust.2
    rw [total, before, batch] at small
    omega
  have pot : start.pot = 500000 := by
    unfold Audit.StartEpoch.Call.pot
    simp only [before, rate, calm, total, false_or]
    decide
  have virtual : start.virtBids = 500000 := by
    unfold Audit.StartEpoch.Call.virtBids
    rw [ite_eq_right calm, pot, before, rate]
  have allowed : start.Allowed :=
    { count := rfl
      distinct := by unfold Attempt.Distinct; kinds
      writable := ⟨show metaIsWritable startMetas wConfig = true by kinds,
        show metaIsWritable startMetas wEpoch = true by kinds⟩
      signed := List.mem_singleton_self wEpoch
      config := by
        refine ⟨?_, by rw [before]; exact idle⟩
        rw [configHeld]
        change IsRecord (c₂.acctOrEmpty wConfig) wPid Rec.Reward.size Rec.Reward.marker
        unfold IsRecord
        kinds
      blank := by
        rw [epochHeld]
        change IsRecord (c₂.acctOrEmpty wEpoch) wPid Rec.Epoch.size 0
        unfold IsRecord
        kinds
      accounts := by
        rw [before, market, vaultKey]
        exact ⟨rfl, rfl, rfl⟩
      vault := ⟨vaultIs.lives, vaultIs.program, by rw [vaultIs.size]; decide⟩
      authority := ⟨252, by unfold CanonicalBump; kinds⟩
      pot := by
        rw [total, pot, before, pending, batch, rate, vaultIs.amount_]
        exact ⟨Nat.zero_le _, by decide, .inl (by decide), by decide, by decide⟩
      room := by
        rw [slot, before, slots]
        exact ⟨by decide, next⟩ }
  exact ⟨Percolator.Reward.Proofs.StartEpoch.works start allowed, total, pot, virtual⟩

/-- A call of this history that succeeds on a chain reached so far keeps the history and leaves the program no record
    but its own. -/
theorem goOn {c c' : Chain} {e : TxEntry} {keys : List Pubkey}
    (path : ∃ es, HistoryPath (MoneyStep dep wConfig wFloor) c₀ es c)
    (step : MoneyStep dep wConfig wFloor c e c') (rest : ∀ g ∉ keys, c'.acctOrEmpty g = c.acctOrEmpty g)
    (mine : ∀ k ∈ keys, k ∈ ourKeys ∨ (c.acctOrEmpty k).owner ≠ wPid)
    (owns : ∀ g, (c.acctOrEmpty g).owner = wPid → g ∈ ourKeys ∨ byteArrayReadU32 (c.acctOrEmpty g).data 0 = 0) :
    ∀ g, (c'.acctOrEmpty g).owner = wPid → g ∈ ourKeys ∨ byteArrayReadU32 (c'.acctOrEmpty g).data 0 = 0 := by
  obtain ⟨es, path⟩ := path
  have began : Began dep c := ⟨rfl, notSystem, notToken, c₀, es, nobody, forget path⟩
  have blank := Percolator.Reward.Proofs.History.step_blank rfl notSystem (EntryStepWhere.step step.1)
    (Percolator.Reward.Proofs.History.inv_of_began began)
  exact owns_after blank rest mine owns

/-- `Collect` brings Core's 500,000 into the vault and `StartEpoch` opens the epoch with them; the bidder's accounts
    stay. -/
theorem opened (vault : ∀ seeds, DslPdaQuery.pdaMatchesBytes seeds wPid abiVaultKey ≠ true) :
    ∃ c, State c 60 cfg₃ (ep₃ 0) 500000 0 1000000 0 ∧
      ∀ k ∈ [wReceipt, wReceipt2, wBidder, tMint, Audit.SettleEpoch.incinerator],
          c.acctOrEmpty k = c₂.acctOrEmpty k := by
  obtain ⟨startOk, total, pot, virtual⟩ := startOk
  have configHeld : collect.committed.acctOrEmpty wConfig = c₂.acctOrEmpty wConfig := collectKeeps wConfig (by kinds)
  have collectStep := step_of collect collectOk vault rfl rfl rfl (fun k listed => nomatch listed)
    (show IsReward c₂ wPid wConfig by unfold IsReward IsRecord; kinds) (by kinds) rfl rfl
  have setUp := toSetUp vault
  have collectMine : ∀ k ∈ [abiWMktKey, abiVaultKey, abiWDestKey],
      k ∈ ourKeys ∨ (c₂.acctOrEmpty k).owner ≠ wPid := by kinds
  have owns₁ := goOn (keys := [abiWMktKey, abiVaultKey, abiWDestKey]) setUp collectStep
    (fun g out => collectKeeps g out) collectMine (fun g owned => .inl (ownedByUs₂ g owned))
  have path₁ := longer setUp collectStep
  have step := step_of start startOk vault rfl rfl rfl (fun k listed => by
      obtain rfl := List.mem_singleton.mp (show k ∈ [wEpoch] from listed)
      exact List.mem_cons_of_mem _ List.mem_cons_self)
    (show IsReward collect.committed wPid wConfig by
      unfold IsReward
      rw [configHeld]
      unfold IsRecord
      kinds)
    (show (rewardAt collect.committed wConfig).pdaBump = 253 by
      unfold rewardAt
      rw [configHeld]
      kinds)
    (keeps_rent collect collectOk)
    (collectKeeps wAuthority (by kinds))
  have frame := Percolator.Reward.Proofs.StartEpoch.nothingElseChanges _ startOk
  have startKeeps (k : Pubkey) (out : k ∉ [wConfig, wEpoch]) :
      start.committed.acctOrEmpty k = collect.committed.acctOrEmpty k := frame.2.2.2.2.1 k out
  have before : start.config.before = cfg₀ :=
    congrArg (fun a : ChainAcct => Rec.Reward.readBytes a.data) (show start.config.old = c₂.acctOrEmpty wConfig from configHeld)
  have quote : start.config.after.activeQuote = 500000 := UInt64.toNat_inj.mp (by
    rw [(Percolator.Reward.Proofs.StartEpoch.sellsOnlyWhatIsThere _ startOk).1, pot]
    rfl)
  have configNow : start.config.after = cfg₃ := by
    rw [frame.1, quote, before]
    rfl
  have epochNow : start.epoch.after = ep₃ 0 := by
    have slot : start.c.slot = 60 := by
      change collect.committed.slot = 60
      rw [keeps_slot collect collectOk]
      rfl
    rw [(Percolator.Reward.Proofs.StartEpoch.opensTheNextEpoch _ startOk).1, pot, virtual, before, slot]
    rfl
  have configKept := survives start startOk (k := wConfig) frame.2.1.1 frame.2.1.2.1
  have epochKept := survives start startOk (k := wEpoch) frame.2.2.2.1.1 frame.2.2.2.1.2.1
  have configIs : IsRecord (start.committed.acctOrEmpty wConfig) wPid Rec.Reward.size Rec.Reward.marker := by
    rw [configKept]
    exact frame.2.2.1
  have epochIs : IsRecord (start.committed.acctOrEmpty wEpoch) wPid Rec.Epoch.size Rec.Epoch.marker := by
    rw [epochKept]
    exact (Percolator.Reward.Proofs.StartEpoch.opensTheNextEpoch _ startOk).2
  have vaultNow : Tok (start.committed.acctOrEmpty abiWDestKey) abiWMintKey wAuthority 500000 :=
    collectPays.same (startKeeps abiWDestKey (by kinds))
  have others : ∀ k ∈ [tMint, splTokenProgId, wBidder, wAuthority, abiWMintKey, wReceipt, wReceipt2,
      Audit.SettleEpoch.incinerator, wTargetEscrow, wSource, wBidderQuote],
      start.committed.acctOrEmpty k = c₂.acctOrEmpty k := fun k listed => by
    have apart : ∀ k ∈ [tMint, splTokenProgId, wBidder, wAuthority, abiWMintKey, wReceipt, wReceipt2,
        Audit.SettleEpoch.incinerator, wTargetEscrow, wSource, wBidderQuote],
        k ∉ [wConfig, wEpoch] ∧ k ∉ [abiWMktKey, abiVaultKey, abiWDestKey] := by
      kinds
    exact (startKeeps k (apart k listed).1).trans (collectKeeps k (apart k listed).2)
  have escrow := escrowAt₂.same (others wTargetEscrow (by simp))
  have source := sourceAt₂.same (others wSource (by simp))
  have bidderQuote := quoteAt₂.same (others wBidderQuote (by simp))
  have startMine : ∀ k ∈ [wConfig, wEpoch], k ∈ ourKeys ∨ (collect.committed.acctOrEmpty k).owner ≠ wPid :=
    fun k listed => .inl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl <;> simp [ourKeys])
  have owns := goOn (keys := [wConfig, wEpoch]) path₁ step startKeeps startMine owns₁
  have slot : start.committed.slot.toNat = 60 := by
    rw [keeps_slot start startOk]
    change collect.committed.slot.toNat = 60
    rw [keeps_slot collect collectOk]
    rfl
  have blankNotReward : ∀ k ∈ [wReceipt, wReceipt2], ¬ IsRecord (c₂.acctOrEmpty k) wPid Rec.Reward.size
      Rec.Reward.marker := by
    unfold IsRecord
    kinds
  refine ⟨start.committed, ?_, fun k listed => others k ?_⟩
  · exact
      { path := longer path₁ step, time := slot,
        rent := (keeps_rent start startOk).trans (keeps_rent collect collectOk),
        bump := by first | rfl | kinds,
        sized := sized_of configIs epochIs vaultNow escrow source bidderQuote fun k listed => by
          refine congrArg (·.data.size) (others k ?_)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
          rcases listed with rfl | rfl | rfl | rfl | rfl <;> simp
        owns := owns
        notReward := ⟨fun is => by
            have := is
            unfold IsReward at this
            rw [others wReceipt (by simp)] at this
            exact blankNotReward _ (by simp) this,
          fun is => by
            have := is
            unfold IsReward at this
            rw [others wReceipt2 (by simp)] at this
            exact blankNotReward _ (by simp) this⟩
        config := ⟨configIs, by rw [configKept]; exact configNow⟩
        epoch := ⟨epochIs, by rw [epochKept]; exact epochNow⟩
        vault_ := vaultNow, escrow_ := escrow, source_ := source, quote_ := bidderQuote
        escrowLamports := by
          rw [others wTargetEscrow (by simp)]
          cases K with | mk w => cases w <;> decide +kernel
        sourceLamports := by
          rw [others wSource (by simp)]
          cases K with | mk w => cases w <;> decide +kernel
        kept := fun k listed => others k (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
          rcases listed with rfl | rfl <;> simp) }
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
    rcases listed with rfl | rfl | rfl | rfl | rfl <;> simp

/-! ### A bid -/

def bidMetas (r : Pubkey) : List TxAccMeta :=
  [⟨wConfig, false⟩, ⟨wEpoch, true⟩, ⟨r, true⟩, ⟨wBidder, false⟩, ⟨wSource, true⟩, ⟨wTargetEscrow, true⟩,
    ⟨splTokenProgId, false⟩]

def bidIx (a : UInt64) : ByteArray := ⟨⟨[2] ++ u64ToLeBytes a⟩⟩

/-- What a computation says about the instruction that bids `a` with the receipt `r`. -/
structure BidShape (r : Pubkey) (a : UInt64) : Prop where
  receipt : r = wReceipt ∨ r = wReceipt2
  nodup : ((bidMetas r).map TxAccMeta.key).Nodup
  writable : metaIsWritable (bidMetas r) wEpoch = true ∧ metaIsWritable (bidMetas r) r = true ∧
    metaIsWritable (bidMetas r) wTargetEscrow = true ∧ metaIsWritable (bidMetas r) wSource = true
  fits : AgaveTxBounds c₂ (bidMetas r) [wBidder, r] (bidIx a)
  opcode : 0 < (bidIx a).size ∧ byteArrayRead (bidIx a) 0 = 2
  sent : 9 ≤ (bidIx a).size ∧ byteArrayReadU64 (bidIx a) 1 = a

/-- A bid on a blank receipt: the tokens go to the escrow, and the receipt and the epoch count them. -/
theorem bidding (vault : ∀ seeds, DslPdaQuery.pdaMatchesBytes seeds wPid abiVaultKey ≠ true) {c : Chain}
    {r : Pubkey} {a : UInt64} {t e s : Nat} (state : State c 60 cfg₃ (ep₃ (UInt64.ofNat t)) 500000 e s 0)
    (shape : BidShape r a) (fresh : c.acctOrEmpty r = c₂.acctOrEmpty r)
    (bidder : c.acctOrEmpty wBidder = c₂.acctOrEmpty wBidder)
    (some : 0 < a.toNat) (held : a.toNat ≤ s) (small : t ≤ 500000 ∧ e ≤ 500000 ∧ s ≤ 1000000) :
    ∃ c', State c' 60 cfg₃ (ep₃ (UInt64.ofNat (t + a.toNat))) 500000 (e + a.toNat) (s - a.toNat) 0 ∧
      Holds c' r Rec.Bid.size Rec.Bid.marker Rec.Bid.readBytes
        { cfg := wConfig, epochAcc := wEpoch, bidder := wBidder, epochId := cfg₀.activeEpochId + 1, amount := a } ∧
      (c'.acctOrEmpty r).lamports = (c₂.acctOrEmpty r).lamports ∧
      ∀ k ∉ [wEpoch, r, wSource, wTargetEscrow], c'.acctOrEmpty k = c.acctOrEmpty k := by
  have which := shape.receipt
  have apart : r ∉ [wConfig, wEpoch, wSource, wTargetEscrow, wBidder, tMint, splTokenProgId, wAuthority,
      abiWMintKey, abiWDestKey, wBidderQuote] ∧ r ∈ ourKeys := by
    rcases which with rfl | rfl <;> kinds
  have size : ∀ m ∈ bidMetas r, (c.acctOrEmpty m.key).data.size = (c₂.acctOrEmpty m.key).data.size := by
    intro m listed
    simp only [bidMetas, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact congrArg (·.data.size) fresh
      | exact state.sized _ (by simp [fixedKeys])
  let bid : Audit.SubmitBid.Call :=
    { c := c, pid := wPid, sg := [wBidder, r], ix := bidIx a, metas := bidMetas r, cpi := cpi,
      linked := [pubkeyToBytes abiVaultPid], returns := fun _ _ => none, enough := Nat.le_refl _,
      fits := fits_of size shape.fits, opcode := shape.opcode,
      policy := Percolator.Reward.Proofs.ClaimArrivesWitness.policy,
      unlinked := by unfold PinnedUnlinked; kinds }
  have configNow : bid.config.before = cfg₃ := state.config.now
  have epochNow : bid.epoch.before = ep₃ (UInt64.ofNat t) := state.epoch.now
  have amount : bid.amount = a.toNat := congrArg UInt64.toNat shape.sent.2
  have totalNow : (UInt64.ofNat t).toNat = t := UInt64.toNat_ofNat_of_lt' (by
    change t < 2 ^ 64
    omega)
  have blank : bid.blank := by
    change byteArrayReadU32 (c.acctOrEmpty r).data 0 = 0
    rw [fresh]
    rcases which with rfl | rfl <;> kinds
  have before : bid.bidSoFar = 0 := ite_eq_left blank
  have blankRecord : IsRecord (c₂.acctOrEmpty r) wPid Rec.Bid.size 0 ∧ (c₂.acctOrEmpty r).lamports ≠ 0 := by
    unfold IsRecord
    rcases which with rfl | rfl <;> kinds
  have facts : cfg₃.activeEpochAcc = wEpoch ∧ 0 < cfg₃.activeQuote.toNat ∧ cfg₃.targetEscrow = wTargetEscrow ∧
      cfg₃.targetMint = tMint ∧
      cfg₃.percProg = abiVaultPid ∧ 60 < (60 + cfg₀.epochSlots).toNat := by kinds
  have ok : bid.ok := by
    refine Percolator.Reward.Proofs.SubmitBid.works bid ?_ ⟨shape.writable.2.2.2, ?_⟩ ?_
    · constructor
      case distinct => exact shape.nodup
      case signed =>
        change wBidder ∈ [wBidder, r]
        exact List.mem_cons_self
      case writable => exact ⟨shape.writable.1, shape.writable.2.1, shape.writable.2.2.1⟩
      case data => exact ⟨shape.sent.1, amount ▸ some⟩
      case config =>
        refine ⟨state.config.is, ?_, ?_⟩
        · rw [configNow]
          exact facts.2.1
        · rw [configNow]
          exact facts.1
      case epoch =>
        refine ⟨state.epoch.is, ?_, ?_, ?_⟩
        · rw [epochNow]
          rfl
        · rw [epochNow]
          rfl
        · rw [epochNow]
          change c.slot.toNat < (60 + cfg₀.epochSlots).toNat
          rw [state.time]
          exact facts.2.2.2.2.2
      case accounts =>
        rw [configNow]
        exact ⟨facts.2.2.1.symm, rfl⟩
      case escrow =>
        exact ⟨state.escrow_.lives, state.escrow_.program, Nat.le_of_eq state.escrow_.size.symm⟩
      case receipt =>
        refine Or.inl ⟨?_, ?_⟩
        · change IsRecord (c.acctOrEmpty r) wPid Rec.Bid.size 0
          rw [fresh]
          exact blankRecord.1
        · change r ∈ [wBidder, r]
          exact List.mem_cons_of_mem _ List.mem_cons_self
      case room =>
        rw [epochNow, amount, before]
        change (UInt64.ofNat t).toNat + a.toNat + 500000 < 2 ^ 64 ∧ 0 + a.toNat < 2 ^ 64
        rw [totalNow]
        omega
      all_goals
        first
          | rfl
          | kinds
    · change (c.acctOrEmpty wBidder).data.size ≤ _
      rw [bidder]
      kinds
    · have escrowKey : bid.escrow.key = wTargetEscrow := rfl
      have sent : bid.sent = a := shape.sent.2
      refine ⟨?_, state.source_.plain, state.escrow_.plain⟩
      change SplTransfer.TransferReady c wSource bid.escrow.key wBidder bid.sent
      rw [escrowKey, sent]
      have sourceMint : (c.acctOrEmpty wSource).splMint = tMint := state.source_.mint_
      exact
        { source := ⟨state.source_.program, state.source_.size, rfl⟩,
          destination := ⟨state.escrow_.program, state.escrow_.size, state.escrow_.mint_.trans sourceMint.symm⟩,
          initialized := ⟨state.source_.init, state.escrow_.init⟩,
          native := by rw [state.source_.native_, state.escrow_.native_],
          allowed := by
            rw [ite_eq_right fun both => absurd (state.source_.delegate.symm.trans both.1) (by decide)]
            exact state.source_.holder,
          balance := UInt64.le_iff_toNat_le.mpr (by
            change _ ≤ (c.acctOrEmpty wSource).splAmount.toNat
            rw [state.source_.amount_]
            exact held),
          room := by rw [state.escrow_.amount_]; omega,
          lamports := fun native => by
            have w : K.wrapped = true := Classical.byContradiction fun w =>
              native (state.source_.native_.trans (flag_own w))
            have src := state.sourceLamports
            have dst := state.escrowLamports
            rw [ite_eq_left w] at src dst
            refine ⟨UInt64.le_iff_toNat_le.mpr ?_, ?_⟩
            · change _ ≤ (c.acctOrEmpty wSource).lamports.toNat
              omega
            · change (c.acctOrEmpty wTargetEscrow).lamports.toNat + a.toNat < 2 ^ 64
              omega }
  have counted := Percolator.Reward.Proofs.SubmitBid.countsTheBid _ ok
  have frame : ∀ k ∉ [wEpoch, r, wSource, wTargetEscrow], bid.committed.acctOrEmpty k = c.acctOrEmpty k :=
    Percolator.Reward.Proofs.SubmitBid.nothingElseChanges _ ok
  have moved : Transferred c bid.committed tMint wSource wTargetEscrow wBidder a := by
    have this : Transferred c bid.committed (c.acctOrEmpty wTargetEscrow).splMint wSource wTargetEscrow wBidder
        (byteArrayReadU64 (bidIx a) 1) := Percolator.Reward.Proofs.SubmitBid.tokensArrive _ ok
    rwa [shape.sent.2, state.escrow_.mint_] at this
  have lamportsNow :
      (bid.committed.acctOrEmpty wSource).lamports.toNat = 1000 + (if K.wrapped then s - a.toNat else 0) ∧
      (bid.committed.acctOrEmpty wTargetEscrow).lamports.toNat = 1000000 + (if K.wrapped then e + a.toNat else 0) := by
    have src := state.sourceLamports
    have dst := state.escrowLamports
    by_cases w : K.wrapped = true
    · rw [ite_eq_left w] at src dst ⊢
      rw [ite_eq_left w]
      have both := moved.wrapped (by
        rw [state.source_.native_, flag_wrapped w]
        decide)
      omega
    · rw [ite_eq_right w] at src dst ⊢
      rw [ite_eq_right w]
      have plain : (c.acctOrEmpty wSource).splIsNative = 0 := state.source_.native_.trans (flag_own w)
      rw [(moved.sourceByOwner state.source_.delegate).2.2.1 plain, moved.unwrapped plain]
      exact ⟨src, dst⟩
  have alive (l : UInt64) (more : 1000 ≤ l.toNat) : l ≠ 0 := fun zero => by
    rw [zero] at more
    exact absurd more (by decide)
  have sourceNow : Tok (bid.committed.acctOrEmpty wSource) tMint wBidder (s - a.toNat) flag := by
    refine Tok.move bid ok state.source_ (alive _ (by have := lamportsNow.1; omega))
      (moved.sourceByOwner state.source_.delegate) ?_
    have left : (bid.committed.acctOrEmpty wSource).splAmount.toNat + a.toNat = s := by
      rw [moved.left]
      exact state.source_.amount_
    omega
  have escrowNow : Tok (bid.committed.acctOrEmpty wTargetEscrow) tMint wAuthority (e + a.toNat) flag :=
    Tok.move bid ok state.escrow_ (alive _ (by have := lamportsNow.2; omega)) moved.destinationBytes (by
      rw [moved.arrived, state.escrow_.amount_])
  have receiptKept := survives bid ok (k := r) counted.2.1.1 counted.2.1.2.1
  have epochKept := survives bid ok (k := wEpoch) counted.2.2.2.2.1.1 counted.2.2.2.2.1.2.1
  have receiptIs : IsRecord (bid.committed.acctOrEmpty r) wPid Rec.Bid.size Rec.Bid.marker := by
    rw [receiptKept]
    exact counted.2.2.1
  have epochIs : IsRecord (bid.committed.acctOrEmpty wEpoch) wPid Rec.Epoch.size Rec.Epoch.marker := by
    rw [epochKept]
    exact counted.2.2.2.2.2
  have epochAfter : bid.epoch.after = ep₃ (UInt64.ofNat (t + a.toNat)) := by
    rw [counted.2.2.2.1, epochNow, amount]
    change { ep₃ (UInt64.ofNat t) with totalBids := UInt64.ofNat ((UInt64.ofNat t).toNat + a.toNat) } = _
    rw [totalNow]
    rfl
  have receiptAfter : bid.receipt.after =
      { cfg := wConfig, epochAcc := wEpoch, bidder := wBidder, epochId := cfg₀.activeEpochId + 1, amount := a } := by
    rw [counted.1, epochNow, before, amount, Nat.zero_add, UInt64.ofNat_toNat]
    rfl
  have mine : ∀ k ∈ [wEpoch, r, wSource, wTargetEscrow], k ∈ ourKeys ∨ (c.acctOrEmpty k).owner ≠ wPid := by
    have spl : splTokenProgId ≠ wPid := by kinds
    intro k listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl
    · exact .inl (by simp [ourKeys])
    · exact .inl apart.2
    · exact .inr (state.source_.program ▸ spl)
    · exact .inr (state.escrow_.program ▸ spl)
  obtain ⟨-, path, time, owns⟩ := advance bid state ok vault rfl rfl rfl (fun k listed => by
      change k ∈ [wBidder, r] at listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
      rcases listed with rfl | rfl
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr which)))
    [wEpoch, r, wSource, wTargetEscrow] frame mine
  have still (k : Pubkey) (out : k ∉ [wEpoch, wSource, wTargetEscrow]) (other : k ≠ r) :
      bid.committed.acctOrEmpty k = c.acctOrEmpty k := by
    refine frame k ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out ⊢
    exact ⟨out.1, other, out.2.1, out.2.2⟩
  have notR : ∀ k ∈ [wConfig, tMint, splTokenProgId, wBidder, wAuthority, abiWMintKey, abiWDestKey,
      wBidderQuote], k ≠ r := by
    intro k listed same
    refine apart.1 (same ▸ ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have others : ∀ k ∈ [wConfig, tMint, splTokenProgId, wBidder, wAuthority, abiWMintKey, abiWDestKey,
      wBidderQuote], bid.committed.acctOrEmpty k = c.acctOrEmpty k := by
    intro k listed
    have out : ∀ k ∈ [wConfig, tMint, splTokenProgId, wBidder, wAuthority, abiWMintKey, abiWDestKey,
        wBidderQuote], k ∉ [wEpoch, wSource, wTargetEscrow] := by kinds
    exact still k (out k listed) (notR k listed)
  have configIs : IsRecord (bid.committed.acctOrEmpty wConfig) wPid Rec.Reward.size Rec.Reward.marker := by
    rw [others wConfig (by simp)]
    exact state.config.is
  have vaultNow := state.vault_.same (others abiWDestKey (by simp))
  have quoteNow := state.quote_.same (others wBidderQuote (by simp))
  have receiptNot : ¬ IsReward bid.committed wPid r := fun is =>
    absurd (receiptIs.2.2.2.symm.trans is.2.2.2) (by decide)
  have otherNot (k : Pubkey) (ourReceipt : k = wReceipt ∨ k = wReceipt2) (was : ¬ IsReward c wPid k) :
      ¬ IsReward bid.committed wPid k := by
    by_cases is : k = r
    · exact is ▸ receiptNot
    have out : k ∉ [wEpoch, wSource, wTargetEscrow] := by
      rcases ourReceipt with rfl | rfl <;> kinds
    unfold IsReward at was ⊢
    rw [still k out is]
    exact was
  refine ⟨bid.committed, ?_, ⟨receiptIs, by rw [receiptKept]; exact receiptAfter⟩, ?_, frame⟩
  · exact
      { path := path, time := time, rent := (keeps_rent bid ok).trans state.rent,
        bump := by first | exact state.bump | rfl | kinds,
        sized := sized_of configIs epochIs vaultNow escrowNow sourceNow quoteNow fun k listed => by
          have inside : k ∈ [wConfig, tMint, splTokenProgId, wBidder, wAuthority, abiWMintKey, abiWDestKey,
              wBidderQuote] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
            rcases listed with rfl | rfl | rfl | rfl | rfl <;> simp
          rw [others k inside]
          refine state.sized k ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
          rcases listed with rfl | rfl | rfl | rfl | rfl <;> simp [fixedKeys]
        owns := owns
        notReward := ⟨otherNot _ (.inl rfl) state.notReward.1, otherNot _ (.inr rfl) state.notReward.2⟩
        config := ⟨configIs, by rw [others wConfig (by simp)]; exact state.config.now⟩
        epoch := ⟨epochIs, by rw [epochKept]; exact epochAfter⟩
        vault_ := vaultNow, escrow_ := escrowNow, source_ := sourceNow, quote_ := quoteNow
        escrowLamports := lamportsNow.2
        sourceLamports := lamportsNow.1
        kept := fun k listed => by
          have inside : k ∈ [wConfig, tMint, splTokenProgId, wBidder, wAuthority, abiWMintKey, abiWDestKey,
              wBidderQuote] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
            rcases listed with rfl | rfl <;> simp
          exact (others k inside).trans (state.kept k listed) }
  · have data : bid.after.acctOrEmpty r = { c.acctOrEmpty r with data := (bid.after.acctOrEmpty r).data } :=
      counted.2.1.2.1
    rw [receiptKept, data, fresh]

end Percolator.Reward.Proofs.HistoryWitness
