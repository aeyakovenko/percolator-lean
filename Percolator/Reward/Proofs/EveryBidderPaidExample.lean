import Percolator.Reward.Proofs.EveryBidderPaid
import Percolator.Reward.Proofs.HistoryWitnessClaim

/-! # Everybody who bid is paid: the premises are met

On the history of `HistoryWitness`, after the epoch is over and before anybody settles it, all premises of
`EveryBidderIsPaid` hold, for two receipts with shares of 150,000 and 100,000. Both are of one bidder.
Assumed, as there: Core's vault is not one of the reward program's addresses. -/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.HistoryWitness
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History
open Percolator.Core.Abi
open Percolator.Reward.Proofs.StartEpoch (wPid wConfig wEpoch wAuthority)
open Percolator.Reward.Proofs.InitReward (wTargetMint wTargetEscrow)
open Percolator.Reward.Audit.EveryBidderPaid

def both : Bidders := [(wReceipt, wBidderQuote), (wReceipt2, wBidderQuote)]
def bidOf (a : UInt64) : Rec.Bid :=
  { cfg := wConfig, epochAcc := wEpoch, bidder := wBidder, epochId := cfg₀.activeEpochId + 1, amount := a }

/-- All that `EveryBidderIsPaid` asks. -/
def AllPremises (c : Chain) : Prop :=
  Backed dep wConfig c ∧ ProgramAddresses dep ∧ IsReward c dep.progId wConfig ∧ OwnAuthority c dep.progId wConfig ∧
  IsAuthority c dep.progId wConfig wAuthority ∧ QuoteInOrder c wConfig ∧ BidsInOrder c wConfig wAuthority ∧
  InOrder c wConfig wAuthority both ∧ (∀ b ∈ both, OpenBid c dep.progId wConfig b.1) ∧
  (rewardAt c wConfig).activeQuote ≠ 0 ∧
  (epochAt c (rewardAt c wConfig).activeEpochAcc).endSlot.toNat ≤ c.slot.toNat

theorem met {c : Chain} {s : Nat} (state : State c 200 cfg₃ (ep₃ 500000) 500000 500000 s 0)
    (one : Holds c wReceipt Rec.Bid.size Rec.Bid.marker Rec.Bid.readBytes (bidOf 300000))
    (two : Holds c wReceipt2 Rec.Bid.size Rec.Bid.marker Rec.Bid.readBytes (bidOf 200000))
    (rent₁ : lamports c wReceipt = 1000) (rent₂ : lamports c wReceipt2 = 1000)
    (same : ∀ k ∈ [wBidder, wTargetMint], c.acctOrEmpty k = c₂.acctOrEmpty k) :
    AllPremises c ∧ (epochAt c wEpoch).settled = 0 ∧ share c wReceipt = 150000 ∧ share c wReceipt2 = 100000 := by
  have cfg : rewardAt c wConfig = cfg₃ := state.config.now
  have ep : epochAt c wEpoch = ep₃ 500000 := state.epoch.now
  have b₁ : bidAt c wReceipt = bidOf 300000 := one.now
  have b₂ : bidAt c wReceipt2 = bidOf 200000 := two.now
  have facts : cfg₃.activeEpochAcc = wEpoch ∧ cfg₃.activeQuote ≠ 0 ∧ cfg₃.targetEscrow = wTargetEscrow ∧
      cfg₃.targetMint = wTargetMint ∧ cfg₃.quoteVault = abiWDestKey ∧ cfg₃.quoteMint = abiWMintKey ∧
      cfg₃.quoteDecimals = 6 ∧ (60 + cfg₀.epochSlots).toNat ≤ 200 ∧
      DslPdaQuery.pdaMatchesBytes [⟨⟨u32ToLeBytes TAG_REW_AUTH⟩⟩, ⟨⟨pubkeyToBytes wConfig⟩⟩,
        ⟨⟨[cfg₃.pdaBump]⟩⟩] wPid wAuthority = true := by decide +kernel
  obtain ⟨fEpoch, fQuote, fEscrow, fTarget, fVault, fMint, fDec, fOver, fAuth⟩ := facts
  have s₁ : share c wReceipt = 150000 := by
    unfold share
    simp only [b₁, bidOf, ep]
    decide
  have s₂ : share c wReceipt2 = 100000 := by
    unfold share
    simp only [b₂, bidOf, ep]
    decide
  have p₁ : bidder c wReceipt = wBidder := by unfold bidder; rw [b₁]; rfl
  have p₂ : bidder c wReceipt2 = wBidder := by unfold bidder; rw [b₂]; rfl
  have mintNow : c.acctOrEmpty abiWMintKey = c₂.acctOrEmpty abiWMintKey := state.kept _ (by simp)
  have authNow : c.acctOrEmpty wAuthority = c₂.acctOrEmpty wAuthority := state.kept _ (by simp)
  have spare : ∀ k ∈ [wReceipt, wReceipt2], k ≠ wBidder := by decide +kernel
  have paid : paidTo c both wBidderQuote = 250000 := by
    unfold paidTo both
    simp [s₁, s₂]
  have quoteTokens : tokens c wBidderQuote = 0 := state.quote_.amount_
  have rich : lamports c wBidder = 1000 := by
    unfold lamports
    rw [same _ (by simp)]
    decide +kernel
  have rents : rentOf c both wBidder = 2000 := by
    unfold rentOf both
    simp [p₁, p₂, rent₁, rent₂]
  have each : ∀ {q : Pubkey × Pubkey → Prop}, q (wReceipt, wBidderQuote) → q (wReceipt2, wBidderQuote) →
      ∀ b ∈ both, q b := by
    intro q a b x m
    simp only [both, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact a
    · exact b
  have receive : CanReceive c wConfig wBidderQuote := by
    refine ⟨⟨⟨state.quote_.program, state.quote_.size, state.quote_.init⟩, ?_, state.quote_.native⟩,
      ⟨state.quote_.lives, state.quote_.plain⟩, ?_⟩
    · rw [cfg, fMint]
      exact state.quote_.mint_
    · rw [cfg, fEscrow]
      decide +kernel
  have isEpoch : IsEpochOf c dep.progId wConfig wEpoch := ⟨state.epoch.is, by rw [ep]; rfl⟩
  refine ⟨⟨state.backed, addresses, state.config.is, state.alone, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
    by rw [ep]; rfl, s₁, s₂⟩
  · unfold IsAuthority
    rw [cfg]
    exact fAuth
  · rw [cfg, fMint, fDec, mintNow]
    decide +kernel
  · rw [cfg, fVault]
    exact state.vault_.plain
  · rw [cfg, fEpoch, fEscrow, fTarget]
    decide +kernel
  · intro _
    unfold escrowHolds
    rw [cfg, fTarget, fEscrow, state.escrow_.amount_, same _ (by simp)]
    have m : (c₂.acctOrEmpty wTargetMint).owner = splTokenProgId ∧ (c₂.acctOrEmpty wTargetMint).data.size = 82 ∧
      byteArrayRead (c₂.acctOrEmpty wTargetMint).data 45 = 1 ∧ (c₂.acctOrEmpty wTargetMint).lamports ≠ 0 ∧
      (c₂.acctOrEmpty wTargetMint).executable = false ∧
      500000 ≤ (c₂.acctOrEmpty wTargetMint).splSupply.toNat := by decide +kernel
    exact ⟨m.1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2, state.escrow_.plain⟩
  · decide +kernel
  · refine each ?_ ?_
    · dsimp only
      rw [p₁, cfg, fVault, fMint, b₁]
      decide +kernel
    · dsimp only
      rw [p₂, cfg, fVault, fMint, b₂]
      decide +kernel
  · refine each ?_ ?_
    · dsimp only
      rw [p₁]
      decide +kernel
    · dsimp only
      rw [p₂]
      decide +kernel
  · refine each ?_ ?_
    · dsimp only
      rw [p₁, rich, rents]
      decide
    · dsimp only
      rw [p₂, rich, rents]
      decide
  · have small : ∀ k ∈ [wAuthority, splTokenProgId, wTargetMint, wBidder, wBidderQuote],
        (c₂.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH := by decide +kernel
    have now : ∀ k ∈ [wAuthority, splTokenProgId, wTargetMint, wBidder, wBidderQuote],
        (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH := by
      intro k listed
      have ok := small k listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl
      case inr.inr.inr.inl => rw [same _ (by simp)]; exact ok
      all_goals rw [state.sized _ (by simp [fixedKeys])]; exact ok
    rw [cfg, fTarget]
    rintro k (listed | ⟨b, m, is⟩)
    · refine now k ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
      rcases listed with rfl | rfl | rfl <;> simp
    · revert k
      refine each (q := fun b => ∀ k, k = bidder c b.1 ∨ k = b.2 →
        (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) ?_ ?_ b m
      · dsimp only
        rw [p₁]
        rintro k (rfl | rfl) <;> exact now _ (by simp)
      · dsimp only
        rw [p₂]
        rintro k (rfl | rfl) <;> exact now _ (by simp)
  · refine each (fun _ => ⟨receive, ?_⟩) (fun _ => ⟨receive, ?_⟩)
    all_goals
      dsimp only
      rw [quoteTokens, paid]
      decide
  · refine each ?_ ?_
    · dsimp only
      unfold OpenBid
      rw [b₁]
      exact ⟨⟨one.is, by rw [b₁]; rfl, by rw [b₁]⟩, isEpoch⟩
    · dsimp only
      unfold OpenBid
      rw [b₂]
      exact ⟨⟨two.is, by rw [b₂]; rfl, by rw [b₂]⟩, isEpoch⟩
  · rw [cfg]
    exact fQuote
  · rw [cfg, fEpoch, ep, state.time]
    exact fOver

theorem premisesMet (vault : ∀ seeds, DslPdaQuery.pdaMatchesBytes seeds wPid abiVaultKey ≠ true) :
    ∃ c, AllPremises c ∧ (epochAt c wEpoch).settled = 0 ∧ share c wReceipt = 150000 ∧ share c wReceipt2 = 100000 := by
  obtain ⟨c₃, state₃, same₃⟩ := opened vault
  have mint₃ := same₃ wTargetMint (by simp)
  have bidder₃ := same₃ wBidder (by simp)
  obtain ⟨c₄, state₄, receipt₄, rent₄, frame₄⟩ := bidding vault (r := wReceipt) (a := 300000) (t := 0) state₃
    bidShape₁ (same₃ wReceipt (by simp)) bidder₃ mint₃ (by decide) (by decide) (by decide)
  have out₄ : ∀ k ∈ [wReceipt2, wBidder, wTargetMint], k ∉ [wEpoch, wReceipt, wSource, wTargetEscrow] := by
    decide +kernel
  have still₄ (k : Pubkey) (listed : k ∈ [wReceipt2, wBidder, wTargetMint]) := frame₄ k (out₄ k listed)
  obtain ⟨c₅, state₅, receipt₅, rent₅, frame₅⟩ := bidding vault (r := wReceipt2) (a := 200000) (t := 300000)
    state₄ bidShape₂ ((still₄ _ (by simp)).trans (same₃ wReceipt2 (by simp)))
    ((still₄ _ (by simp)).trans bidder₃) ((still₄ _ (by simp)).trans mint₃) (by decide) (by decide) (by decide)
  have out₅ : ∀ k ∈ [wReceipt, wBidder, wTargetMint], k ∉ [wEpoch, wReceipt2, wSource, wTargetEscrow] := by
    decide +kernel
  have first₅ : c₅.acctOrEmpty wReceipt = c₄.acctOrEmpty wReceipt := frame₅ _ (out₅ _ (by simp))
  have still₅ (k : Pubkey) (listed : k ∈ [wBidder, wTargetMint]) : c₅.acctOrEmpty k = c₂.acctOrEmpty k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact (frame₅ _ (out₅ _ (by simp))).trans ((still₄ _ (by simp)).trans bidder₃)
    · exact (frame₅ _ (out₅ _ (by simp))).trans ((still₄ _ (by simp)).trans mint₃)
  have waited := state₅.wait 200 (by decide)
  have thousand : (c₂.acctOrEmpty wReceipt).lamports.toNat = 1000 ∧
      (c₂.acctOrEmpty wReceipt2).lamports.toNat = 1000 := by
    decide +kernel
  refine ⟨_, met waited ⟨?_, ?_⟩ ⟨receipt₅.is, receipt₅.now⟩ ?_ ?_ still₅⟩
  · change IsRecord (c₅.acctOrEmpty wReceipt) _ _ _
    rw [first₅]
    exact receipt₄.is
  · change Rec.Bid.readBytes (c₅.acctOrEmpty wReceipt).data = _
    rw [first₅]
    exact receipt₄.now
  · change (c₅.acctOrEmpty wReceipt).lamports.toNat = 1000
    rw [first₅, rent₄]
    exact thousand.1
  · change (c₅.acctOrEmpty wReceipt2).lamports.toNat = 1000
    rw [rent₅]
    exact thousand.2

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.HistoryWitness.premisesMet"

end Percolator.Reward.Proofs.HistoryWitness
