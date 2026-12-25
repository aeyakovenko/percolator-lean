import Percolator.Reward.Proofs.EveryBidderPaid
import Percolator.Reward.Proofs.HistoryWitnessClaim

/-! # Everybody who bid is paid: the premises are met

On the history of `HistoryWitness`, after the epoch is over and before anybody settles it, all premises of
`EveryBidderIsPaid` hold, for two receipts with shares of 150,000 and 100,000. Both are of one bidder.
Both kinds of token are shown (`Kind`): wrapped SOL, and a token of the project's own.
Assumed, as there: Core's vault is not one of the reward program's addresses. -/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.HistoryWitness
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History
open Percolator.Core.Abi
open Percolator.Reward.Proofs.StartEpoch (wPid wConfig wEpoch wAuthority)
open Percolator.Reward.Proofs.InitReward (wTargetEscrow)
open Percolator.Reward.Audit.EveryBidderPaid

variable [K : Kind]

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
    (same : ∀ k ∈ [wBidder, tMint, Audit.SettleEpoch.incinerator], c.acctOrEmpty k = c₂.acctOrEmpty k) :
    AllPremises c ∧ (rewardAt c wConfig).targetMint = tMint ∧ (epochAt c wEpoch).settled = 0 ∧
      share c wReceipt = 150000 ∧ share c wReceipt2 = 100000 := by
  have cfg : rewardAt c wConfig = cfg₃ := state.config.now
  have ep : epochAt c wEpoch = ep₃ 500000 := state.epoch.now
  have b₁ : bidAt c wReceipt = bidOf 300000 := one.now
  have b₂ : bidAt c wReceipt2 = bidOf 200000 := two.now
  have facts : cfg₃.activeEpochAcc = wEpoch ∧ cfg₃.activeQuote ≠ 0 ∧ cfg₃.targetEscrow = wTargetEscrow ∧
      cfg₃.targetMint = tMint ∧ cfg₃.quoteVault = abiWDestKey ∧ cfg₃.quoteMint = abiWMintKey ∧
      cfg₃.quoteDecimals = 6 ∧ (60 + cfg₀.epochSlots).toNat ≤ 200 ∧
      DslPdaQuery.pdaMatchesBytes [⟨⟨u32ToLeBytes TAG_REW_AUTH⟩⟩, ⟨⟨pubkeyToBytes wConfig⟩⟩,
        ⟨⟨[cfg₃.pdaBump]⟩⟩] wPid wAuthority = true := by
    cases K with | mk w => cases w <;> decide +kernel
  have pot : (ep₃ 500000).pot = 500000 := by simp only [ep₃]
  have bids : (ep₃ 500000).totalBids = 500000 := by simp only [ep₃]
  have virtual : (ep₃ 500000).virtBids = 500000 := by simp only [ep₃]
  have five : (500000 : UInt64).toNat = 500000 := rfl
  have three : (300000 : UInt64).toNat = 300000 := rfl
  have two_ : (200000 : UInt64).toNat = 200000 := rfl
  obtain ⟨fEpoch, fQuote, fEscrow, fTarget, fVault, fMint, fDec, fOver, fAuth⟩ := facts
  have s₁ : share c wReceipt = 150000 := by
    unfold share
    simp only [b₁, bidOf, ep, pot, bids, virtual, five, three]
  have s₂ : share c wReceipt2 = 100000 := by
    unfold share
    simp only [b₂, bidOf, ep, pot, bids, virtual, five, two_]
  have p₁ : bidder c wReceipt = wBidder := by unfold bidder; rw [b₁]; rfl
  have p₂ : bidder c wReceipt2 = wBidder := by unfold bidder; rw [b₂]; rfl
  have mintNow : c.acctOrEmpty abiWMintKey = c₂.acctOrEmpty abiWMintKey := state.kept _ (by simp)
  have authNow : c.acctOrEmpty wAuthority = c₂.acctOrEmpty wAuthority := state.kept _ (by simp)
  have paid : paidTo c both wBidderQuote = 250000 := by
    unfold paidTo both
    simp [s₁, s₂]
  have quoteTokens : tokens c wBidderQuote = 0 := state.quote_.amount_
  have rich : lamports c wBidder = 1000 := by
    unfold lamports
    rw [same _ (by simp)]
    cases K with | mk w => cases w <;> decide +kernel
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
    refine ⟨⟨⟨state.quote_.program, state.quote_.size, state.quote_.init⟩, ?_, state.quote_.native_⟩,
      ⟨state.quote_.lives, state.quote_.plain⟩, ?_⟩
    · rw [cfg, fMint]
      exact state.quote_.mint_
    · rw [cfg, fEscrow]
      cases K with | mk w => cases w <;> decide +kernel
  have isEpoch : IsEpochOf c dep.progId wConfig wEpoch := ⟨state.epoch.is, by rw [ep]; rfl⟩
  refine ⟨⟨state.backed, addresses, state.config.is, state.alone, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
    by rw [cfg, fTarget], by rw [ep]; rfl, s₁, s₂⟩
  · unfold IsAuthority
    rw [cfg]
    exact fAuth
  · rw [cfg, fMint, fDec, mintNow]
    cases K with | mk w => cases w <;> decide +kernel
  · rw [cfg, fVault]
    exact state.vault_.plain
  · rw [cfg, fVault]
    exact state.vault_.init
  · rw [cfg, fEpoch, fEscrow, fTarget]
    cases K with | mk w => cases w <;> decide +kernel
  · intro _
    rw [cfg, fEscrow]
    exact state.escrow_.plain
  · intro own _
    have w : ¬ K.wrapped = true := fun w => own (by
      rw [cfg, fTarget]
      exact ite_eq_left w)
    have target : tMint = InitReward.wTargetMint := ite_eq_right w
    unfold escrowHolds
    rw [cfg, fTarget, fEscrow, state.escrow_.amount_, same _ (by simp)]
    have m : (c₂.acctOrEmpty tMint).owner = splTokenProgId ∧ (c₂.acctOrEmpty tMint).data.size = 82 ∧
        byteArrayRead (c₂.acctOrEmpty tMint).data 45 = 1 ∧ (c₂.acctOrEmpty tMint).lamports ≠ 0 ∧
        (c₂.acctOrEmpty tMint).executable = false ∧ 500000 ≤ (c₂.acctOrEmpty tMint).splSupply.toNat := by
      cases K with | mk v => cases v <;> decide +kernel
    exact ⟨m.1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2, state.escrow_.init⟩
  · intro sol
    have w : K.wrapped = true := Classical.byContradiction fun w => by
      rw [cfg, fTarget, show tMint = InitReward.wTargetMint from ite_eq_right w] at sol
      exact absurd sol (by decide +kernel)
    have inc : c.acctOrEmpty Audit.SettleEpoch.incinerator = c₂.acctOrEmpty Audit.SettleEpoch.incinerator :=
      same _ (by simp)
    have empty : (c₂.acctOrEmpty Audit.SettleEpoch.incinerator).executable = false ∧
        (c₂.acctOrEmpty Audit.SettleEpoch.incinerator).data.size ≤ MAX_PERMITTED_DATA_LENGTH ∧
        (c₂.acctOrEmpty Audit.SettleEpoch.incinerator).lamports.toNat + (500000 : UInt64).toNat < 2 ^ 64 ∧
        (c₂.acctOrEmpty Audit.SettleEpoch.incinerator).owner ≠ wPid := by
      cases K with | mk v => cases v <;> decide +kernel
    refine ⟨?_, fun r is => ?_⟩
    · unfold Audit.SettleEpoch.IncineratorInOrder
      rw [cfg, fEpoch, ep, bids, inc]
      exact ⟨empty.1, empty.2.1, empty.2.2.1⟩
    · rw [state.config.is.2.1] at is
      have mine : r ∈ ourKeys := (state.owns r is.2.1).resolve_right fun zero =>
        absurd (is.2.2.2.symm.trans zero) (by decide)
      refine ⟨fun same => empty.2.2.2 ((congrArg (·.owner) inc).symm.trans (same ▸ is.2.1)), ?_⟩
      simp only [ourKeys, List.mem_cons, List.not_mem_nil, or_false] at mine
      rcases mine with rfl | rfl | rfl | rfl
      · exact absurd (is.2.2.1.symm.trans state.config.is.2.2.1) (by decide)
      · exact absurd (is.2.2.1.symm.trans state.epoch.is.2.2.1) (by decide)
      · rw [p₁]
        decide +kernel
      · rw [p₂]
        decide +kernel
  · decide +kernel
  · refine each ?_ ?_
    · dsimp only
      rw [p₁, cfg, fVault, fMint, b₁]
      cases K with | mk w => cases w <;> decide +kernel
    · dsimp only
      rw [p₂, cfg, fVault, fMint, b₂]
      cases K with | mk w => cases w <;> decide +kernel
  · refine each ?_ ?_
    · dsimp only
      rw [p₁]
      cases K with | mk w => cases w <;> decide +kernel
    · dsimp only
      rw [p₂]
      cases K with | mk w => cases w <;> decide +kernel
  · refine each ?_ ?_
    · dsimp only
      rw [p₁, rich, rents]
      decide
    · dsimp only
      rw [p₂, rich, rents]
      decide
  · have small : ∀ k ∈ [wAuthority, splTokenProgId, tMint, wBidder, wBidderQuote],
        (c₂.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH := by
      cases K with | mk w => cases w <;> decide +kernel
    have now : ∀ k ∈ [wAuthority, splTokenProgId, tMint, wBidder, wBidderQuote],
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
    ∃ c, AllPremises c ∧ (rewardAt c wConfig).targetMint = tMint ∧ (epochAt c wEpoch).settled = 0 ∧
      share c wReceipt = 150000 ∧ share c wReceipt2 = 100000 := by
  obtain ⟨c₃, state₃, same₃⟩ := opened vault
  have mint₃ := same₃ tMint (by simp)
  have bidder₃ := same₃ wBidder (by simp)
  obtain ⟨c₄, state₄, receipt₄, rent₄, frame₄⟩ := bidding vault (r := wReceipt) (a := 300000) (t := 0) state₃
    bidShape₁ (same₃ wReceipt (by simp)) bidder₃ (by decide) (by decide) (by decide)
  have out₄ : ∀ k ∈ [wReceipt2, wBidder, tMint, Audit.SettleEpoch.incinerator],
      k ∉ [wEpoch, wReceipt, wSource, wTargetEscrow] := by
    cases K with | mk w => cases w <;> decide +kernel
  have still₄ (k : Pubkey) (listed : k ∈ [wReceipt2, wBidder, tMint, Audit.SettleEpoch.incinerator]) :=
      frame₄ k (out₄ k listed)
  obtain ⟨c₅, state₅, receipt₅, rent₅, frame₅⟩ := bidding vault (r := wReceipt2) (a := 200000) (t := 300000)
    state₄ bidShape₂ ((still₄ _ (by simp)).trans (same₃ wReceipt2 (by simp)))
    ((still₄ _ (by simp)).trans bidder₃) (by decide) (by decide) (by decide)
  have out₅ : ∀ k ∈ [wReceipt, wBidder, tMint, Audit.SettleEpoch.incinerator],
      k ∉ [wEpoch, wReceipt2, wSource, wTargetEscrow] := by
    cases K with | mk w => cases w <;> decide +kernel
  have first₅ : c₅.acctOrEmpty wReceipt = c₄.acctOrEmpty wReceipt := frame₅ _ (out₅ _ (by simp))
  have still₅ (k : Pubkey) (listed : k ∈ [wBidder, tMint, Audit.SettleEpoch.incinerator]) :
      c₅.acctOrEmpty k = c₂.acctOrEmpty k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact (frame₅ _ (out₅ _ (by simp))).trans ((still₄ _ (by simp)).trans bidder₃)
    · exact (frame₅ _ (out₅ _ (by simp))).trans ((still₄ _ (by simp)).trans mint₃)
    · exact (frame₅ _ (out₅ _ (by simp))).trans ((still₄ _ (by simp)).trans (same₃ _ (by simp)))
  have waited := state₅.wait 200 (by decide)
  have thousand : (c₂.acctOrEmpty wReceipt).lamports.toNat = 1000 ∧
      (c₂.acctOrEmpty wReceipt2).lamports.toNat = 1000 := by
    cases K with | mk w => cases w <;> decide +kernel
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
