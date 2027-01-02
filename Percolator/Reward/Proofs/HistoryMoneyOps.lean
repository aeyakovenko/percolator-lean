import Percolator.Reward.Proofs.HistoryFunds

/-!
# Percolator.Reward.Proofs.HistoryMoneyOps

`SubmitBid`, `SettleEpoch` and `ClaimQuote` keep the money of every reward in order.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.History

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History

variable {cfg : Pubkey} {m : Nat}

/-- What an instruction starts from, for the money of the reward `cfg`. -/
structure Before (pid cfg : Pubkey) (m : Nat) (c : Chain) : Prop where
  books : Books pid c
  funds : IsReward c pid cfg → Funds pid cfg m c
  alone : IsReward c pid cfg → OwnAuthority c pid cfg
  sound : IsReward c pid cfg → Sound pid cfg (rewardAt c cfg)
  program : pid ≠ splTokenProgId

/-- An account that holds tokens for a reward is not among the program's. -/
theorem outside_keys {pid k : Pubkey} {c : Chain} {mint auth : Pubkey} (held : Held (c.acctOrEmpty k) mint auth)
    (program : pid ≠ splTokenProgId) {w : Pubkey} (own : (c.acctOrEmpty w).owner = pid) : k ≠ w := fun same =>
  held.foreign program (same ▸ own)

theorem bid_money (d : Audit.SubmitBid.Call) (ok : d.ok) (start : Before d.pid cfg m d.c)
    (zeroed : Blank d.pid d.c d.committed)
    (quiet : ∀ auth, IsAuthority d.c d.pid cfg auth → auth ∉ d.sg)
    (reward : IsReward d.committed d.pid cfg) : Funds d.pid cfg m d.committed := by
  have allowed := SubmitBid.onlyIf.1 d ok
  have counts := SubmitBid.countsTheBid d ok
  have moved := SubmitBid.tokensArrive d ok
  have epochNow : d.committed.acctOrEmpty d.epoch.key = d.epoch.new := (d.after_survivor ok counts.2.2.2.2.2.1).symm
  have receiptNow : d.committed.acctOrEmpty d.receipt.key = d.receipt.new :=
    (d.after_survivor ok counts.2.2.1.1).symm
  have out : Outside d.pid d.c d.committed [d.epoch.key, d.receipt.key] :=
    outside start.books zeroed fun k free own => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
      exact bid_rest d ok start.program k own free.1 free.2
  have free : ∀ k, k ≠ d.epoch.key → k ≠ d.receipt.key → k ∉ [d.epoch.key, d.receipt.key] := fun k a b => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨a, b⟩
  have notEpoch : cfg ≠ d.epoch.key := fun same => by
    have is : IsRecord (d.committed.acctOrEmpty d.epoch.key) d.pid Rec.Epoch.size Rec.Epoch.marker := by
      rw [epochNow]
      exact counts.2.2.2.2.2
    exact absurd (one_kind (same ▸ reward : IsReward d.committed d.pid d.epoch.key) is) (by decide)
  have notReceipt : cfg ≠ d.receipt.key := fun same => by
    have is : IsRecord (d.committed.acctOrEmpty d.receipt.key) d.pid Rec.Bid.size Rec.Bid.marker := by
      rw [receiptNow]
      exact counts.2.2.1
    exact absurd (one_kind (same ▸ reward : IsReward d.committed d.pid d.receipt.key) is) (by decide)
  have record := out.reward (free cfg notEpoch notReceipt)
  have was := record.1.mp reward
  have funds := start.funds was
  have same := record.2 was
  obtain ⟨auth, isAuth, heldV, heldE⟩ := funds.accounts
  -- a token account that the reward's address holds only grows, and by what is sent if it is the destination
  have tokens : ∀ k mint, Held (d.c.acctOrEmpty k) mint auth →
      Grows m (d.c.acctOrEmpty k) (d.committed.acctOrEmpty k) ∧ (k = d.escrow.key →
        (d.c.acctOrEmpty k).splAmount.toNat + d.sent.toNat ≤ (d.committed.acctOrEmpty k).splAmount.toNat ∧
        ((d.c.acctOrEmpty k).splIsNative ≠ 0 →
          (d.committed.acctOrEmpty k).lamports.toNat = (d.c.acctOrEmpty k).lamports.toNat + d.sent.toNat)) := by
    intro k mint held
    have notSource : k ≠ d.source.key := fun is => by
      subst is
      rcases moved.allowed with owner | ⟨delegate, -⟩
      · have bidder : auth = d.bidder.key := held.owner.symm.trans owner
        exact quiet auth isAuth (bidder ▸ allowed.signed)
      · exact absurd (held.noDelegate.symm.trans delegate) (by decide)
    by_cases isEscrow : k = d.escrow.key
    · subst isEscrow
      have arrived := moved.arrived
      have wrapped : (d.c.acctOrEmpty d.escrow.key).splIsNative ≠ 0 →
          (d.committed.acctOrEmpty d.escrow.key).lamports.toNat =
            (d.c.acctOrEmpty d.escrow.key).lamports.toNat + d.sent.toNat := fun native =>
        (moved.wrapped fun zero => native ((SubmitBid.marks d ok).mp zero)).2
      have paid : (d.c.acctOrEmpty d.escrow.key).lamports.toNat ≤
          (d.committed.acctOrEmpty d.escrow.key).lamports.toNat := by
        by_cases plain : (d.c.acctOrEmpty d.source.key).splIsNative = 0
        · rw [moved.unwrapped plain]
          exact Nat.le_refl _
        · rw [(moved.wrapped plain).2]
          exact Nat.le_add_right ..
      exact ⟨.balance moved.destinationBytes (by omega) paid, fun _ => ⟨Nat.le_of_eq arrived.symm, wrapped⟩⟩
    have unchanged : d.committed.acctOrEmpty k = d.c.acctOrEmpty k := by
      refine SubmitBid.nothingElseChanges d ok k fun listed => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with h | h | h | h
      · exact outside_keys held start.program allowed.epoch.1.2.1 h
      · rcases allowed.receipt with r | r
        · exact outside_keys held start.program r.1.2.1 h
        · exact outside_keys held start.program r.1.2.1 h
      · exact notSource h
      · exact isEscrow h
    exact ⟨.same unchanged, fun h => absurd h isEscrow⟩
  have vault := (tokens _ _ heldV).1
  have escrow := tokens _ _ heldE
  by_cases isMine : d.config.key = cfg
  case neg =>
    refine funds.mono same (fun e isE ofCfg open_ => ?_) vault escrow.1
    by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      refine absurd ?_ isMine
      have after : epochAt d.committed d.epoch.key = d.epoch.after := by
        unfold epochAt
        rw [epochNow]
        rfl
      rw [after, counts.2.2.2.1] at ofCfg
      exact allowed.epoch.2.1.symm.trans ofCfg
    have notRec : e ≠ d.receipt.key := fun h => by
      have is : IsRecord (d.committed.acctOrEmpty d.receipt.key) d.pid Rec.Bid.size Rec.Bid.marker := by
        rw [receiptNow]
        exact counts.2.2.1
      exact absurd (one_kind (h ▸ isE : IsEpoch d.committed d.pid d.receipt.key) is) (by decide)
    have at_ := out.epoch (free e isEpoch notRec)
    exact ⟨at_.1.mp isE, at_.2 (at_.1.mp isE)⟩
  subst isMine
  have target : (rewardAt d.c d.config.key).targetEscrow = d.escrow.key := allowed.accounts.1.symm
  obtain ⟨newV, moreV, -, markV⟩ := vault _ _ heldV
  obtain ⟨newE, -, paidE, markE⟩ := escrow.1 _ _ heldE
  have arrived := (escrow.2 target).1
  refine ⟨⟨auth, ?_, ?_, ?_⟩, ?_, ?_, ?_, fun e isE ofCfg open_ => ?_, fun sol => ?_,
    fun e isE ofCfg open_ sol => ?_⟩
  · unfold IsAuthority authoritySeeds at isAuth ⊢
    rwa [same]
  · rw [same]
    exact newV
  · rw [same]
    exact newE
  · rw [same, markV]
    exact funds.vaultPlain
  · rw [same, markE]
    exact funds.escrowKind
  · unfold vaultHolds
    rw [same]
    exact Nat.le_trans funds.owed (moreV.plain funds.vaultPlain)
  have held : escrowHolds d.c d.config.key + d.sent.toNat ≤ escrowHolds d.committed d.config.key := by
    unfold escrowHolds
    rw [same]
    exact arrived
  have activeSame : (rewardAt d.committed d.config.key).activeQuote = (rewardAt d.c d.config.key).activeQuote := by
    rw [same]
  by_cases isEpoch : e = d.epoch.key
  · subst isEpoch
    have after : epochAt d.committed d.epoch.key = d.epoch.after := by
      unfold epochAt
      rw [epochNow]
      rfl
    have old : d.epoch.before.totalBids.toNat ≤ escrowHolds d.c d.config.key ∧
        d.epoch.before.pot.toNat ≤ (rewardAt d.c d.config.key).activeQuote.toNat :=
      funds.bids _ allowed.epoch.1 allowed.epoch.2.1 allowed.epoch.2.2.1
    rw [after, counts.2.2.2.1, activeSame]
    refine ⟨?_, old.2⟩
    change (UInt64.ofNat (d.epoch.before.totalBids.toNat + d.amount)).toNat ≤ _
    have amount : d.amount = d.sent.toNat := rfl
    rw [UInt64.toNat_ofNat']
    exact Nat.le_trans (Nat.mod_le ..) (by omega)
  · have notRec : e ≠ d.receipt.key := fun h => by
      have is : IsRecord (d.committed.acctOrEmpty d.receipt.key) d.pid Rec.Bid.size Rec.Bid.marker := by
        rw [receiptNow]
        exact counts.2.2.1
      exact absurd (one_kind (h ▸ isE : IsEpoch d.committed d.pid d.receipt.key) is) (by decide)
    have at_ := out.epoch (free e isEpoch notRec)
    have before := at_.1.mp isE
    rw [at_.2 before] at ofCfg open_ ⊢
    have old := funds.bids e before ofCfg open_
    rw [activeSame]
    exact ⟨by omega, old.2⟩
  · rw [same] at sol ⊢
    exact Nat.le_trans (funds.backing sol) paidE
  · rw [same] at sol ⊢
    by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      have old : d.epoch.before.totalBids.toNat <
            (d.c.acctOrEmpty (rewardAt d.c d.config.key).targetEscrow).lamports.toNat ∧
          d.epoch.before.totalBids.toNat + m ≤
            (d.c.acctOrEmpty (rewardAt d.c d.config.key).targetEscrow).lamports.toNat :=
        funds.sol _ allowed.epoch.1 allowed.epoch.2.1 allowed.epoch.2.2.1 sol
      have after : epochAt d.committed d.epoch.key = d.epoch.after := by
        unfold epochAt
        rw [epochNow]
        rfl
      have more := (escrow.2 target).2 (funds.escrowKind.mpr sol)
      rw [after, counts.2.2.2.1]
      change (UInt64.ofNat (d.epoch.before.totalBids.toNat + d.amount)).toNat < _ ∧
        (UInt64.ofNat (d.epoch.before.totalBids.toNat + d.amount)).toNat + m ≤ _
      have amount : d.amount = d.sent.toNat := rfl
      have counted : (UInt64.ofNat (d.epoch.before.totalBids.toNat + d.amount)).toNat ≤
          d.epoch.before.totalBids.toNat + d.amount := by
        rw [UInt64.toNat_ofNat']
        exact Nat.mod_le ..
      rw [more]
      omega
    have notRec : e ≠ d.receipt.key := fun h => by
      have is : IsRecord (d.committed.acctOrEmpty d.receipt.key) d.pid Rec.Bid.size Rec.Bid.marker := by
        rw [receiptNow]
        exact counts.2.2.1
      exact absurd (one_kind (h ▸ isE : IsEpoch d.committed d.pid d.receipt.key) is) (by decide)
    have at_ := out.epoch (free e isEpoch notRec)
    have before := at_.1.mp isE
    rw [at_.2 before] at ofCfg open_ ⊢
    have old := funds.sol e before ofCfg open_ sol
    exact ⟨Nat.lt_of_lt_of_le old.1 paidE, Nat.le_trans old.2 paidE⟩

/-- An account that still has lamports after the transaction is as the instruction left it. -/
theorem after_eq {op : UInt8} {n : Nat} {entry : Ptr → SolanaM Unit} (d : Attempt entry op n) (ok : d.ok) {k : Pubkey}
    (alive : (d.after.acctOrEmpty k).lamports ≠ 0) : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
  have run : d.after = LeanSVM.Verify.removeEmptied d.c d.committed := by
    obtain ⟨post, run, accepted⟩ := ok
    unfold Attempt.after
    rw [Attempt.result_of_run _ run accepted]
  rw [run] at alive ⊢
  unfold Chain.acctOrEmpty at alive ⊢
  unfold LeanSVM.Verify.removeEmptied at alive ⊢
  cases get : d.committed.accts k with
  | none => simp only [get]
  | some a =>
    simp only [get] at alive ⊢
    by_cases gone : a.lamports = 0 ∧ ¬ SameAcct (d.committed.acctOrEmpty k) (d.c.acctOrEmpty k)
    · rw [ite_eq_left gone] at alive
      exact absurd rfl alive
    · rw [ite_eq_right gone]

theorem settle_money (d : Audit.SettleEpoch.Call) (ok : d.ok) (start : Before d.pid cfg m d.c)
    (zeroed : Blank d.pid d.c d.committed) (alone : d.config.key ≠ cfg → AuthorityAlone d.c d.pid cfg)
    (reward : IsReward d.committed d.pid cfg) : Funds d.pid cfg m d.committed := by
  have allowed := SettleEpoch.onlyIf d ok
  have changes := SettleEpoch.nothingElseChanges d ok
  have settles := SettleEpoch.settlesTheEpoch d ok
  have shared := SettleEpoch.potIsShared d ok
  have configNow : d.committed.acctOrEmpty d.config.key = d.config.new :=
    (d.after_survivor ok changes.2.2.1.1).symm
  have epochNow : d.committed.acctOrEmpty d.epoch.key = d.epoch.new := (d.after_survivor ok settles.2.2.1).symm
  have epochAfter : epochAt d.committed d.epoch.key = d.epoch.after := by
    unfold epochAt
    rw [epochNow]
    rfl
  have out : Outside d.pid d.c d.committed [d.config.key, d.epoch.key] :=
    outside start.books zeroed fun k free own => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
      exact settle_rest d ok start.program k own free.1 free.2
  have free : ∀ k, k ≠ d.config.key → k ≠ d.epoch.key → k ∉ [d.config.key, d.epoch.key] := fun k a b => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨a, b⟩
  have notEpoch : cfg ≠ d.epoch.key := fun same => by
    have is : IsRecord (d.committed.acctOrEmpty d.epoch.key) d.pid Rec.Epoch.size Rec.Epoch.marker := by
      rw [epochNow]
      exact settles.2.2
    exact absurd (one_kind (same ▸ reward : IsReward d.committed d.pid d.epoch.key) is) (by decide)
  have was : IsReward d.c d.pid cfg := by
    by_cases isConfig : cfg = d.config.key
    · exact isConfig ▸ allowed.config.1
    exact (out.reward (free cfg isConfig notEpoch)).1.mp reward
  have funds := start.funds was
  obtain ⟨auth, isAuth, heldV, heldE⟩ := funds.accounts
  have isMine : IsAuthority d.c d.pid d.config.key d.authority.key := allowed.authority
  -- what the burn does not take from
  have grown : ∀ k mint, Held (d.c.acctOrEmpty k) mint auth →
      (d.epoch.before.totalBids ≠ 0 → k ≠ d.escrow.key) → Grows m (d.c.acctOrEmpty k) (d.committed.acctOrEmpty k) := by
    intro k mint held notBurned
    have unlisted : (d.epoch.before.totalBids ≠ 0 → k ≠ d.burnTo.key) →
        d.committed.acctOrEmpty k = d.c.acctOrEmpty k := by
      intro notBurnTo
      refine changes.2.2.2 k fun listed => ?_
      rcases List.mem_append.mp listed with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · exact outside_keys held start.program allowed.config.1.2.1 h
        · exact outside_keys held start.program allowed.epoch.1.2.1 h
      split at h
      · exact nomatch h
      next bids =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · exact notBurned bids h
        · exact notBurnTo bids h
    by_cases paid : d.epoch.before.totalBids ≠ 0 ∧ k = d.burnTo.key
    case neg => exact .same (unlisted fun bids same => paid ⟨bids, same⟩)
    obtain ⟨bids, same⟩ := paid
    have burned := SettleEpoch.tokensAreBurned d ok bids
    by_cases sol : d.sol
    · obtain ⟨l, more, now⟩ := SettleEpoch.incinerator_kept d ok sol bids
      subst same
      exact .lamports now more
    · rw [ite_eq_right sol] at burned
      have size := same ▸ held.token.2.1
      exact absurd (burned.mintAccount.2.symm.trans size) (by decide)
  by_cases mine : d.config.key = cfg
  case neg =>
    have notConfig : cfg ≠ d.config.key := Ne.symm mine
    have record := out.reward (free cfg notConfig notEpoch)
    have notBurned : ∀ k mint, Held (d.c.acctOrEmpty k) mint auth →
        d.epoch.before.totalBids ≠ 0 → k ≠ d.escrow.key := by
      intro k mint held bids same
      subst same
      have burned := SettleEpoch.tokensAreBurned d ok bids
      have allowedBy : (d.c.acctOrEmpty d.escrow.key).splOwner = d.authority.key ∨
          ((d.c.acctOrEmpty d.escrow.key).splDelegateOpt = 1 ∧
            (d.c.acctOrEmpty d.escrow.key).splDelegateKey = d.authority.key ∧
            d.epoch.before.totalBids.toNat ≤ (d.c.acctOrEmpty d.escrow.key).splAllowance.toNat) ∨
          FreeToBurn (d.c.acctOrEmpty d.escrow.key) := by
        by_cases sol : d.sol
        · rw [ite_eq_left sol] at burned
          exact burned.allowed.imp_right .inl
        · rw [ite_eq_right sol] at burned
          exact burned.allowed
      rcases allowedBy with owner | ⟨delegate, -⟩ | free
      · have key : auth = d.authority.key := held.owner.symm.trans owner
        exact mine ((start.alone was).1 _ _ allowed.config.1 isMine (key ▸ isAuth))
      · exact absurd (held.noDelegate.symm.trans delegate) (by decide)
      · obtain ⟨notSystem, notIncinerator, -⟩ := alone mine was auth isAuth
        unfold FreeToBurn at free
        rw [held.owner] at free
        exact free.elim notSystem notIncinerator
    refine funds.mono (record.2 was) (fun e isE ofCfg open_ => ?_)
      (grown _ _ heldV (notBurned _ _ heldV)) (grown _ _ heldE (notBurned _ _ heldE))
    by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      rw [epochAfter, settles.1] at open_
      exact absurd (show (1 : UInt8) = 0 from open_) (by decide)
    have notConf : e ≠ d.config.key := fun h => by
      have is : IsRecord (d.committed.acctOrEmpty d.config.key) d.pid Rec.Reward.size Rec.Reward.marker := by
        rw [configNow]
        exact changes.2.2.1
      exact absurd (one_kind (h ▸ isE : IsEpoch d.committed d.pid d.config.key) is) (by decide)
    have at_ := out.epoch (free e notConf isEpoch)
    exact ⟨at_.1.mp isE, at_.2 (at_.1.mp isE)⟩
  subst mine
  have target : (rewardAt d.c d.config.key).targetEscrow = d.escrow.key := allowed.accounts.1.symm
  have after : rewardAt d.committed d.config.key = d.config.after := by
    unfold rewardAt
    rw [configNow]
    rfl
  have before : rewardAt d.c d.config.key = d.config.before := rfl
  have vaultGrown := grown _ _ heldV fun _ same => (start.sound was).quoteVault (target.trans same.symm)
  obtain ⟨newV, moreV, -, markV⟩ := vaultGrown _ _ heldV
  have running := start.books.running d.epoch.key allowed.epoch.1 allowed.epoch.2.2.1
  have old : d.epoch.before.totalBids.toNat ≤ escrowHolds d.c d.config.key ∧
      d.epoch.before.pot.toNat ≤ (rewardAt d.c d.config.key).activeQuote.toNat :=
    funds.bids _ allowed.epoch.1 allowed.epoch.2.1 allowed.epoch.2.2.1
  have newE : Held (d.committed.acctOrEmpty (rewardAt d.c d.config.key).targetEscrow)
        (rewardAt d.c d.config.key).targetMint auth ∧
      (d.committed.acctOrEmpty (rewardAt d.c d.config.key).targetEscrow).splIsNative =
        (d.c.acctOrEmpty (rewardAt d.c d.config.key).targetEscrow).splIsNative ∧
      ((rewardAt d.c d.config.key).targetMint = Audit.InitReward.wrappedSol →
        m ≤ (d.committed.acctOrEmpty (rewardAt d.c d.config.key).targetEscrow).lamports.toNat) := by
    by_cases bids : d.epoch.before.totalBids = 0
    · obtain ⟨still, -, paid, mark⟩ := grown _ _ heldE (fun h => absurd bids h) _ _ heldE
      exact ⟨still, mark, fun wrapped => Nat.le_trans (funds.backing wrapped) paid⟩
    have burned := SettleEpoch.tokensAreBurned d ok bids
    by_cases sol : d.sol
    · rw [ite_eq_left sol] at burned
      have above : d.epoch.before.totalBids.toNat < (d.c.acctOrEmpty d.escrow.key).lamports.toNat ∧
          d.epoch.before.totalBids.toNat + m ≤ (d.c.acctOrEmpty d.escrow.key).lamports.toNat :=
        target ▸ funds.sol _ allowed.epoch.1 allowed.epoch.2.1 allowed.epoch.2.2.1 sol
      have paid := burned.spent
      rw [target] at heldE ⊢
      have kept := heldE.balance (burned.sourceByOwner heldE.noDelegate) fun zero => by
        rw [zero, UInt64.toNat_zero, Nat.zero_add] at paid
        omega
      refine ⟨kept.1, kept.2, fun _ => ?_⟩
      omega
    · rw [ite_eq_right sol] at burned
      have still : (d.after.acctOrEmpty d.escrow.key).lamports ≠ 0 := by
        rw [burned.lamports.1, ← target]
        exact heldE.live
      rw [target] at heldE ⊢
      rw [← after_eq d ok still]
      have kept := heldE.balance (burned.sourceByOwner heldE.noDelegate) still
      refine ⟨kept.1, kept.2, fun wrapped => absurd ?_ sol⟩
      have recorded : (rewardAt d.c d.config.key).targetMint = d.config.before.targetMint := rfl
      exact recorded.symm.trans wrapped
  refine ⟨⟨auth, ?_, ?_, ?_⟩, ?_, ?_, ?_, fun e isE ofCfg open_ => ?_, fun sol => ?_,
    fun e isE ofCfg open_ sol => ?_⟩
  · unfold IsAuthority authoritySeeds at isAuth ⊢
    rw [after, changes.1]
    exact isAuth
  · rw [after, changes.1]
    exact newV
  · rw [after, changes.1]
    exact newE.1
  · rw [after, changes.1]
    exact markV.trans funds.vaultPlain
  · rw [after, changes.1]
    change (d.committed.acctOrEmpty (rewardAt d.c d.config.key).targetEscrow).splIsNative ≠ 0 ↔
      (rewardAt d.c d.config.key).targetMint = Audit.InitReward.wrappedSol
    rw [newE.2.1]
    exact funds.escrowKind
  · have owed := funds.owed
    unfold vaultHolds at owed ⊢
    have vaultSame : (rewardAt d.committed d.config.key).quoteVault = (rewardAt d.c d.config.key).quoteVault := by
      rw [after, changes.1]
      rfl
    have activeZero : (rewardAt d.committed d.config.key).activeQuote = 0 := by
      rw [after, changes.1]
    rw [vaultSame, activeZero, after, shared.2.1]
    have rolled := shared.2.2
    have pot := old.2
    have moreV := moreV.plain funds.vaultPlain
    rw [before] at owed pot moreV ⊢
    change _ + _ + 0 ≤ _
    omega
  · have other : e ≠ d.epoch.key := fun h => by
      subst h
      rw [epochAfter, settles.1] at open_
      exact absurd (show (1 : UInt8) = 0 from open_) (by decide)
    have notConf : e ≠ d.config.key := fun h => by
      have is : IsRecord (d.committed.acctOrEmpty d.config.key) d.pid Rec.Reward.size Rec.Reward.marker := by
        rw [configNow]
        exact changes.2.2.1
      exact absurd (one_kind (h ▸ isE : IsEpoch d.committed d.pid d.config.key) is) (by decide)
    have at_ := out.epoch (free e notConf other)
    have before_ := at_.1.mp isE
    rw [at_.2 before_] at ofCfg open_
    have current := (start.books.running e before_ open_).1
    rw [ofCfg] at current
    have mine := running.1
    rw [show (epochAt d.c d.epoch.key).cfg = d.config.key from allowed.epoch.2.1] at mine
    exact absurd (current.symm.trans mine) other
  · rw [after, changes.1] at sol ⊢
    exact newE.2.2 sol
  · have other : e ≠ d.epoch.key := fun h => by
      subst h
      rw [epochAfter, settles.1] at open_
      exact absurd (show (1 : UInt8) = 0 from open_) (by decide)
    have notConf : e ≠ d.config.key := fun h => by
      have is : IsRecord (d.committed.acctOrEmpty d.config.key) d.pid Rec.Reward.size Rec.Reward.marker := by
        rw [configNow]
        exact changes.2.2.1
      exact absurd (one_kind (h ▸ isE : IsEpoch d.committed d.pid d.config.key) is) (by decide)
    have at_ := out.epoch (free e notConf other)
    have before_ := at_.1.mp isE
    rw [at_.2 before_] at ofCfg open_
    have current := (start.books.running e before_ open_).1
    rw [ofCfg] at current
    have mine := running.1
    rw [show (epochAt d.c d.epoch.key).cfg = d.config.key from allowed.epoch.2.1] at mine
    exact absurd (current.symm.trans mine) other

end Percolator.Reward.Proofs.History
