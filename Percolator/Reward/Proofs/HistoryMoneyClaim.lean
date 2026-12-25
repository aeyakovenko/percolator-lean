import Percolator.Reward.Proofs.HistoryMoneyOps

/-!
# Percolator.Reward.Proofs.HistoryMoneyClaim

`ClaimQuote` keeps the money of every reward in order.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.History

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History

variable {cfg : Pubkey} {m : Nat}

/-- The authority that pays a claim signed from outside, or is the address of this claim's reward. -/
theorem paid_by (d : Audit.ClaimQuote.Call) (ok : d.ok) (some_ : d.pay ≠ 0) :
    d.authority.key ∈ d.sg ∨
      pdaDerive (pda3SeedsBytes TAG_REW_AUTH d.config.key d.config.before.pdaBump) (pubkeyToBytes d.pid) =
        pubkeyToBytes d.authority.key := by
  obtain ⟨x, a, b, c₁, r⟩ := ClaimQuote.ran d ok
  have authOk := r.authOk (r.paidSome.mpr some_)
  have bump : a.bump = d.config.before.pdaBump := by
    rw [r.read.read]
    change byteArrayRead (x.acct Claim.config).data _ = _
    rw [r.saw.acct, r.named.config]
    rfl
  by_cases signed : d.authority.key ∈ d.sg
  · exact .inl signed
  refine .inr ?_
  have derived := authOk (by
    change x.key Claim.authority ∉ d.sg
    rw [r.named.authority]
    exact signed)
  change pdaDerive (pda3SeedsBytes TAG_REW_AUTH (x.key Claim.config) a.bump) (pubkeyToBytes x.pid) =
    pubkeyToBytes (x.key Claim.authority) at derived
  rwa [r.named.config, r.named.authority, r.saw.program, bump] at derived

theorem claim_money (d : Audit.ClaimQuote.Call) (ok : d.ok) (start : Before d.pid cfg m d.c)
    (zeroed : Blank d.pid d.c d.committed)
    (quiet : ∀ auth, IsAuthority d.c d.pid cfg auth → auth ∉ d.sg)
    (reward : IsReward d.committed d.pid cfg) : Funds d.pid cfg m d.committed := by
  have allowed := ClaimQuote.onlyIf.1 d ok
  have owes := ClaimQuote.owesLess d ok
  have closes := ClaimQuote.closesTheReceipt d ok
  have configNow : d.committed.acctOrEmpty d.config.key = d.config.new := (d.after_survivor ok owes.2.2.1).symm
  have out : Outside d.pid d.c d.committed [d.config.key, d.receipt.key] :=
    outside start.books zeroed fun k free own => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
      exact claim_rest d ok start.program k own free.1 free.2
  have free : ∀ k, k ≠ d.config.key → k ≠ d.receipt.key → k ∉ [d.config.key, d.receipt.key] := fun k a b => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨a, b⟩
  have gone : (d.committed.acctOrEmpty d.receipt.key).data.size = 0 := closes.1.2.1
  have notReceipt : cfg ≠ d.receipt.key := fun same => by
    have size := (same ▸ reward : IsReward d.committed d.pid d.receipt.key).2.2.1
    rw [gone] at size
    exact absurd size (by decide)
  have was : IsReward d.c d.pid cfg := by
    by_cases isConfig : cfg = d.config.key
    · exact isConfig ▸ allowed.config
    exact (out.reward (free cfg isConfig notReceipt)).1.mp reward
  have funds := start.funds was
  obtain ⟨auth, isAuth, heldV, heldE⟩ := funds.accounts
  have after : rewardAt d.committed d.config.key = d.config.after := by
    unfold rewardAt
    rw [configNow]
    rfl
  have before : rewardAt d.c d.config.key = d.config.before := rfl
  -- only the reward of the claim can have paid from an account that the reward's address holds
  have source : d.pay ≠ 0 → ∀ mint, Held (d.c.acctOrEmpty d.vault.key) mint auth → d.config.key = cfg := by
    intro some_ mint held
    have moved := ClaimQuote.tokensArrive d ok some_
    have key : auth = d.authority.key := by
      rcases moved.allowed with owner | ⟨delegate, -⟩
      · exact held.owner.symm.trans owner
      · exact absurd (held.noDelegate.symm.trans delegate) (by decide)
    rcases paid_by d ok some_ with signed | derived
    · exact absurd (key ▸ signed) (quiet auth isAuth)
    refine start.alone was _ _ allowed.config ?_ isAuth
    unfold IsAuthority
    rw [LeanSVM.Verify.DslPdaQuery.pdaMatchesBytes_eq_true_iff]
    have offCurve := ((LeanSVM.Verify.DslPdaQuery.pdaMatchesBytes_eq_true_iff ..).mp isAuth).2
    refine ⟨?_, offCurve⟩
    rw [before, key]
    have flat : LeanSVM.Verify.DslPdaQuery.flattenSeedBytes [⟨⟨u32ToLeBytes TAG_REW_AUTH⟩⟩,
        ⟨⟨pubkeyToBytes d.config.key⟩⟩, ⟨⟨[d.config.before.pdaBump]⟩⟩] =
        pda3SeedsBytes TAG_REW_AUTH d.config.key d.config.before.pdaBump := by
      simp [LeanSVM.Verify.DslPdaQuery.flattenSeedBytes, pda3SeedsBytes]
    rw [flat]
    exact derived
  -- a token account that the reward's address holds only grows, unless it is this reward's vault that pays
  have tokens : ∀ k mint, Held (d.c.acctOrEmpty k) mint auth → (d.pay ≠ 0 → k ≠ d.vault.key) →
      Grows m (d.c.acctOrEmpty k) (d.committed.acctOrEmpty k) := by
    intro k mint held notSource
    by_cases isBidder : k = d.bidder.key
    · subst isBidder
      have alive : d.bidder.new.lamports ≠ 0 := fun zero => by
        have more := closes.2.1
        have funded : d.receipt.old.lamports ≠ 0 := allowed.receipt.1.1
        rw [zero] at more
        change 0 = _ at more
        exact funded (UInt64.toNat_inj.mp (by
          change _ = 0
          omega))
      have now : d.committed.acctOrEmpty d.bidder.key = d.bidder.new := (d.after_survivor ok alive).symm
      refine .lamports (l := d.bidder.new.lamports) (now.trans closes.2.2) ?_
      have more := closes.2.1
      change d.bidder.old.lamports.toNat ≤ _
      omega
    have listedIn : d.committed.acctOrEmpty k ≠ d.c.acctOrEmpty k → d.pay ≠ 0 ∧ k = d.bidderTok.key := by
      intro changed
      by_cases listed : k ∈ [d.config.key, d.receipt.key, d.bidder.key] ++
          if d.pay = 0 then [] else [d.vault.key, d.bidderTok.key]
      case neg => exact absurd (ClaimQuote.nothingElseChanges d ok k listed) changed
      rcases List.mem_append.mp listed with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h
        · exact absurd h (outside_keys held start.program allowed.config.2.1)
        · exact absurd h (outside_keys held start.program allowed.receipt.1.2.1)
        · exact absurd h isBidder
      split at h
      · exact nomatch h
      next some_ =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · exact absurd h (notSource some_)
        · exact ⟨some_, h⟩
    by_cases unchanged : d.committed.acctOrEmpty k = d.c.acctOrEmpty k
    · exact .same unchanged
    obtain ⟨some_, isDest⟩ := listedIn unchanged
    subst isDest
    have moved := ClaimQuote.tokensArrive d ok some_
    have arrived := moved.arrived
    have paid : (d.c.acctOrEmpty d.bidderTok.key).lamports.toNat ≤
        (d.committed.acctOrEmpty d.bidderTok.key).lamports.toNat := by
      by_cases native : (d.c.acctOrEmpty d.vault.key).splIsNative = 0
      · exact Nat.le_of_eq (congrArg UInt64.toNat (moved.unwrapped native)).symm
      · have more := (moved.wrapped native).2
        omega
    exact .balance moved.destinationBytes (by omega) paid
  by_cases mine : d.config.key = cfg
  case neg =>
    have notConfig : cfg ≠ d.config.key := Ne.symm mine
    have record := out.reward (free cfg notConfig notReceipt)
    have notSource : ∀ k mint, Held (d.c.acctOrEmpty k) mint auth → d.pay ≠ 0 → k ≠ d.vault.key :=
      fun k mint held some_ same => mine (source some_ mint (same ▸ held))
    refine funds.mono (record.2 was) (fun e isE _ _ => ?_) (tokens _ _ heldV (notSource _ _ heldV))
      (tokens _ _ heldE (notSource _ _ heldE))
    have notRec : e ≠ d.receipt.key := fun h => by
      have size := (h ▸ isE : IsEpoch d.committed d.pid d.receipt.key).2.2.1
      rw [gone] at size
      exact absurd size (by decide)
    by_cases isConfig : e = d.config.key
    · subst isConfig
      have is : IsRecord (d.committed.acctOrEmpty d.config.key) d.pid Rec.Reward.size Rec.Reward.marker := by
        rw [configNow]
        exact owes.2.2
      exact absurd (one_kind isE is) (by decide)
    have at_ := out.epoch (free e isConfig notRec)
    exact ⟨at_.1.mp isE, at_.2 (at_.1.mp isE)⟩
  subst mine
  have sound := start.sound was
  rw [before] at sound
  have vaultIs : (rewardAt d.c d.config.key).quoteVault = d.vault.key := allowed.accounts.1.symm
  have vaultNow : Held (d.committed.acctOrEmpty d.vault.key) (rewardAt d.c d.config.key).quoteMint auth ∧
      (d.committed.acctOrEmpty d.vault.key).splAmount.toNat + d.pay =
        (d.c.acctOrEmpty d.vault.key).splAmount.toNat ∧
      (d.committed.acctOrEmpty d.vault.key).splIsNative = 0 := by
    have plain := funds.vaultPlain
    rw [vaultIs] at heldV plain
    by_cases none : d.pay = 0
    · have same : d.committed.acctOrEmpty d.vault.key = d.c.acctOrEmpty d.vault.key := by
        refine ClaimQuote.nothingElseChanges d ok _ fun listed => ?_
        rw [ite_eq_left none, List.append_nil] at listed
        simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
        rcases listed with h | h | h
        · exact outside_keys heldV start.program allowed.config.2.1 h
        · exact outside_keys heldV start.program allowed.receipt.1.2.1 h
        · have apart : d.vault.key ≠ d.bidder.key := d.apart_of_distinct allowed.count allowed.distinct
            (i := Claim.vault) (j := Claim.bidder) (by decide)
          exact apart h
      rw [same, none]
      exact ⟨heldV, rfl, plain⟩
    have moved := ClaimQuote.tokensArrive d ok none
    have small : (UInt64.ofNat d.pay).toNat = d.pay := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
      exact Nat.lt_of_le_of_lt allowed.owed.2 (UInt64.toNat_lt _)
    have left_ := moved.left
    rw [small] at left_
    have only := moved.sourceByOwner heldV.noDelegate
    have lives : (d.committed.acctOrEmpty d.vault.key).lamports ≠ 0 := fun zero =>
      heldV.live ((only.2.2.1 plain).symm.trans zero)
    have kept := heldV.balance only lives
    exact ⟨kept.1, left_, kept.2.trans plain⟩
  have escrow : Grows m (d.c.acctOrEmpty (rewardAt d.c d.config.key).targetEscrow)
      (d.committed.acctOrEmpty (rewardAt d.c d.config.key).targetEscrow) :=
    tokens _ _ heldE fun _ same => sound.quoteVault (same.trans allowed.accounts.1)
  obtain ⟨newE, moreE, paidE, markE⟩ := escrow _ _ heldE
  have activeSame : (rewardAt d.committed d.config.key).activeQuote = (rewardAt d.c d.config.key).activeQuote := by
    rw [after, owes.1]
    rfl
  have targetSame : (rewardAt d.committed d.config.key).targetMint = (rewardAt d.c d.config.key).targetMint ∧
      (rewardAt d.committed d.config.key).targetEscrow = (rewardAt d.c d.config.key).targetEscrow := by
    rw [after, owes.1]
    exact ⟨rfl, rfl⟩
  have old (e : Pubkey) (isE : IsEpoch d.committed d.pid e) :
      IsEpoch d.c d.pid e ∧ epochAt d.committed e = epochAt d.c e := by
    have notRec : e ≠ d.receipt.key := fun h => by
      have size := (h ▸ isE : IsEpoch d.committed d.pid d.receipt.key).2.2.1
      rw [gone] at size
      exact absurd size (by decide)
    have notConf : e ≠ d.config.key := fun h => by
      have is : IsRecord (d.committed.acctOrEmpty d.config.key) d.pid Rec.Reward.size Rec.Reward.marker := by
        rw [configNow]
        exact owes.2.2
      exact absurd (one_kind (h ▸ isE : IsEpoch d.committed d.pid d.config.key) is) (by decide)
    have at_ := out.epoch (free e notConf notRec)
    exact ⟨at_.1.mp isE, at_.2 (at_.1.mp isE)⟩
  refine ⟨⟨auth, ?_, ?_, ?_⟩, ?_, ?_, ?_, fun e isE ofCfg open_ => ?_, fun sol => ?_,
    fun e isE ofCfg open_ sol => ?_⟩
  · unfold IsAuthority at isAuth ⊢
    rw [after, owes.1]
    exact isAuth
  · rw [after, owes.1]
    change Held (d.committed.acctOrEmpty (rewardAt d.c d.config.key).quoteVault) _ auth
    rw [vaultIs]
    exact vaultNow.1
  · rw [after, owes.1]
    exact newE
  · rw [after, owes.1]
    change (d.committed.acctOrEmpty (rewardAt d.c d.config.key).quoteVault).splIsNative = 0
    rw [vaultIs]
    exact vaultNow.2.2
  · rw [targetSame.1, targetSame.2, markE]
    exact funds.escrowKind
  · have owed := funds.owed
    have left_ := vaultNow.2.1
    unfold vaultHolds at owed ⊢
    have vaultSame : (rewardAt d.committed d.config.key).quoteVault = d.vault.key := by
      rw [after, owes.1]
      exact vaultIs
    have rolled : (rewardAt d.committed d.config.key).rollover = d.config.before.rollover := by
      rw [after, owes.1]
    have pending : (rewardAt d.committed d.config.key).pendingClaims.toNat =
        d.config.before.pendingClaims.toNat - d.pay := by
      have small : (UInt64.ofNat d.pay).toNat = d.pay := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
        exact Nat.lt_of_le_of_lt allowed.owed.2 (UInt64.toNat_lt _)
      have le : UInt64.ofNat d.pay ≤ d.config.before.pendingClaims :=
        UInt64.le_iff_toNat_le.mpr (by
        rw [small]
        exact allowed.owed.2)
      rw [after, owes.1]
      change (d.config.before.pendingClaims - UInt64.ofNat d.pay).toNat = _
      rw [UInt64.toNat_sub_of_le _ _ le, small]
    rw [vaultSame, rolled, pending, activeSame]
    rw [vaultIs, before] at owed
    rw [before]
    have enough := allowed.owed.2
    omega
  · obtain ⟨before_, at_⟩ := old e isE
    rw [at_] at ofCfg open_ ⊢
    have was_ := funds.bids e before_ ofCfg open_
    rw [activeSame]
    refine ⟨?_, was_.2⟩
    unfold escrowHolds at was_ ⊢
    rw [targetSame.2]
    refine moreE.covers was_.1 fun native => ?_
    exact (funds.sol e before_ ofCfg open_ (funds.escrowKind.mp native)).2
  · rw [targetSame.1] at sol
    rw [targetSame.2]
    exact Nat.le_trans (funds.backing sol) paidE
  · obtain ⟨before_, at_⟩ := old e isE
    rw [at_] at ofCfg open_ ⊢
    rw [targetSame.1] at sol
    rw [targetSame.2]
    have old_ := funds.sol e before_ ofCfg open_ sol
    exact ⟨Nat.lt_of_lt_of_le old_.1 paidE, Nat.le_trans old_.2 paidE⟩

end Percolator.Reward.Proofs.History
