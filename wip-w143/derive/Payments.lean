import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Audit.PayIn
import Percolator.Core.Audit.ClaimReward
import Percolator.Core.Audit.Deposit
import Percolator.Core.Audit.Pots
import Percolator.Core.Audit.Withdraw

/-! The old sentences of Ops 6, 8, 24, 9, 25 and 21, restated over the new calls, from the new promises alone.
wmain's file, adapted to `core-landing` 592cc254: the transfer is now said of the chain right after the instruction, so the
old wording about the chain at the end needs `FundedTransfer`, as it did before. -/
set_option autoImplicit false

namespace OldFromNew
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Payment

/-- One SPL transfer, in the old words (balances) from the new ones. -/
theorem balances {c c' : Chain} {mint src dst auth : Pubkey} {amt : UInt64}
    (t : LeanSVM.Verify.Transferred c c' mint src dst auth amt) :
    tokens c' dst = tokens c dst + amt.toNat ∧ tokens c' src + amt.toNat = tokens c src := by
  have s : (c'.acctOrEmpty src).owner = splTokenProgId := t.sourceBytes.1.trans t.source.1
  have d : (c'.acctOrEmpty dst).owner = splTokenProgId := t.destinationBytes.1.trans t.destination.1
  unfold tokens
  simp only [s, d, t.source.1, t.destination.1, true_or, ite_true]
  exact ⟨t.arrived, t.left⟩

section PayIn
open Percolator.Core.Audit.PayIn Percolator.Core.Impl.Deposit
variable (P : PayIn.Promises) {kind : PayIn.Goal} (d : PayIn.Call kind)
include P

theorem dep_tokensArrive (ok : d.ok) : 0 < d.amount ∧
    d.vault.key = d.dex.before.vaultPda ∧ d.mint.key = d.dex.before.quoteMint ∧ d.token.key = splTokenProgId ∧
    (∀ k ∈ [d.vault.key, d.source.key], LeanSVM.Verify.IsTokenAccount d.c d.dex.before.quoteMint k) ∧
    (FundedTransfer d.source.old d.vault.old d.amount →
      tokens d.after d.vault.key = tokens d.c d.vault.key + d.amount.toNat ∧
      tokens d.after d.source.key + d.amount.toNat = tokens d.c d.source.key) := by
  obtain ⟨only, -, -, -, arrive, -, -⟩ := P
  obtain ⟨-, -, -, -, -, -, -, -, -, vault, mint, token, -, -, pos, -⟩ := only.1 kind d ok
  obtain ⟨isS, isV, -, moved⟩ := arrive kind d ok
  refine ⟨pos, vault, mint, token, ?_, fun f => balances (d.transferredFunded ok moved f)⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨isV, isS⟩

theorem dep_goalGetsIt (ok : d.ok) :
    IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧ kind.Takes d.goal.old d.pid d.dex.key ∧
    (kind.holds d.goal.old.data).toNat + d.amount.toNat < 2 ^ 64 ∧
    kind.Got d.goal.old.data (d.after.acctOrEmpty d.goal.key).data d.amount ∧
    (kind = .portfolio → ∀ j < MAX_LEGS.toNat,
      positionIn (d.after.acctOrEmpty d.goal.key).data j =
        positionIn (d.c.acctOrEmpty d.goal.key).data j) := by
  obtain ⟨only, -, gets, -⟩ := P
  obtain ⟨-, -, -, -, -, -, isDex, takes, -, -, -, -, -, -, -, room⟩ := only.1 kind d ok
  obtain ⟨got, -, -, legs⟩ := gets kind d ok
  exact ⟨isDex, takes, room, got, legs⟩

theorem dep_onlyWithPermission (ok : d.ok) : d.payer.key ∈ d.sg ∧
    (d.source.old.splOwner = d.payer.key ∨ (d.source.old.splDelegateOpt = 1 ∧
      d.source.old.splDelegateKey = d.payer.key ∧ d.amount.toNat ≤ d.source.old.splAllowance.toNat)) := by
  obtain ⟨only, -, -, -, arrive, -, -⟩ := P
  obtain ⟨-, -, -, -, -, -, -, -, signed, -⟩ := only.1 kind d ok
  exact ⟨signed, (arrive kind d ok).2.2.1⟩

theorem dep_nothingElse (ok : d.ok) :
    (∀ k, k ∉ [d.goal.key, d.source.key, d.vault.key] → d.after.acctOrEmpty k = d.c.acctOrEmpty k) ∧
    d.goal.writable ∧ d.source.writable ∧ d.vault.writable ∧
    (FundedTransfer d.source.old d.vault.old d.amount →
      (d.after.acctOrEmpty d.goal.key).owner = d.pid ∧
      (d.after.acctOrEmpty d.goal.key).lamports = (d.c.acctOrEmpty d.goal.key).lamports ∧
      (d.after.acctOrEmpty d.goal.key).data.size = (d.c.acctOrEmpty d.goal.key).data.size ∧
      LeanSVM.Verify.OnlyBalance (d.c.acctOrEmpty d.vault.key) (d.after.acctOrEmpty d.vault.key) ∧
      LeanSVM.Verify.OnlyBytes 64 129 (d.c.acctOrEmpty d.source.key) (d.after.acctOrEmpty d.source.key) ∧
      ((d.c.acctOrEmpty d.source.key).splDelegateOpt = 0 →
        LeanSVM.Verify.OnlyBalance (d.c.acctOrEmpty d.source.key) (d.after.acctOrEmpty d.source.key))) := by
  obtain ⟨only, -, gets, frame, arrive, -, -⟩ := P
  obtain ⟨-, -, -, wg, ws, wv, -, takes, -⟩ := only.1 kind d ok
  obtain ⟨-, data, -⟩ := gets kind d ok
  obtain ⟨others, -⟩ := frame kind d ok
  refine ⟨fun k out => d.after_of_onlyChanges ok others out, wg, ws, wv, fun f => ?_⟩
  have t := d.transferredFunded ok (arrive kind d ok).2.2.2 f
  have owner : d.goal.old.owner = d.pid := by
    cases kind
    all_goals exact takes.1.2.1
  have same : d.goal.new = { d.goal.old with data := d.goal.new.data } := data.2.1
  exact ⟨(congrArg (·.owner) same).trans owner, congrArg (·.lamports) same, data.2.2, t.destinationBytes,
    t.sourceBytes, t.sourceByOwner⟩

theorem dep_refused (no : ¬ d.ok) : d.after = d.c := d.refused no

/-- Old `Ready`, with what `funded` gave it. Seven accounts exactly. -/
theorem dep_works (seven : d.metas.length = Deposit.count) (usual : LocalTxSetup d.c d.metas d.sg d.ix d.pid)
    (data : 9 ≤ d.ix.size ∧ 0 < d.amount)
    (writable : d.goal.writable ∧ d.source.writable ∧ d.vault.writable)
    (genuine : IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧ kind.Takes d.goal.old d.pid d.dex.key)
    (tokens_ : d.vault.key = d.dex.before.vaultPda ∧ d.mint.key = d.dex.before.quoteMint ∧
      d.token.key = splTokenProgId)
    (signed : d.payer.key ∈ d.sg) (funded : d.source.old.lamports ≠ 0 ∧ d.vault.old.lamports ≠ 0)
    (transfer : SplTransferFacts d.source.old d.mint.old d.vault.old d.mint.key d.payer.key d.amount
      d.dex.before.decimals)
    (room : (kind.holds d.goal.old.data).toNat + d.amount.toNat < 2 ^ 64) : d.ok := by
  obtain ⟨-, works, -⟩ := P
  exact works kind d ⟨seven, usual.keys, data.1, writable.1, writable.2.1, writable.2.2, genuine.1, genuine.2, signed,
    tokens_.1, tokens_.2.1, tokens_.2.2, funded.1, funded.2, data.2, room⟩ transfer usual

theorem dep_money (ok : d.ok) (f : FundedTransfer d.source.old d.vault.old d.amount) :
    MoneyBooked d.pid d.dex.key d.vault.key [d.goal.key] d.c d.after ∧
    ∀ dex vault, dex ≠ d.dex.key → vault ≠ d.vault.key → Locked d.c d.pid d.sg vault →
      MoneyBooked d.pid dex vault [] d.c d.after := by
  obtain ⟨-, -, -, -, -, money, -⟩ := P
  exact money kind d ok f

end PayIn

section Pots
open Percolator.Core.Audit.PotPayout Percolator.Core.Impl.PotPayout
variable (P : PotPayout.Promises) {pot : PotPayout.Pot} (d : PotPayout.Call pot)
include P

theorem pot_key (ok : d.ok) : pot.key d.mkt.before = d.auth.key ∧ d.auth.key ∈ d.sg ∧
    pot.key d.mkt.before ≠ Pubkey.zero := by
  obtain ⟨-, -, -, -, -, -, -, -, -, key, signed, named, -⟩ := P.1.1 pot d ok
  exact ⟨key, signed, named⟩

theorem pot_tokensArrive (ok : d.ok) :
    d.vault.key = d.dex.before.vaultPda ∧ d.mint.key = d.dex.before.quoteMint ∧ d.token.key = splTokenProgId ∧
    (∀ k ∈ [d.vault.key, d.dest.key], LeanSVM.Verify.IsTokenAccount d.c d.dex.before.quoteMint k) ∧
    (FundedTransfer d.vault.old d.dest.old d.amount →
      tokens d.after d.dest.key = tokens d.c d.dest.key + d.amount.toNat ∧
      tokens d.after d.vault.key + d.amount.toNat = tokens d.c d.vault.key) := by
  obtain ⟨only, -, -, -, arrive, -, -⟩ := P
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, vault, mint, token, -⟩ := only.1 pot d ok
  obtain ⟨isV, isD, moved⟩ := arrive pot d ok
  refine ⟨vault, mint, token, ?_, fun f => balances (d.transferredFunded ok moved f)⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨isV, isD⟩

theorem pot_onlyThisPotPays (ok : d.ok) :
    IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧ IsRecord d.mkt.old d.pid Rec.Market.size Rec.Market.marker ∧
    d.mkt.before.dex = d.dex.key ∧ 0 < d.amount ∧ d.amount ≤ pot.held d.mkt.before ∧
    d.mkt.after = pot.take d.mkt.before d.amount := by
  obtain ⟨only, -, pays, -⟩ := P
  obtain ⟨-, -, -, -, -, -, isDex, isMkt, dexIs, -, -, -, -, -, -, -, -, pos, enough⟩ := only.1 pot d ok
  exact ⟨isDex, isMkt, dexIs, pos, enough, (pays pot d ok).1⟩

theorem pot_nothingElse (ok : d.ok) :
    (∀ k, k ∉ [d.mkt.key, d.dest.key, d.vault.key] → d.after.acctOrEmpty k = d.c.acctOrEmpty k) ∧
    d.mkt.writable ∧ d.dest.writable ∧ d.vault.writable ∧
    (FundedTransfer d.vault.old d.dest.old d.amount →
      (d.after.acctOrEmpty d.mkt.key).owner = d.pid ∧
      (d.after.acctOrEmpty d.mkt.key).lamports = (d.c.acctOrEmpty d.mkt.key).lamports ∧
      LeanSVM.Verify.OnlyBalance (d.c.acctOrEmpty d.dest.key) (d.after.acctOrEmpty d.dest.key) ∧
      LeanSVM.Verify.OnlyBytes 64 129 (d.c.acctOrEmpty d.vault.key) (d.after.acctOrEmpty d.vault.key) ∧
      ((d.c.acctOrEmpty d.vault.key).splDelegateOpt = 0 →
        LeanSVM.Verify.OnlyBalance (d.c.acctOrEmpty d.vault.key) (d.after.acctOrEmpty d.vault.key))) := by
  obtain ⟨only, -, pays, frame, arrive, -, -⟩ := P
  obtain ⟨-, -, -, wm, wd, wv, -, isMkt, -⟩ := only.1 pot d ok
  obtain ⟨others, -⟩ := frame pot d ok
  refine ⟨fun k out => d.after_of_onlyChanges ok others out, wm, wd, wv, fun f => ?_⟩
  have t := d.transferredFunded ok (arrive pot d ok).2.2 f
  have data := (pays pot d ok).2.1
  have same : d.mkt.new = { d.mkt.old with data := d.mkt.new.data } := data.2.1
  exact ⟨(congrArg (·.owner) same).trans isMkt.2.1, congrArg (·.lamports) same, t.destinationBytes, t.sourceBytes,
    t.sourceByOwner⟩

theorem pot_refused (no : ¬ d.ok) : d.after = d.c := d.refused no

/-- Old `Ready` (`PayoutWorks`), with the lamports of the two token accounts. Seven accounts exactly. -/
theorem pot_works (seven : d.metas.length = PotPayout.count) (distinct : d.Distinct)
    (usual : LocalTxSetup d.c d.metas d.sg d.ix d.pid) (data : 9 ≤ d.ix.size ∧ 0 < d.amount)
    (writable : d.mkt.writable ∧ d.dest.writable ∧ d.vault.writable)
    (genuine : IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧
      IsRecord d.mkt.old d.pid Rec.Market.size Rec.Market.marker ∧ d.mkt.before.dex = d.dex.key)
    (tokens_ : d.vault.key = d.dex.before.vaultPda ∧ d.mint.key = d.dex.before.quoteMint ∧
      d.token.key = splTokenProgId)
    (yours : pot.key d.mkt.before = d.auth.key ∧ d.auth.key ∈ d.sg ∧ d.auth.key ≠ Pubkey.zero)
    (funded : d.dest.old.lamports ≠ 0 ∧ d.vault.old.lamports ≠ 0) (there : d.amount ≤ pot.held d.mkt.before)
    (ready : d.TokensReady) : d.ok := by
  obtain ⟨-, works, -⟩ := P
  exact works pot d ⟨seven, distinct, data.1, writable.1, writable.2.1, writable.2.2, genuine.1, genuine.2.1,
    genuine.2.2, yours.1, yours.2.1, yours.1 ▸ yours.2.2, tokens_.1, tokens_.2.1, tokens_.2.2, funded.1, funded.2,
    data.2, there⟩ ready usual

theorem pot_money (ok : d.ok) (f : FundedTransfer d.vault.old d.dest.old d.amount) :
    MoneyBooked d.pid d.dex.key d.vault.key [d.mkt.key] d.c d.after := by
  obtain ⟨-, -, -, -, -, money, -⟩ := P
  exact (money pot d ok f).1

/-- Old `NoTraderPays`: no portfolio changes. -/
theorem pot_noTraderPays (ok : d.ok) (k : Pubkey) (size : (d.c.acctOrEmpty k).data.size = Rec.Portfolio.accountSize.toNat) :
    d.after.acctOrEmpty k = d.c.acctOrEmpty k := by
  obtain ⟨only, -, -, frame, arrive, -, -⟩ := P
  obtain ⟨-, -, -, -, -, -, -, isMkt, -⟩ := only.1 pot d ok
  obtain ⟨isV, isD, -⟩ := arrive pot d ok
  refine d.after_of_onlyChanges ok (frame pot d ok).1 ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have h : (d.c.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := isMkt.2.2.1
    rw [← e, size] at h
    exact absurd h (by decide)
  · have h := isD.2.1
    rw [← e, size] at h
    exact absurd h (by decide)
  · have h := isV.2.1
    rw [← e, size] at h
    exact absurd h (by decide)

/-- `MktInsStepLaw` and `MktBufStepLaw`, the case that the key signed: a withdrawal of the insurance key changes neither
what is lent nor the buffer, one of the buffer key changes neither the insurance nor what is lent. The status stays. -/
theorem pot_keeps_the_rest (ok : d.ok) :
    d.mkt.after.insFronted = d.mkt.before.insFronted ∧ d.mkt.after.status = d.mkt.before.status ∧
    (pot = .insurance → d.mkt.after.buffer = d.mkt.before.buffer) ∧
    (pot = .buffer → d.mkt.after.insurance = d.mkt.before.insurance) := by
  rw [(P.2.2.1 pot d ok).1]
  cases pot
  all_goals exact ⟨rfl, rfl, by simp [Pot.take], by simp [Pot.take]⟩

end Pots

section Claim
open Percolator.Core.Audit.ClaimReward Percolator.Core.Impl.ClaimReward
variable (P : ClaimReward.Promises) (d : ClaimReward.Call)
include P

/-- The named conditions and the market's book of the old `ClaimRewardBooksAndAuth`. -/
theorem claim_books (ok : d.ok) : 0 < d.amount ∧ d.mkt.before.dex = d.dex.key ∧
    d.mkt.before.rewardRecipient ≠ Pubkey.zero ∧ d.mkt.before.rewardRecipient = d.auth.key ∧
    d.amount ≤ d.mkt.before.rewardAccrued ∧ d.auth.key ∈ d.sg ∧
    d.vault.key = d.dex.before.vaultPda ∧ d.mint.key = d.dex.before.quoteMint ∧
    d.mkt.after = { d.mkt.before with rewardAccrued := d.mkt.before.rewardAccrued - d.amount } := by
  obtain ⟨only, -, pays, -⟩ := P
  obtain ⟨-, -, -, -, -, -, -, -, dexIs, recipient, signed, named, vault, mint, -, -, -, pos, enough⟩ := only.1 d ok
  exact ⟨pos, dexIs, named, recipient, enough, signed, vault, mint, (pays d ok).1⟩

/-- The old `ClaimRewardRejectsUnauthorized`. -/
theorem claim_rejects (bad : d.auth.key ∉ d.sg ∨ d.mkt.before.rewardRecipient = Pubkey.zero ∨
      d.mkt.before.rewardRecipient ≠ d.auth.key ∨ d.amount = 0 ∨ d.mkt.before.rewardAccrued < d.amount) :
    ¬ d.ok ∧ d.after = d.c := by
  have no : ¬ d.ok := fun ok => by
    obtain ⟨only, -⟩ := P
    obtain ⟨-, -, -, -, -, -, -, -, -, recipient, signed, named, -, -, -, -, -, pos, enough⟩ := only.1 d ok
    rcases bad with h | h | h | h | h
    · exact h signed
    · exact named h
    · exact h recipient
    · rw [h] at pos
      exact absurd pos (by decide)
    · exact absurd enough (UInt64.not_le.mpr h)
  exact ⟨no, d.refused no⟩

/-- The frame and the token flow of the old sentence. -/
theorem claim_flow (ok : d.ok) (f : FundedTransfer d.vault.old d.dest.old d.amount) :
    (∀ k, k ∉ [d.mkt.key, d.dest.key, d.vault.key] → d.after.acctOrEmpty k = d.c.acctOrEmpty k) ∧
    tokens d.after d.dest.key = tokens d.c d.dest.key + d.amount.toNat ∧
    tokens d.after d.vault.key + d.amount.toNat = tokens d.c d.vault.key := by
  obtain ⟨-, -, -, frame, arrive, -, -⟩ := P
  exact ⟨fun k out => d.after_of_onlyChanges ok (frame d ok).1 out, balances (d.transferredFunded ok (arrive d ok).2.2 f)⟩

/-- The old forward direction, in the new words. Seven accounts exactly. -/
theorem claim_works (a : d.Allowed) (ready : d.TokensReady) (usual : LocalTxSetup d.c d.metas d.sg d.ix d.pid) :
    d.ok := by
  obtain ⟨-, works, -⟩ := P
  exact works d a ready usual

end Claim
#print axioms dep_nothingElse
#print axioms dep_works
#print axioms pot_nothingElse
#print axioms pot_works
#print axioms claim_flow
#print axioms pot_keeps_the_rest
end OldFromNew
