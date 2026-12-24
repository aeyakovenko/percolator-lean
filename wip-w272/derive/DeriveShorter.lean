import Percolator.Insurance.Proofs.InsuranceAll

/-! The sentences that left the Insurance pages when they were made shorter, with their old text (namespace `Old`), from
the pages as they are now. The command at the end lists which sentences of the pages each proof rests on. -/
set_option autoImplicit false
namespace DeriveShorter.Old
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec
open Percolator.Insurance Percolator.Insurance.Audit
open Percolator.Insurance.Audit.ShareValue Percolator.Core.Audit

/-- The key that a market names for this kind of pool. -/
def keyIn (kind : PoolKind) (m : Percolator.Rec.Market) : Pubkey :=
  match kind with | .insurance => m.insuranceAuth | .buffer => m.bufferAuth


namespace Withdraw
variable {kind : PoolKind} (d : Audit.Withdraw kind)
/-- Core accepts this payment. The real Core (`Core/Audit/PotPayout.lean`) does when the market names this pool as the
    key of its insurance or buffer, the mint and the vault are those of the dex, the receiving account is one for that
    mint, neither of the two is frozen, and the vault holds enough. It asks nothing about the state of the market. (That
    page leaves out wrapped SOL, which `InitPool` refuses.)
    Here for any program: when it is asked, the pool and the receipt have their new data, of the same length, and
    everything else is as it was. The accounts that Core may write to are not programs. -/
def CoreAccepts : Prop :=
  (∀ a ∈ [d.mkt.old, d.dest.old, d.vault.old], a.executable = false) ∧
  ∀ c₁ : Chain, (∀ k, k ≠ d.pool.key → k ≠ d.receipt.key → c₁.acctOrEmpty k = d.c.acctOrEmpty k) →
    (∀ k, c₁.acctOrEmpty k = { d.c.acctOrEmpty k with data := (c₁.acctOrEmpty k).data } ∧
      (c₁.acctOrEmpty k).data.size = (d.c.acctOrEmpty k).data.size) →
    Accepts d.cpi d.core.key d.request d.asked c₁

/-- What the real Core asks of this payment and `Allowed` does not say. The market and the dex are live records of
    Core, and the market names this pool. The mint and the vault are those of the dex, the receiving account exists, the
    token accounts are in order and the vault holds the payout. None of the three accounts that Core may write to is a
    program, this program is not the token program, and no account is larger than Solana allows. -/
def CoreWouldPay : Prop :=
  let m := d.mkt.before
  let dex := Percolator.Rec.Dex.readBytes d.dex.old.data
  IsRecord d.dex.old d.core.key Percolator.Rec.Dex.size Percolator.Rec.Dex.marker ∧
  IsRecord d.mkt.old d.core.key Percolator.Rec.Market.size Percolator.Rec.Market.marker ∧
  m.dex = d.dex.key ∧ keyIn kind m = d.pool.key ∧ d.pool.key ≠ Pubkey.zero ∧
  d.vault.key = dex.vaultPda ∧ d.mint.key = dex.quoteMint ∧ d.dest.old.lamports ≠ 0 ∧ d.vault.old.lamports ≠ 0 ∧
  Percolator.Core.Audit.Payment.VaultReady d.core.key d.dex.key dex.vaultBump dex.decimals d.vault.old d.mint.old
    d.dest.old d.vault.key d.mint.key (UInt64.ofNat d.payout) ∧
  (∀ a ∈ [d.mkt.old, d.dest.old, d.vault.old], a.executable = false) ∧ d.pid ≠ splTokenProgId ∧
  ∀ a ∈ d.asked, (d.c.acctOrEmpty a.1).data.size ≤ MAX_PERMITTED_DATA_LENGTH

/-- ASSUMED about Solana, and only for 1b: a call of the real Core that would succeed does succeed
    (`AnswersIfRuns`), on every chain that Core may be shown: the pool and the receipt have other data. -/
def CoreAnswers : Prop :=
  ∀ c₁ : Chain, (∀ k, k ≠ d.pool.key → k ≠ d.receipt.key → c₁.acctOrEmpty k = d.c.acctOrEmpty k) →
    (∀ k, c₁.acctOrEmpty k = { d.c.acctOrEmpty k with data := (c₁.acctOrEmpty k).data } ∧
      (c₁.acctOrEmpty k).data.size = (d.c.acctOrEmpty k).data.size) →
    AnswersIfRuns d.cpi d.pid d.core.key Percolator.Core.program d.request d.asked c₁
end Withdraw

/-- 1. Only the owner can withdraw, and only when it is allowed. So shares are never given up for nothing. When it is
    allowed and Core accepts, it succeeds. -/
def Withdraw.OnlyAndAlwaysIfAllowed : Prop := Audit.Withdraw.ExactlyThisManyAccounts ∧
  ∀ {kind} (d : Audit.Withdraw kind), (d.ok → d.Allowed) ∧ (d.Allowed → Withdraw.CoreAccepts d → d.ok)

/-- 1b. If Core is the real one, its own visible conditions are enough: it is a live market that names this pool,
    there is enough in it, the token accounts are in order. Then an allowed withdrawal succeeds. Nothing is assumed
    about what Core answers, only that Solana runs a call that would succeed. -/
def Withdraw.SucceedsWithTheRealCore : Prop := ∀ {kind} (d : Audit.Withdraw kind),
  d.Allowed → Withdraw.CoreWouldPay d → Withdraw.CoreAnswers d → d.ok

/-- 5. Those who stay do not lose: when the payout is taken from the cash (8), the cash for each share is not lower than
    before. -/
def Withdraw.OthersDoNotLose : Prop := ∀ {kind} (d : Audit.Withdraw kind), d.ok →
  d.payout ≤ d.cash ∧ d.cash * (d.total - d.shares) ≤ (d.cash - d.payout) * d.total

/-- 6. Only five accounts change: the pool and the receipt, and the three that Core may write to, so the market, the
    receiving account and the vault. If one of those three belonged to this program, its data and owner would stay, and
    it would have no fewer lamports. This holds whatever program is in Core's place. -/
def Withdraw.NothingElse : Prop := ∀ {kind} (d : Audit.Withdraw kind), d.ok →
  d.OnlyChanges [d.pool.key, d.receipt.key, d.mkt.key, d.dest.key, d.vault.key] ∧
  ∀ k, k ≠ d.pool.key → k ≠ d.receipt.key →
    let old := d.c.acctOrEmpty k
    let new := d.committed.acctOrEmpty k
    old.owner = d.pid → new = { old with lamports := new.lamports } ∧ old.lamports ≤ new.lamports

/-- The two attempts are by the same owner, on the same accounts, at the same moment. -/
def Withdraw.SameAs {kind} (w : Audit.Withdraw kind) (f : Audit.Forfeit) : Prop :=
  (w.c, w.pid, w.pool.key, w.receipt.key, w.owner.key, w.mkt.key) =
    (f.c, f.pid, f.pool.key, f.receipt.key, f.owner.key, f.mkt.key)

/-- 7. In a pool without a waiting time for withdrawals nobody is stuck. Whoever holds shares, once the time after the
    last deposit is over, can withdraw all of them for at least 1, or forfeit them. There is one exception: insurance is
    lent out, and so much that their part of the rest is less than one unit. `w` and `f` are two well formed attempts,
    `w` for all shares, and Core accepts a payment. (`LiveChain`: no account is stored without lamports. Solana
    guarantees it at the start of a transaction. `Due` asks that the pool has at least the shares of the receipt: over
    any history it does, `SharesAreCovered`.) In a pool with a waiting time, `Forfeit.RequestOrForfeit` takes this
    place. -/
def Withdraw.NobodyIsStuck : Prop := ∀ {kind} (w : Audit.Withdraw kind) (f : Audit.Forfeit), Withdraw.SameAs w f →
  w.WellFormed → f.WellFormed → w.Due → ¬ w.waits → w.shares = w.receipt.before.shares.toNat → w.least = 1 →
  (0 < w.payout → Withdraw.CoreAccepts w) → LiveChain w.c →
  w.ok ∨ f.ok ∨ w.MarketLives ∧ w.payout = 0 ∧ kind = .insurance ∧ w.mkt.before.insFronted ≠ 0

/-- `w` comes after the request `r`: the same receipt, as `r` left it, and the waiting time of the pool is over. -/
def Withdraw.Follows {kind} (w : Audit.Withdraw kind) (r : Request) : Prop :=
  let wait := r.pool.before.withdrawDelaySlots
  (w.pid, w.pool.key, w.receipt.key) = (r.pid, r.pool.key, r.receipt.key) ∧ w.receipt.before = r.receipt.after ∧
  w.pool.before.withdrawDelaySlots = wait ∧ r.c.slot.toNat + wait.toNat ≤ w.c.slot.toNat

/-- 9. A request leads out. Whoever requested shares can withdraw them, all or a part, when the waiting time is over
    (and the time after the last deposit, if that is longer), for any least up to the payout. If the market is gone by
    then, they can be forfeited (`Forfeit`). ASSUMED: the pool has at least the shares of the receipt; over any history
    it does, `SharesAreCovered`.
    This says nothing while the payout is 0. The limit of a request is above 0, as only shares that are worth something
    can be requested (`Request.Allowed`). But the payout can be 0 while money is lent out or after a loss. -/
def Withdraw.ARequestLeadsOut : Prop := ∀ {kind} (r : Request) (w : Audit.Withdraw kind), r.ok → Withdraw.Follows w r →
  w.WellFormed → w.MarketLives → Withdraw.CoreAccepts w → 0 < w.shares → w.shares ≤ r.amount.toNat →
  w.receipt.before.shares.toNat ≤ w.total →
  (w.pool.before.cooldownSlots ≠ 0 →
    w.receipt.before.lastDepositSlot.toNat + w.pool.before.cooldownSlots.toNat ≤ w.c.slot.toNat) →
  0 < w.least → w.least ≤ w.payout → w.ok


namespace Deposit
variable (d : Audit.Deposit)
/-- Core accepts this payment. When it asks, the pool and the receipt have their new data, of the same length, and
    everything else is as it was. The accounts that Core may write to are not programs. -/
def CoreAccepts : Prop :=
  (∀ a ∈ [d.dex.old, d.mkt.old, d.src.old, d.vault.old], a.executable = false) ∧
  ∀ c₁ : Chain, (∀ k, k ≠ d.pool.key → k ≠ d.receipt.key → c₁.acctOrEmpty k = d.c.acctOrEmpty k) →
    (∀ k, c₁.acctOrEmpty k = { d.c.acctOrEmpty k with data := (c₁.acctOrEmpty k).data } ∧
      (c₁.acctOrEmpty k).data.size = (d.c.acctOrEmpty k).data.size) →
    Accepts d.cpi d.core.key d.request d.asked c₁
end Deposit

/-- 1. A deposit succeeds only when it is allowed. When it is allowed and Core accepts, it succeeds. -/
def Deposit.OnlyAndAlwaysIfAllowed : Prop := Audit.Deposit.ExactlyThisManyAccounts ∧
  ∀ d : Audit.Deposit, (d.ok → d.Allowed) ∧ (d.Allowed → Deposit.CoreAccepts d → d.ok)

/-- 6. No other account of this program loses anything: its data and owner stay, and it has no fewer lamports. (A called
    program may give lamports to an account that you pass to it.) -/
def Deposit.NothingElseOfOurs : Prop := ∀ (d : Audit.Deposit) k, d.ok → k ≠ d.pool.key → k ≠ d.receipt.key →
  let old := d.c.acctOrEmpty k
  let new := d.committed.acctOrEmpty k
  old.owner = d.pid → new = { old with lamports := new.lamports } ∧ old.lamports ≤ new.lamports


/-- 1. Exactly these calls succeed. So the pool that the market names can be made, by anybody. -/
def InitPoolCall.OnlyAndAlwaysIfAllowed : Prop :=
  (∀ kind : PoolKind, Attempt.Exactly InsuranceModule.dispatch kind.initOp 7) ∧
  ∀ (kind : PoolKind) (d : InitPoolCall kind), d.OnChain → (d.ok ↔ d.Allowed)

/-- 4. `InitPool` takes nothing from a payer that holds data, so never from a receipt or a pool. -/
def InitPoolCall.TakesNothingFromData : Prop := ∀ (kind : PoolKind) (d : InitPoolCall kind), d.ok →
  d.payer.old.data.size ≠ 0 → d.payer.committed = d.payer.old


def TheKeyStays : Prop := ∀ (ins core : Deployment) (k : Pubkey) (c c' : Chain), Pooled ins core c k →
  ((∃ es, HistoryPath (AnyStep ins core) c es c') →
    poolAt c' k = { poolAt c k with totalShares := (poolAt c' k).totalShares }) ∧
  ∀ e runs, Step ins core c e runs c' → Paired core c k → Paired core c' k ∨ ∃ r ∈ runs,
    PairedWith core (poolAt c k) k r.before ∧ backing core (poolAt c k) k r.before = 0 ∧
    (r.after.acctOrEmpty (poolAt c k).market).data.size = 0


/-- The two attempts are by the same owner, on the same accounts, at the same moment. -/
def Forfeit.SameAs (f : Audit.Forfeit) (r : Request) : Prop :=
  (r.c, r.pid, r.pool.key, r.receipt.key, r.owner.key, r.mkt.key) =
    (f.c, f.pid, f.pool.key, f.receipt.key, f.owner.key, f.mkt.key)

/-- 6. Whoever holds shares in a pool with a waiting time can do exactly one of two things with all of them: request
    them, or forfeit them. So nobody is stuck, and nobody can give up shares that a request would accept.
    `f` and `r` are two well formed attempts. No request is open: whoever has one can withdraw it later or cancel it. A
    pool without a waiting time has no requests, there `Withdraw` takes this place. -/
def Forfeit.RequestOrForfeit : Prop := ∀ (f : Audit.Forfeit) (r : Request), Forfeit.SameAs f r → f.WellFormed → r.WellFormed →
  r.amount = r.receipt.before.shares → 0 < r.amount → r.amount ≤ r.pool.before.totalShares →
  r.receipt.before.pendingWithdrawShares = 0 → r.pool.before.withdrawDelaySlots ≠ 0 →
  r.c.slot.toNat + r.pool.before.withdrawDelaySlots.toNat < 2 ^ 64 → (r.ok ↔ ¬ f.ok)

/-- 7. An example of 6: all insurance is lent out at the moment. The shares can be requested, and not forfeited. -/
def Forfeit.LentIsNotLost : Prop :=
  ∃ (f : Audit.Forfeit) (r : Request), Forfeit.SameAs f r ∧ r.mkt.before.insurance = 0 ∧ r.ok ∧ ¬ f.ok


/-- The shares that earn: those that are not requested. -/
def earning (r : Receipt) : Nat := r.shares.toNat - r.pendingWithdrawShares.toNat

/-- The account holds a receipt of this program: its owner, size and mark. -/
def HoldsReceipt (a : ChainAcct) (pid : Pubkey) : Prop :=
  a.owner = pid ∧ a.data.size = Receipt.size.toNat ∧ byteArrayReadU32 a.data 0 = Receipt.marker

/-- Every receipt that is there after the call, also one that the call does not name, was there before, in the same
    pool, with the same start and no more shares earning, or else its time starts now. -/
def NobodyEarnsForEarlierTime {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) : Prop :=
  ∀ k,
    let old := d.c.acctOrEmpty k
    let new := d.after.acctOrEmpty k
    let was := Receipt.readBytes old.data
    let is_ := Receipt.readBytes new.data
    IsRecord new d.pid Receipt.size Receipt.marker →
    (HoldsReceipt old d.pid →
      is_.pool = was.pool ∧ (is_.startSlot = d.c.slot ∨ is_.startSlot = was.startSlot ∧ earning is_ ≤ earning was)) ∧
    (¬ HoldsReceipt old d.pid → is_.startSlot = d.c.slot)

/-- Every instruction, whoever sends it and with whatever accounts. -/
def NobodyEarnsEarlier : Prop := ∀ (op : UInt8) (d : Attempt InsuranceModule.dispatch op 0), d.ok →
  NobodyEarnsForEarlierTime d


end DeriveShorter.Old

namespace DeriveShorter
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec
open Percolator.Insurance Percolator.Insurance.Audit

/-! ### Core accepts, Core would pay: the same conditions as before -/

theorem withdraw_accepts {kind : PoolKind} (d : Audit.Withdraw kind) : Old.Withdraw.CoreAccepts d ↔ d.CoreAccepts :=
  ⟨fun old => ⟨old.1, fun c₁ shown => old.2 c₁ shown.1 shown.2⟩,
    fun new => ⟨new.1, fun c₁ others same => new.2 c₁ ⟨others, same⟩⟩⟩

theorem withdraw_answers {kind : PoolKind} (d : Audit.Withdraw kind) : Old.Withdraw.CoreAnswers d ↔ d.CoreAnswers :=
  ⟨fun old c₁ shown => old c₁ shown.1 shown.2, fun new c₁ others same => new c₁ ⟨others, same⟩⟩

theorem deposit_accepts (d : Audit.Deposit) : Old.Deposit.CoreAccepts d ↔ d.CoreAccepts :=
  ⟨fun old => ⟨old.1, fun c₁ shown => old.2 c₁ shown.1 shown.2⟩,
    fun new => ⟨new.1, fun c₁ others same => new.2 c₁ ⟨others, same⟩⟩⟩

theorem ready_iff {kind : PoolKind} (d : Audit.Withdraw kind) :
    Old.Withdraw.CoreWouldPay d ↔ Proofs.WithdrawRealCore.Ready d := by
  cases kind
  all_goals exact Iff.rfl

/-- The new condition gives the old one always. -/
theorem old_of_new {kind : PoolKind} (d : Audit.Withdraw kind) (new : d.CoreWouldPay) :
    Old.Withdraw.CoreWouldPay d := (ready_iff d).2 (Proofs.WithdrawRealCore.ready_of d new)

/-- The old one gives the new one for a call that is allowed. -/
theorem new_of_old {kind : PoolKind} (d : Audit.Withdraw kind) (may : d.Allowed) (old : Old.Withdraw.CoreWouldPay d) :
    d.CoreWouldPay := Proofs.WithdrawRealCore.would_of d may ((ready_iff d).1 old)

/-! ### The sentences -/

variable (page : InsurancePromises)
include page

theorem withdraw1 : Old.Withdraw.OnlyAndAlwaysIfAllowed :=
  ⟨page.2.2.1.1.1, fun d => ⟨(page.2.2.1.1.2 d).1, fun may old =>
    (page.2.2.1.1.2 d).2 may ((withdraw_accepts d).1 old)⟩⟩

theorem withdraw1b : Old.Withdraw.SucceedsWithTheRealCore := fun d may would answers =>
  page.2.2.1.2.1 d may (new_of_old d may would) ((withdraw_answers d).1 answers)

theorem withdraw6 : Old.Withdraw.NothingElse := fun d ok => ⟨(page.2.2.1.2.2.2.2.2.1 d ok).1,
  fun k pool receipt own =>
    Proofs.DepositPromises.ours_stay ((page.2.2.1.2.2.2.2.2.1 d ok).2 k pool receipt) own⟩

theorem withdraw7 : Old.Withdraw.NobodyIsStuck := fun w f same well formed due free all least accepts live =>
  page.2.2.1.2.2.2.2.2.2.1 w f ⟨same, well, formed, due, all, least, fun waits => absurd waits free,
    fun some_ => (withdraw_accepts w).1 (accepts some_), live⟩

theorem deposit1 : Old.Deposit.OnlyAndAlwaysIfAllowed :=
  ⟨page.2.1.1.1, fun d => ⟨(page.2.1.1.2 d).1, fun may old => (page.2.1.1.2 d).2 may ((deposit_accepts d).1 old)⟩⟩

theorem deposit6 : Old.Deposit.NothingElseOfOurs := fun d k ok pool receipt own =>
  Proofs.DepositPromises.ours_stay (page.2.1.2.2.2.2.2.1 d k ok pool receipt) own

theorem initPool1 : Old.InitPoolCall.OnlyAndAlwaysIfAllowed :=
  ⟨page.1.1.1, fun kind d usual => ⟨(page.1.1.2 kind d).1, (page.1.1.2 kind d).2 usual⟩⟩

omit page in
theorem initPool4 : Old.InitPoolCall.TakesNothingFromData := Proofs.InitPoolPromises.takesNothingFromData

theorem share6 : Old.TheKeyStays := by
  obtain ⟨-, -, -, -, -, -, -, -, history, share⟩ := page
  intro ins core k c c' was
  exact ⟨fun ⟨es, path⟩ => (history.2.2.1 ins c c' _ k was.1
      (Proofs.ShareLoan.forUs_all path).choose_spec was.2.2.2.1).2.1,
    fun e runs step paired => share.2.2.2.2.2.1 ins core k c c' e runs was step paired⟩

omit page

theorem withdraw5 : Old.Withdraw.OthersDoNotLose := fun d ok => Proofs.WithdrawPromises.othersDoNotLose d ok

theorem withdraw9 : Old.Withdraw.ARequestLeadsOut := fun r w asked follows well lives accepts =>
  Proofs.WithdrawAfterRequest.leadsOut r w asked follows well lives ((withdraw_accepts w).1 accepts)

theorem forfeit6 : Old.Forfeit.RequestOrForfeit := Proofs.ForfeitPromises.request_or_forfeit

theorem forfeit7 : Old.Forfeit.LentIsNotLost :=
  ⟨Proofs.ExitExamples.forfeit 3, Proofs.ExitExamples.request false 3 1_000, rfl, by decide +kernel,
    Proofs.ExitExamples.lent_requested, Proofs.ExitExamples.lent_not_forfeited⟩

theorem earning : Old.NobodyEarnsEarlier := Proofs.EarningPromises.nobody_earns_earlier

/-! ### What they rest on -/

open Lean in
/-- Sentences of the pages, or their lists. The walk stops there. -/
def stops : List Name := [`InitPoolPromises.promises, `InitPoolPromises.onlyAndAlways, `InitPoolPromises.payerPays,
  `DepositPromises.only_and_always, `DepositPromises.receipt_has_more, `DepositPromises.pool_has_more,
  `DepositPromises.others, `WithdrawPromises.onlyAndAlways, `WithdrawPromises.receiptHasFewer,
  `WithdrawPromises.poolHasFewer, `WithdrawPromises.nothingElse, `ClosePromises.close_promises,
  `ExitExamples.request_promises, `ExitExamples.forfeit_promises, `ForfeitPromises.onlyAndAlways,
  `RequestPromises.only_and_always, `RequestPromises.is_queued, `ForfeitPromises.only_and_always, `CancelPromises.cancel_promises, `Program.onlyListed].map
    (`Percolator.Insurance.Proofs ++ ·)

open Lean Elab Command in
elab "#rests " x:ident : command => do
  let env ← getEnv
  let mut todo := [← liftCoreM <| realizeGlobalConstNoOverload x]
  let mut seen : NameSet := {}
  let mut found : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let shown := (`Percolator.Insurance.Proofs).isPrefixOf n && (n.toString.splitOn "_proof_").length == 1 && (match env.find? n with
      | some (.thmInfo _) => true
      | _ => false)
    if shown then found := found.push n
    if stops.contains n then continue
    if let some info := env.find? n then
      if let some v := info.value? (allowOpaque := true) then todo := v.getUsedConstants.toList ++ todo
  logInfo m!"{x.getId}: {found.toList}"

#rests withdraw5
#rests withdraw9
#rests forfeit6
#rests initPool4
#rests earning
#rests share6
#rests withdraw1b
#rests withdraw7
end DeriveShorter

#eval LeanSVM.Verify.Hygiene.auditNamespace "DeriveShorter."
