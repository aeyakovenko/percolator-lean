import LeanSVM.Verify.TransactionBetween
import LeanSVM.Verify.TransactionStepFacts
import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.HandlerMeets
import Percolator.Core.Proofs.Program
import Percolator.Core.Audit.Never
import Percolator.Core.Proofs.Records
import Percolator.Core.Proofs.Kept

/-!
# From one call to a history

`Step` is what every step keeps of the DEX accounts and markets. Other programs keep it (`other_step`). The calls of
this program are the list `OpsStep`, to be proved operation by operation. From it follow 2a, over any history
(`rulesNeverChange`), 2c (`numbersAreNew`), and that whoever names
a DEX names a real one (`namedDexIsReal`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never

/-- A DEX account that holds SOL, so no removal of empty accounts takes it. -/
def LiveDex (c : Chain) (pid d : Pubkey) : Prop := DexOf c pid d ∧ (c.acctOrEmpty d).lamports ≠ 0

structure Step (pid : Pubkey) (c c' : Chain) : Prop where
  dexes : ∀ d, LiveDex c pid d → LiveDex c' pid d ∧ (dexNow c d).nextMarketId ≤ (dexNow c' d).nextMarketId
  /-- A market afterwards is the one from before with its rules, or it got a new number. -/
  markets : ∀ d k, MarketOf c' pid d k →
    (MarketOf c pid d k ∧ OnlyMarketCounters (marketNow c k) (marketNow c' k)) ∨
    (LiveDex c pid d ∧ (dexNow c d).nextMarketId ≤ (marketNow c' k).marketId ∧
      (marketNow c' k).marketId < (dexNow c' d).nextMarketId)
  /-- A portfolio afterwards named the same DEX before, or it names one that is there. -/
  portfolios : ∀ d k, PortfolioOf c' pid d k → PortfolioOf c pid d k ∨ LiveDex c pid d

/-- Every market and portfolio belongs to a DEX, and a market's number is below the DEX's next one. -/
structure Numbered (c : Chain) (pid : Pubkey) : Prop where
  markets : ∀ d k, MarketOf c pid d k → LiveDex c pid d ∧ (marketNow c k).marketId < (dexNow c d).nextMarketId
  portfolios : ∀ d k, PortfolioOf c pid d k → LiveDex c pid d

/-- What remains to be proved, operation by operation. -/
def OpsStep : Prop := ∀ (dep : Deployment) (c c' : Chain) metas sg data calls,
  Reached Percolator.Core.program dep c → Numbered c dep.progId →
  EntryStep dep c (.ours metas sg data calls) c' → Step dep.progId c c'

/-- The same for the calls whose first data byte is `op`: one gap to fill for each `IxOp`, and one for all bytes that
    name no operation. `step_of_kept` fills it from a lemma that says `Kept`. -/
def OpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (c c' : Chain) metas sg data calls,
  Reached Percolator.Core.program dep c → Numbered c dep.progId → byteArrayRead data 0 = op →
  EntryStep dep c (.ours metas sg data calls) c' → Step dep.progId c c'

theorem opsStep_of (each : ∀ op, OpStep op) : OpsStep := fun dep c c' metas sg data calls reached numbered one =>
  each _ dep c c' metas sg data calls reached numbered rfl one

/-- A successful call of the program with first byte `op` is an attempt of the handler of that row. -/
theorem of_handler {op : UInt8} {run : Ptr → SolanaM Unit} (routed : Attempt.Routes Percolator.Core.program op run)
    {dep : Deployment} {c c' : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray}
    {calls : List CpiCall} {Q : Chain → Chain → Prop} (reached : Reached Percolator.Core.program dep c)
    (byte : byteArrayRead data 0 = op) (step : EntryStep dep c (.ours metas sg data calls) c')
    (each : ∀ d : Attempt run op 0, d.ok → d.pid = dep.progId → d.c = c → Q d.c d.committed) : Q c c' := by
  have entry : dep.entrypoint = Percolator.Core.program := reached.1
  obtain ⟨bounds, ran⟩ := step.ran
  rw [entry] at ran
  have long := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).1
  cases step with
  | ours policy signed _ unlinked done recorded =>
    rename_i cpi linked returns post _
    let d : Attempt run op 0 :=
      ⟨c, dep.progId, sg, data, metas, cpi, linked, returns, Nat.zero_le _, bounds, ⟨long, byte⟩, policy, unlinked⟩
    have ok : d.ok := ⟨post, (routed _ _ _ _ _ d.start d.fits rfl long byte).symm.trans (entry ▸ done)⟩
    have after : d.committed = commitIx c metas sg post := by
      unfold Attempt.committed
      rw [(routed _ _ _ _ _ d.start d.fits rfl long byte).symm.trans (entry ▸ done)]
    have result := each d ok rfl rfl
    rw [after] at result
    exact result

/-- How the owner of a handler proves `OpStep`: about its own attempts, with any number of accounts. `routed` is
    `Percolator.Core.routes` of the handler's row. `step_of_call` turns a `Kept` of `d.after` into the goal. -/
theorem opStep_of_handler {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (dep : Deployment) (d : Attempt run op 0), d.ok → d.pid = dep.progId →
      Reached Percolator.Core.program dep d.c → Numbered d.c d.pid → Step d.pid d.c d.committed) : OpStep op :=
  fun dep _ _ _ _ _ _ reached numbered byte step =>
    of_handler routed (Q := Step dep.progId) reached byte step fun d ok pid same =>
      pid ▸ each dep d ok pid (same ▸ reached) (pid ▸ same ▸ numbered)

/-- For a handler whose proof needs `Sane` before the call: it gives it back after. -/
def SaneOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (c c' : Chain) metas sg data calls,
  Reached Percolator.Core.program dep c → Numbered c dep.progId → (∀ dex, Positions.Sane c dep.progId dex) →
  byteArrayRead data 0 = op → EntryStep dep c (.ours metas sg data calls) c' →
  Step dep.progId c c' ∧ ∀ dex, Positions.Sane c' dep.progId dex

/-- From `OpStep` and the operation's own proof that `Sane` is kept. -/
theorem saneOpStep_of {op : UInt8} (step : OpStep op)
    (keeps : ∀ (dep : Deployment) (c c' : Chain) metas sg data calls,
      Reached Percolator.Core.program dep c → Numbered c dep.progId → (∀ dex, Positions.Sane c dep.progId dex) →
      byteArrayRead data 0 = op → EntryStep dep c (.ours metas sg data calls) c' →
      ∀ dex, Positions.Sane c' dep.progId dex) : SaneOpStep op :=
  fun dep c c' metas sg data calls reached numbered sane byte one =>
    ⟨step dep c c' metas sg data calls reached numbered byte one,
      keeps dep c c' metas sg data calls reached numbered sane byte one⟩

theorem saneOpStep_of_handler {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (dep : Deployment) (d : Attempt run op 0), d.ok → d.pid = dep.progId →
      Reached Percolator.Core.program dep d.c → Numbered d.c d.pid → (∀ dex, Positions.Sane d.c d.pid dex) →
      Step d.pid d.c d.committed ∧ ∀ dex, Positions.Sane d.committed d.pid dex) : SaneOpStep op :=
  fun dep _ _ _ _ _ _ reached numbered sane byte step =>
    of_handler routed (Q := fun a b => Step dep.progId a b ∧ ∀ dex, Positions.Sane b dep.progId dex) reached byte step
      fun d ok pid same => pid ▸ each dep d ok pid (same ▸ reached) (pid ▸ same ▸ numbered) (pid ▸ same ▸ sane)

theorem counters_refl (m : Rec.Market) : OnlyMarketCounters m m := rfl

theorem counters_trans {a b c : Rec.Market} (first : OnlyMarketCounters a b)
    (second : OnlyMarketCounters b c) : OnlyMarketCounters a c := by
  unfold OnlyMarketCounters at *
  cases a
  cases b
  cases c
  simp_all

theorem counters_number {a b : Rec.Market} (h : OnlyMarketCounters a b) : b.marketId = a.marketId := by
  unfold OnlyMarketCounters at h
  rw [h]

/-! ### Accounts that did not change -/

private theorem kept_data {c c' : Chain} {k : Pubkey} (owner : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)
    (data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) (pid d : Pubkey) :
    (MarketOf c' pid d k ↔ MarketOf c pid d k) ∧ (DexOf c' pid k ↔ DexOf c pid k) ∧
    marketNow c' k = marketNow c k ∧ dexNow c' k = dexNow c k ∧
    (PortfolioOf c' pid d k ↔ PortfolioOf c pid d k) := by
  unfold MarketOf DexOf PortfolioOf marketAt portfolioAt marketNow dexNow
  rw [owner, data]
  exact ⟨Iff.rfl, Iff.rfl, rfl, rfl, Iff.rfl⟩

/-- Every DEX stays with its data, and every market and portfolio afterwards was there with the same data. -/
private theorem step_of_data {pid : Pubkey} {c c' : Chain}
    (dexes : ∀ d, LiveDex c pid d → (c'.acctOrEmpty d).owner = (c.acctOrEmpty d).owner ∧
      (c'.acctOrEmpty d).data = (c.acctOrEmpty d).data ∧ (c'.acctOrEmpty d).lamports ≠ 0)
    (records : ∀ d k, MarketOf c' pid d k ∨ PortfolioOf c' pid d k →
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    Step pid c c' := by
  constructor
  · intro d live
    obtain ⟨owner, data, funded⟩ := dexes d live
    obtain ⟨-, dex, -, next, -⟩ := kept_data owner data pid d
    exact ⟨⟨dex.mpr live.1, funded⟩, by rw [next]; exact UInt64.le_refl _⟩
  · intro d k is
    obtain ⟨owner, data⟩ := records d k (.inl is)
    obtain ⟨market, -, same, -⟩ := kept_data owner data pid d
    exact .inl ⟨market.mp is, by rw [same]; exact counters_refl _⟩
  · intro d k is
    obtain ⟨owner, data⟩ := records d k (.inr is)
    obtain ⟨-, -, -, -, portfolio⟩ := kept_data owner data pid d
    exact .inl (portfolio.mp is)

private theorem step_time {pid : Pubkey} {c c' : Chain} (accts : c'.accts = c.accts) : Step pid c c' := by
  have same : ∀ k, c'.acctOrEmpty k = c.acctOrEmpty k := fun k => by
    unfold Chain.acctOrEmpty
    rw [accts]
  refine step_of_data (fun d live => ?_) fun d k _ => ?_
  · rw [same]
    exact ⟨rfl, rfl, live.2⟩
  · rw [same]
    exact ⟨rfl, rfl⟩

private theorem step_reap {pid : Pubkey} {c : Chain} (ours : pid ≠ Pubkey.zero) :
    Step pid c (reapZeroLamportAccounts c) := by
  have either : ∀ k, (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k ∨
      ((reapZeroLamportAccounts c).acctOrEmpty k).owner = Pubkey.zero ∧ (c.acctOrEmpty k).lamports = 0 := by
    intro k
    unfold Chain.acctOrEmpty reapZeroLamportAccounts
    cases get : c.accts k with
    | none => simp [get]
    | some a =>
      by_cases empty : a.lamports = 0
      · exact .inr (by simp [get, empty])
      · exact .inl (by simp [get, empty])
  refine step_of_data (fun d live => ?_) fun d k is => ?_
  · rcases either d with same | ⟨-, empty⟩
    · rw [same]
      exact ⟨rfl, rfl, live.2⟩
    · exact absurd empty live.2
  · rcases either k with same | ⟨gone, -⟩
    · rw [same]
      exact ⟨rfl, rfl⟩
    · exact absurd ((is.elim (·.1) (·.1)).symm.trans gone) ours

private theorem other_data {dep : Deployment} {c c' : Chain} {p : Pubkey} (ours : dep.progId ≠ Pubkey.zero)
    (step : EntryStep dep c (.other p) c') : ∀ k, (c.acctOrEmpty k).owner = dep.progId →
    (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧
    (c.acctOrEmpty k).lamports.toNat ≤ (c'.acctOrEmpty k).lamports.toNat := by
  cases step with
  | other notOurs rules _ =>
    intro k owned
    unfold Chain.acctOrEmpty at owned ⊢
    cases get : c.accts k with
    | none =>
      rw [get] at owned
      exact absurd owned.symm ours
    | some a =>
      rw [get] at owned
      obtain ⟨lamports, more, now⟩ := rules.ownerRule k a get (by
        rw [show a.owner = dep.progId from owned]
        exact Ne.symm notOurs)
      rw [now]
      exact ⟨rfl, rfl, more⟩

/-- Another program changes no data of this program's accounts, and what it gives to this program is all zeros. -/
theorem other_step {dep : Deployment} {c c' : Chain} {p : Pubkey} (ours : dep.progId ≠ Pubkey.zero)
    (step : EntryStep dep c (.other p) c') : Step dep.progId c c' := by
  have kept := other_data ours step
  cases step with
  | other notOurs rules _ =>
    refine step_of_data (fun d live => ?_) fun d k is => ?_
    · obtain ⟨owner, data, more⟩ := kept d live.1.1
      refine ⟨owner, data, fun none => live.2 ?_⟩
      rw [none] at more
      exact UInt64.toNat_inj.mp (Nat.le_zero.mp more)
    · by_cases before : (c.acctOrEmpty k).owner = dep.progId
      · exact ⟨(kept k before).1, (kept k before).2.1⟩
      -- an account that this program did not own before holds only zeros
      exfalso
      have facts : (c'.acctOrEmpty k).owner = dep.progId ∧ 4 ≤ (c'.acctOrEmpty k).data.size ∧
          byteArrayReadU32 (c'.acctOrEmpty k).data 0 ≠ 0 := by
        rcases is with ⟨owner, size, magic, -⟩ | ⟨owner, size, magic, -⟩
        · exact ⟨owner, by rw [size]; decide, fun blank => absurd (magic.symm.trans blank) (by decide)⟩
        · exact ⟨owner, by rw [size]; decide, fun blank => absurd (magic.symm.trans blank) (by decide)⟩
      obtain ⟨owner, long, marked⟩ := facts
      cases now : c'.accts k with
      | none =>
        simp only [Chain.acctOrEmpty, now] at owner
        exact ours owner.symm
      | some a' =>
        simp only [Chain.acctOrEmpty, now] at owner long marked
        have zeros := rules.assignZeroInit dep.progId k a' (Ne.symm notOurs) (by
          cases get : c.accts k with
          | none => exact .inl rfl
          | some a =>
            simp only [Chain.acctOrEmpty, get] at before
            exact .inr ⟨a, rfl, before⟩) now owner
        refine marked ?_
        unfold byteArrayReadU32
        rw [zeros 0 (by omega), zeros 1 (by omega), zeros 2 (by omega), zeros 3 (by omega)]
        rfl

/-! ### Steps without a call of this program -/

/-- What this program owns and holds SOL for stays, with its data; and of an account that it owns before and after,
    the data is the same. -/
structure Quiet (pid : Pubkey) (c c' : Chain) : Prop where
  stays : ∀ k, (c.acctOrEmpty k).owner = pid → (c.acctOrEmpty k).lamports ≠ 0 →
    (c'.acctOrEmpty k).owner = pid ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧
    (c'.acctOrEmpty k).lamports ≠ 0
  data : ∀ k, (c.acctOrEmpty k).owner = pid → (c'.acctOrEmpty k).owner = pid →
    (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data

private theorem quiet_other {dep : Deployment} {c c' : Chain} {p : Pubkey} (ours : dep.progId ≠ Pubkey.zero)
    (step : EntryStep dep c (.other p) c') : Quiet dep.progId c c' := by
  have kept := other_data ours step
  refine ⟨fun k owned funded => ?_, fun k owned _ => (kept k owned).2.1⟩
  obtain ⟨owner, data, more⟩ := kept k owned
  refine ⟨owner.trans owned, data, fun none => funded ?_⟩
  rw [none] at more
  exact UInt64.toNat_inj.mp (Nat.le_zero.mp more)

private theorem quiet_time {pid : Pubkey} {c c' : Chain} (accts : c'.accts = c.accts) : Quiet pid c c' := by
  have same : ∀ k, c'.acctOrEmpty k = c.acctOrEmpty k := fun k => by
    unfold Chain.acctOrEmpty
    rw [accts]
  refine ⟨fun k owned funded => ?_, fun k _ _ => by rw [same]⟩
  rw [same]
  exact ⟨owned, rfl, funded⟩

private theorem quiet_reap {pid : Pubkey} {c : Chain} (ours : pid ≠ Pubkey.zero) :
    Quiet pid c (reapZeroLamportAccounts c) := by
  have either : ∀ k, (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k ∨
      ((reapZeroLamportAccounts c).acctOrEmpty k).owner = Pubkey.zero ∧ (c.acctOrEmpty k).lamports = 0 := by
    intro k
    unfold Chain.acctOrEmpty reapZeroLamportAccounts
    cases get : c.accts k with
    | none => simp [get]
    | some a =>
      by_cases empty : a.lamports = 0
      · exact .inr (by simp [get, empty])
      · exact .inl (by simp [get, empty])
  refine ⟨fun k owned funded => ?_, fun k _ owned => ?_⟩
  · rcases either k with same | ⟨-, empty⟩
    · rw [same]
      exact ⟨owned, rfl, funded⟩
    · exact absurd empty funded
  · rcases either k with same | ⟨gone, -⟩
    · rw [same]
    · exact absurd (owned.symm.trans gone) ours

/-! ### A call that keeps the records -/

/-- What the call leaves without SOL holds no data, or did not change. A closed record is emptied. -/
def NoRemains (c c' : Chain) : Prop := ∀ k, (c'.acctOrEmpty k).lamports = 0 →
  SameAcct (c'.acctOrEmpty k) (c.acctOrEmpty k) ∨ (c'.acctOrEmpty k).data.size = 0

private theorem removed (c c' : Chain) (k : Pubkey) :
    (removeEmptied c c').acctOrEmpty k = c'.acctOrEmpty k ∨
    ((removeEmptied c c').acctOrEmpty k).lamports = 0 ∧ ((removeEmptied c c').acctOrEmpty k).data.size = 0 ∧
      (c'.acctOrEmpty k).lamports = 0 ∧ ¬ SameAcct (c'.acctOrEmpty k) (c.acctOrEmpty k) := by
  cases get : c'.accts k with
  | none => exact .inl (by simp [removeEmptied, Chain.acctOrEmpty, get])
  | some a =>
    have now : c'.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, get]
    by_cases gone : a.lamports = 0 ∧ ¬ SameAcct (c'.acctOrEmpty k) (c.acctOrEmpty k)
    · have empty : (removeEmptied c c').accts k = none := by
        simp only [removeEmptied, get, ite_eq_left gone]
      refine .inr ⟨?_, ?_, now ▸ gone.1, gone.2⟩ <;> simp [Chain.acctOrEmpty, empty]
    · have kept : (removeEmptied c c').accts k = some a := by
        simp only [removeEmptied, get, ite_eq_right gone]
      exact .inl (by simp [Chain.acctOrEmpty, kept, get])

private theorem record_sizes : Rec.Portfolio.accountSize.toNat ≠ 0 ∧ 165 ≠ Rec.Portfolio.accountSize.toNat ∧
    Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat ∧
    Rec.Dex.size.toNat ≠ Rec.Market.size.toNat ∧
    Rec.Dex.size.toNat ≠ Rec.Portfolio.accountSize.toNat ∧ Rec.Market.size.toNat ≠ 0 ∧ 165 ≠ Rec.Market.size.toNat ∧
    165 ≠ Rec.Dex.size.toNat := by decide

/-- So a lemma that says `Kept` of a call gives its `Step`. -/
theorem step_of_kept {pid dex : Pubkey} {sg : List Pubkey} {c c' : Chain}
    (kept : Kept pid dex sg c (removeEmptied c c')) (clean : NoRemains c c') (named : LiveDex c pid dex) :
    Step pid c c' := by
  obtain ⟨zero, tokenPfl, pfl, dexSize, dexPfl, none, token, tokenDex⟩ :=
    record_sizes
  constructor
  · intro d ⟨⟨owner, long, magic⟩, funded⟩
    have now : ((removeEmptied c c').acctOrEmpty d).owner = pid ∧
        ((removeEmptied c c').acctOrEmpty d).data.size = Rec.Dex.size.toNat ∧
        ((removeEmptied c c').acctOrEmpty d).lamports ≠ 0 ∧
        Rec.Dex.readBytes ((removeEmptied c c').acctOrEmpty d).data = Rec.Dex.readBytes (c.acctOrEmpty d).data ∧
        byteArrayReadU32 ((removeEmptied c c').acctOrEmpty d).data 0 = byteArrayReadU32 (c.acctOrEmpty d).data 0 := by
      cases kept d with
      | same eq =>
        rw [eq]
        exact ⟨owner, long, funded, rfl, rfl⟩
      | paid eq more =>
        rw [eq]
        refine ⟨owner, long, fun zero => funded ?_, rfl, rfl⟩
        change (((removeEmptied c c').acctOrEmpty d).lamports) = 0 at zero
        rw [zero] at more
        exact UInt64.toNat_inj.mp (Nat.le_zero.mp more)
      | removed empty _ => exact absurd empty funded
      | market was _ _ _ _ => exact absurd (long.symm.trans (was.2.2.1)) dexSize
      | closedMarket was _ _ _ => exact absurd (long.symm.trans (was.2.2.1)) dexSize
      | portfolio was _ _ _ => exact absurd (long.symm.trans was.2.2.1) dexPfl
      | closedPortfolio was _ _ => exact absurd (long.symm.trans was.2.2.1) dexPfl
      | opened _ was _ _ _ => exact absurd (long.symm.trans was) dexPfl
      | dex _ post _ same marker funded => exact ⟨post.1, post.2, funded, same, marker⟩
      | token was _ _ => exact absurd (was.2.symm.trans long) tokenDex
    obtain ⟨owner', long', funded', same, marker'⟩ := now
    have there : (removeEmptied c c').acctOrEmpty d = c'.acctOrEmpty d :=
      (removed c c' d).resolve_right fun gone => funded' gone.1
    rw [there] at owner' long' funded' same marker'
    refine ⟨⟨⟨owner', long', ?_⟩, funded'⟩, ?_⟩
    · exact marker'.trans magic
    · unfold dexNow
      rw [same]
      exact UInt64.le_refl _
  · intro d k is
    have is_ := is
    obtain ⟨owner, long, magic, mine⟩ := is_
    have there : (removeEmptied c c').acctOrEmpty k = c'.acctOrEmpty k := by
      refine (removed c c' k).resolve_right fun gone => ?_
      rcases clean k gone.2.2.1 with same | empty
      · exact gone.2.2.2 same
      · exact none (long.symm.trans empty)
    have unchanged : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner →
        (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data →
        MarketOf c pid d k ∧ OnlyMarketCounters (marketNow c k) (marketNow c' k) := fun owner data => by
      obtain ⟨market, -, same, -⟩ := kept_data owner data pid d
      exact ⟨market.mp is, by rw [same]; exact counters_refl _⟩
    have h := kept k
    rw [there] at h
    refine .inl ?_
    cases h with
    | same eq => exact unchanged (by rw [eq]) (by rw [eq])
    | paid eq _ => exact unchanged (by rw [eq]) (by rw [eq])
    | removed _ gone => exact absurd (long.symm.trans gone) none
    | closedMarket _ _ gone _ => exact absurd (long.symm.trans gone) none
    | closedPortfolio _ _ gone => exact absurd (long.symm.trans gone) none
    | market was _ _ rules _ =>
      refine ⟨⟨was.2.1, was.2.2.1, ?_, ?_⟩, rules⟩
      · exact was.2.2.2
      · have dex_ : ∀ x : Chain, (marketAt x k).dex = (marketNow x k).dex := fun _ => rfl
        have same : (marketNow c' k).dex = (marketNow c k).dex := by
          have rules : OnlyMarketCounters (marketNow c k) (marketNow c' k) := rules
          unfold OnlyMarketCounters at rules
          rw [rules]
        rw [dex_] at mine ⊢
        exact same ▸ mine
    | portfolio _ now _ _ => exact absurd (now.2.2.1.symm.trans long) pfl
    | opened _ _ _ now _ => exact absurd (now.2.2.1.symm.trans long) pfl
    | dex _ post _ _ _ _ => exact absurd (post.2.symm.trans long) dexSize
    | token _ post _ => exact absurd (post.2.symm.trans long) token
  · intro d k is
    have is_ := is
    obtain ⟨owner, long, magic, mine⟩ := is_
    have there : (removeEmptied c c').acctOrEmpty k = c'.acctOrEmpty k := by
      refine (removed c c' k).resolve_right fun gone => ?_
      rcases clean k gone.2.2.1 with same | empty
      · exact gone.2.2.2 same
      · exact zero (long.symm.trans empty)
    have unchanged : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner →
        (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data → PortfolioOf c pid d k := fun owner data =>
      (kept_data owner data pid d).2.2.2.2.mp is
    have read : ∀ x : Chain, (portfolioAt x k).dex = (Rec.Portfolio.readBytes (x.acctOrEmpty k).data).dex :=
      fun _ => rfl
    have h := kept k
    rw [there] at h
    cases h with
    | same eq => exact .inl (unchanged (by rw [eq]) (by rw [eq]))
    | paid eq _ => exact .inl (unchanged (by rw [eq]) (by rw [eq]))
    | removed _ gone => exact absurd (long.symm.trans gone) zero
    | closedMarket _ _ gone _ => exact absurd (long.symm.trans gone) zero
    | closedPortfolio _ _ gone => exact absurd (long.symm.trans gone) zero
    | market _ now _ _ _ => exact absurd (long.symm.trans (now.2.2.1)) pfl
    | portfolio was _ before stays =>
      refine .inl ⟨was.2.1, was.2.2.1, was.2.2.2, ?_⟩
      rw [read] at mine ⊢
      exact before.trans (stays.symm.trans mine)
    | opened _ _ _ _ opened =>
      rw [read] at mine
      exact .inr (mine.symm.trans opened ▸ named)
    | dex _ post _ _ _ _ => exact absurd (post.2.symm.trans long) dexPfl
    | token _ post _ => exact absurd (post.2.symm.trans long) tokenPfl

/-! ### From the chain after a call to the chain of the history

The lemmas speak of `d.after`, where the accounts that the call emptied are gone already. A history goes on from
`d.committed`, and removes them in a step of its own. -/

theorem step_of_call {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    {pid dex : Pubkey} {sg : List Pubkey} (kept : Kept pid dex sg d.c d.after) (clean : NoRemains d.c d.committed)
    (named : LiveDex d.c pid dex) : Step pid d.c d.committed := by
  rw [d.after_eq ok] at kept
  exact step_of_kept kept clean named

/-- An account that the call changes keeps SOL, or is emptied. -/
theorem noRemains_of {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    {keys : List Pubkey} (only : d.OnlyChanges keys) (each : ∀ k ∈ keys,
      (d.after.acctOrEmpty k).lamports ≠ 0 ∨ (d.committed.acctOrEmpty k).data.size = 0) :
    NoRemains d.c d.committed := by
  intro k none
  by_cases member : k ∈ keys
  · refine .inr ((each k member).resolve_left fun funded => funded ?_)
    rw [d.after_eq ok]
    rcases removed d.c d.committed k with same | gone
    · rw [same, none]
    · exact gone.1
  · rw [only k member]
    exact .inl ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### Histories -/

private theorem append {R : Chain → TxEntry → Chain → Prop} {a b c : Chain} {es fs : List TxEntry}
    (first : HistoryPath R a es b) (second : HistoryPath R b fs c) : HistoryPath R a (es ++ fs) c := by
  induction first with
  | nil => exact second
  | entry step _ ih => exact .entry step (ih second)
  | reap _ ih => exact .reap (ih second)
  | time slot accts _ ih => exact .time slot accts (ih second)

/-- What every step keeps holds at the end of a path that starts on a reached chain with numbered markets. A step is
    a call of this program, or `Quiet`. -/
theorem along (ops : OpsStep) {dep : Deployment} {Inv : Chain → Prop} {c c' : Chain} {es : List TxEntry}
    (path : HistoryPath (EntryStep dep) c es c') (reached : Reached Percolator.Core.program dep c)
    (numbered : Numbered c dep.progId) (start : Inv c)
    (keeps : ∀ a b, Reached Percolator.Core.program dep a → Numbered a dep.progId → Step dep.progId a b →
      (Quiet dep.progId a b ∨ ∃ metas sg data calls, TxEntry.ours metas sg data calls ∈ es ∧
        EntryStep dep a (.ours metas sg data calls) b) → Inv a → Inv b) :
    Numbered c' dep.progId ∧ Inv c' := by
  have next : ∀ a b, Numbered a dep.progId → Step dep.progId a b → Numbered b dep.progId := by
    intro a b numbered step
    refine ⟨fun d k is => ?_, fun d k is =>
      (step.dexes d ((step.portfolios d k is).elim (numbered.portfolios d k) id)).1⟩
    rcases step.markets d k is with ⟨was, rules⟩ | ⟨live, _, below⟩
    · obtain ⟨live, below⟩ := numbered.markets d k was
      obtain ⟨now, up⟩ := step.dexes d live
      rw [counters_number rules]
      exact ⟨now, UInt64.lt_of_lt_of_le below up⟩
    · exact ⟨(step.dexes d live).1, below⟩
  have ours : dep.progId ≠ Pubkey.zero := reached.2.1
  induction path with
  | nil => exact ⟨numbered, start⟩
  | @entry a b _ e rest one _ ih =>
    have step : Step dep.progId a b := by
      cases e with
      | ours metas sg data calls => exact ops dep a b metas sg data calls reached numbered one
      | other p => exact other_step ours one
    have what : Quiet dep.progId a b ∨ ∃ metas sg data calls,
        TxEntry.ours metas sg data calls ∈ e :: rest ∧ EntryStep dep a (.ours metas sg data calls) b := by
      cases e with
      | ours metas sg data calls => exact .inr ⟨metas, sg, data, calls, List.mem_cons_self, one⟩
      | other p => exact .inl (quiet_other ours one)
    have now := keeps _ _ reached numbered step what start
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
    exact ih ⟨entry, ne, c₀, _, fresh, append before (.entry one (.nil _))⟩ (next _ _ numbered step) now
      fun a b r n st q => keeps a b r n st (q.imp_right fun ⟨m, s, d, l, inside, x⟩ =>
        ⟨m, s, d, l, List.mem_cons_of_mem _ inside, x⟩)
  | @reap a _ _ _ ih =>
    have step : Step dep.progId a (reapZeroLamportAccounts a) := step_reap ours
    have now := keeps _ _ reached numbered step (.inl (quiet_reap ours)) start
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
    exact ih ⟨entry, ne, c₀, _, fresh, append before (.reap (.nil _))⟩ (next _ _ numbered step) now keeps
  | @time a b _ _ slot accts _ ih =>
    have step : Step dep.progId a b := step_time accts
    have now := keeps _ _ reached numbered step (.inl (quiet_time accts)) start
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
    exact ih ⟨entry, ne, c₀, _, fresh, append before (.time slot accts (.nil _))⟩ (next _ _ numbered step) now keeps

/-- Every market of a reached chain is numbered. -/
theorem reached_numbered (ops : OpsStep) {dep : Deployment} {c : Chain}
    (reached : Reached Percolator.Core.program dep c) : Numbered c dep.progId := by
  obtain ⟨entry, ne, c₀, history, fresh, path⟩ := reached
  have start : Reached Percolator.Core.program dep c₀ := ⟨entry, ne, c₀, [], fresh, .nil _⟩
  have none : Numbered c₀ dep.progId :=
    ⟨fun _ k is => absurd is.1 (fresh k), fun _ k is => absurd is.1 (fresh k)⟩
  exact (along ops (Inv := fun _ => True) path start none trivial fun _ _ _ _ _ _ _ => trivial).1

/-- **2a**, from the list of operations. -/
theorem rulesNeverChange (ops : OpsStep) : RulesNeverChange := by
  intro dep d k c c' reached was ⟨between, path⟩ is same
  have numbered := reached_numbered ops reached
  obtain ⟨live, below⟩ := numbered.markets d k was
  let first := marketNow c k
  have end_ := along ops (Inv := fun x => LiveDex x dep.progId d ∧ first.marketId < (dexNow x d).nextMarketId ∧
      (MarketOf x dep.progId d k → OnlyMarketCounters first (marketNow x k) ∨
        first.marketId < (marketNow x k).marketId))
    path reached numbered ⟨live, below, fun _ => .inl (counters_refl _)⟩ (by
      intro a b _ numbered step _ ⟨live, below, market⟩
      obtain ⟨now, up⟩ := step.dexes d live
      refine ⟨now, UInt64.lt_of_lt_of_le below up, fun is => ?_⟩
      rcases step.markets d k is with ⟨was, rules⟩ | ⟨_, fresh, _⟩
      · rcases market was with kept | later
        · exact .inl (counters_trans kept rules)
        · rw [counters_number rules]
          exact .inr later
      · exact .inr (UInt64.lt_of_lt_of_le below fresh))
  rcases end_.2.2.2 is with kept | later
  · exact kept
  · rw [same] at later
    exact absurd later (UInt64.lt_irrefl _)

/-- **2c**, from the list of operations. -/
theorem numbersAreNew (ops : OpsStep) : NumbersAreNew := by
  intro dep d k c c' e ⟨reached, _, one⟩ before after
  have step : Step dep.progId c c' := by
    cases e with
    | ours metas sg data calls => exact ops dep c c' metas sg data calls reached (reached_numbered ops reached) one
    | other p => exact other_step reached.2.1 one
  rcases step.markets d k after with ⟨was, _⟩ | ⟨_, above, below⟩
  · exact absurd was before
  · exact ⟨above, below⟩

/-- **Whoever names a DEX names a real one**, from the list of operations. -/
theorem namedDexIsReal (ops : OpsStep) {dep : Deployment} {c : Chain}
    (reached : Reached Percolator.Core.program dep c) {dex k : Pubkey}
    (names : MarketOf c dep.progId dex k ∨ PortfolioOf c dep.progId dex k) :
    IsRecord (c.acctOrEmpty dex) dep.progId Rec.Dex.size Rec.Dex.marker := by
  have numbered := reached_numbered ops reached
  have live : LiveDex c dep.progId dex :=
    names.elim (fun is => (numbered.markets _ _ is).1) (numbered.portfolios _ _)
  obtain ⟨⟨owner, size, magic⟩, funded⟩ := live
  exact ⟨funded, owner, size, magic.trans (by decide)⟩

/-- So an address that is no DEX yet is named by nobody: the premise of `InitDex.StartsBacked`. `Rec.Dex.size` is the
    size that `DexOf` has today; it becomes `Rec.Dex.size` together with `DexOf`. -/
theorem nobody_names_a_new_dex (ops : OpsStep) {dep : Deployment} {c : Chain}
    (reached : Reached Percolator.Core.program dep c) {dex : Pubkey}
    (new : ¬ IsRecord (c.acctOrEmpty dex) dep.progId Rec.Dex.size Rec.Dex.marker) (k : Pubkey) :
    ¬ MarketOf c dep.progId dex k ∧ ¬ PortfolioOf c dep.progId dex k :=
  ⟨fun is => new (namedDexIsReal ops reached (.inl is)), fun is => new (namedDexIsReal ops reached (.inr is))⟩

end Percolator.Core.Proofs.Never
