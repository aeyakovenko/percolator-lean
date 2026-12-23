import LeanSVM.Verify.TransactionBetween
import Percolator.Core.Audit.Never
import Percolator.Core.Proofs.Records
import Percolator.Core.Proofs.Kept

/-!
# From one call to a history

`Step` is what every step keeps of the DEX accounts and markets. Other programs keep it (`other_step`). The calls of
this program are the list `OpsStep`, to be proved operation by operation. From it follow 2a, over any history
(`rulesNeverChange`), and 2c (`numbersAreNew`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never

/-- A DEX account that holds SOL, so no removal of empty accounts takes it. -/
def LiveDex (c : Chain) (pid d : Pubkey) : Prop := IsDex c pid d ∧ (c.acctOrEmpty d).lamports ≠ 0

structure Step (pid : Pubkey) (c c' : Chain) : Prop where
  dexes : ∀ d, LiveDex c pid d → LiveDex c' pid d ∧ (dexNow c d).nextMarketId ≤ (dexNow c' d).nextMarketId
  /-- A market afterwards is the one from before with its rules, or it got a new number. -/
  markets : ∀ d k, IsMarket c' pid d k →
    (IsMarket c pid d k ∧ OnlyMarketCounters (marketNow c k) (marketNow c' k)) ∨
    (LiveDex c pid d ∧ (dexNow c d).nextMarketId ≤ (marketNow c' k).marketId ∧
      (marketNow c' k).marketId < (dexNow c' d).nextMarketId)

/-- Every market belongs to a DEX, and its number is below the DEX's next one. -/
def Numbered (c : Chain) (pid : Pubkey) : Prop := ∀ d k, IsMarket c pid d k →
  LiveDex c pid d ∧ (marketNow c k).marketId < (dexNow c d).nextMarketId

/-- What remains to be proved, operation by operation. -/
def OpsStep : Prop := ∀ (dep : Deployment) (c c' : Chain) metas sg data calls,
  Reached Percolator.Core.dispatch dep c → Numbered c dep.progId →
  EntryStep dep c (.ours metas sg data calls) c' → Step dep.progId c c'

/-- The same for the calls whose first data byte is `op`: one gap to fill for each `IxOp`, and one for all bytes that
    name no operation. `step_of_kept` fills it from a lemma that says `Kept`. -/
def OpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (c c' : Chain) metas sg data calls,
  Reached Percolator.Core.dispatch dep c → Numbered c dep.progId → byteArrayRead data 0 = op →
  EntryStep dep c (.ours metas sg data calls) c' → Step dep.progId c c'

theorem opsStep_of (each : ∀ op, OpStep op) : OpsStep := fun dep c c' metas sg data calls reached numbered one =>
  each _ dep c c' metas sg data calls reached numbered rfl one

private theorem counters_refl (m : Rec.Market) : OnlyMarketCounters m m := rfl

private theorem counters_trans {a b c : Rec.Market} (first : OnlyMarketCounters a b)
    (second : OnlyMarketCounters b c) : OnlyMarketCounters a c := by
  unfold OnlyMarketCounters at *
  cases a
  cases b
  cases c
  simp_all

private theorem counters_number {a b : Rec.Market} (h : OnlyMarketCounters a b) : b.marketId = a.marketId := by
  unfold OnlyMarketCounters at h
  rw [h]

/-! ### Accounts that did not change -/

private theorem kept_data {c c' : Chain} {k : Pubkey} (owner : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)
    (data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) (pid d : Pubkey) :
    (IsMarket c' pid d k ↔ IsMarket c pid d k) ∧ (IsDex c' pid k ↔ IsDex c pid k) ∧
    marketNow c' k = marketNow c k ∧ dexNow c' k = dexNow c k := by
  unfold IsMarket IsDex marketRec dexRec marketNow dexNow
  rw [owner, data]
  exact ⟨Iff.rfl, Iff.rfl, rfl, rfl⟩

/-- Every DEX stays with its data, and every market afterwards was there with the same data. -/
private theorem step_of_data {pid : Pubkey} {c c' : Chain}
    (dexes : ∀ d, LiveDex c pid d → (c'.acctOrEmpty d).owner = (c.acctOrEmpty d).owner ∧
      (c'.acctOrEmpty d).data = (c.acctOrEmpty d).data ∧ (c'.acctOrEmpty d).lamports ≠ 0)
    (markets : ∀ d k, IsMarket c' pid d k →
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    Step pid c c' := by
  constructor
  · intro d live
    obtain ⟨owner, data, funded⟩ := dexes d live
    obtain ⟨-, dex, -, next⟩ := kept_data owner data pid d
    exact ⟨⟨dex.mpr live.1, funded⟩, by rw [next]; exact UInt64.le_refl _⟩
  · intro d k is
    obtain ⟨owner, data⟩ := markets d k is
    obtain ⟨market, -, same, -⟩ := kept_data owner data pid d
    exact .inl ⟨market.mp is, by rw [same]; exact counters_refl _⟩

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
    · exact absurd (is.1.symm.trans gone) ours

/-- Another program changes no data of this program's accounts, and what it gives to this program is all zeros. -/
theorem other_step {dep : Deployment} {c c' : Chain} {p : Pubkey} (ours : dep.progId ≠ Pubkey.zero)
    (step : EntryStep dep c (.other p) c') : Step dep.progId c c' := by
  cases step with
  | other notOurs rules _ =>
    have kept : ∀ k, (c.acctOrEmpty k).owner = dep.progId →
        (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧
        (c.acctOrEmpty k).lamports.toNat ≤ (c'.acctOrEmpty k).lamports.toNat := by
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
    refine step_of_data (fun d live => ?_) fun d k is => ?_
    · obtain ⟨owner, data, more⟩ := kept d live.1.1
      refine ⟨owner, data, fun none => live.2 ?_⟩
      rw [none] at more
      exact UInt64.toNat_inj.mp (Nat.le_zero.mp more)
    · by_cases before : (c.acctOrEmpty k).owner = dep.progId
      · exact ⟨(kept k before).1, (kept k before).2.1⟩
      -- an account that this program did not own before holds only zeros
      exfalso
      obtain ⟨owner, size, magic, -⟩ := is
      cases now : c'.accts k with
      | none =>
        simp only [Chain.acctOrEmpty, now] at owner
        exact ours owner.symm
      | some a' =>
        simp only [Chain.acctOrEmpty, now] at owner size
        have zeros := rules.assignZeroInit dep.progId k a' (Ne.symm notOurs) (by
          cases get : c.accts k with
          | none => exact .inl rfl
          | some a =>
            simp only [Chain.acctOrEmpty, get] at before
            exact .inr ⟨a, rfl, before⟩) now owner
        have long : 4 ≤ a'.data.size := by
          rw [size]
          decide
        have blank : byteArrayReadU32 a'.data 0 = 0 := by
          unfold byteArrayReadU32
          rw [zeros 0 (by omega), zeros 1 (by omega), zeros 2 (by omega), zeros 3 (by omega)]
          rfl
        have read : (marketRec c' k).magic = byteArrayReadU32 a'.data 0 := by
          unfold marketRec Chain.acctOrEmpty
          rw [now]
          rfl
        exact absurd (magic.symm.trans (read.trans blank)) (by decide)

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

private theorem record_sizes : PflOff.size.toNat ≠ Market.size.toNat ∧ Dex.size.toNat ≠ Market.size.toNat ∧
    Dex.size.toNat ≠ PflOff.size.toNat ∧ Market.size.toNat ≠ 0 ∧ 165 ≠ Market.size.toNat ∧
    165 ≠ Dex.size.toNat ∧ Rec.Market.size = Market.size ∧ Rec.Market.marker = MAGIC_MARKET := by decide

/-- So a lemma that says `Kept` of a call gives its `Step`. -/
theorem step_of_kept {pid dex : Pubkey} {sg : List Pubkey} {c c' : Chain}
    (kept : Kept pid dex sg c (removeEmptied c c')) (clean : NoRemains c c') : Step pid c c' := by
  obtain ⟨pfl, dexSize, dexPfl, none, token, tokenDex, size, marker⟩ := record_sizes
  constructor
  · intro d ⟨⟨owner, long, magic⟩, funded⟩
    have now : ((removeEmptied c c').acctOrEmpty d).owner = pid ∧
        ((removeEmptied c c').acctOrEmpty d).data.size = Dex.size.toNat ∧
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
      | market was _ _ _ _ => exact absurd (long.symm.trans (size ▸ was.2.2.1)) dexSize
      | closedMarket was _ _ _ => exact absurd (long.symm.trans (size ▸ was.2.2.1)) dexSize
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
    · have magic_ : ∀ x : Chain, (dexRec x d).magic = byteArrayReadU32 (x.acctOrEmpty d).data 0 := fun _ => rfl
      rw [magic_] at magic ⊢
      exact marker'.trans magic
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
        IsMarket c pid d k ∧ OnlyMarketCounters (marketNow c k) (marketNow c' k) := fun owner data => by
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
      refine ⟨⟨was.2.1, size ▸ was.2.2.1, ?_, ?_⟩, rules⟩
      · exact was.2.2.2.trans marker
      · have dex_ : ∀ x : Chain, (marketRec x k).dex = (marketNow x k).dex := fun _ => rfl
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

/-! ### Histories -/

private theorem append {R : Chain → TxEntry → Chain → Prop} {a b c : Chain} {es fs : List TxEntry}
    (first : HistoryPath R a es b) (second : HistoryPath R b fs c) : HistoryPath R a (es ++ fs) c := by
  induction first with
  | nil => exact second
  | entry step _ ih => exact .entry step (ih second)
  | reap _ ih => exact .reap (ih second)
  | time slot accts _ ih => exact .time slot accts (ih second)

/-- What every `Step` keeps holds at the end of a path that starts on a reached chain with numbered markets. -/
private theorem along (ops : OpsStep) {dep : Deployment} {Inv : Chain → Prop} {c c' : Chain} {es : List TxEntry}
    (path : HistoryPath (EntryStep dep) c es c') (reached : Reached Percolator.Core.dispatch dep c)
    (numbered : Numbered c dep.progId) (start : Inv c)
    (keeps : ∀ a b, Numbered a dep.progId → Step dep.progId a b → Inv a → Inv b) :
    Numbered c' dep.progId ∧ Inv c' := by
  have next : ∀ a b, Numbered a dep.progId → Step dep.progId a b → Numbered b dep.progId := by
    intro a b numbered step d k is
    rcases step.markets d k is with ⟨was, rules⟩ | ⟨live, _, below⟩
    · obtain ⟨live, below⟩ := numbered d k was
      obtain ⟨now, up⟩ := step.dexes d live
      rw [counters_number rules]
      exact ⟨now, UInt64.lt_of_lt_of_le below up⟩
    · exact ⟨(step.dexes d live).1, below⟩
  have ours : dep.progId ≠ Pubkey.zero := reached.2.1
  induction path with
  | nil => exact ⟨numbered, start⟩
  | @entry a b _ e _ one _ ih =>
    have step : Step dep.progId a b := by
      cases e with
      | ours metas sg data calls => exact ops dep a b metas sg data calls reached numbered one
      | other p => exact other_step ours one
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
    exact ih ⟨entry, ne, c₀, _, fresh, append before (.entry one (.nil _))⟩ (next _ _ numbered step)
      (keeps _ _ numbered step start)
  | @reap a _ _ _ ih =>
    have step : Step dep.progId a (reapZeroLamportAccounts a) := step_reap ours
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
    exact ih ⟨entry, ne, c₀, _, fresh, append before (.reap (.nil _))⟩ (next _ _ numbered step)
      (keeps _ _ numbered step start)
  | @time a b _ _ slot accts _ ih =>
    have step : Step dep.progId a b := step_time accts
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
    exact ih ⟨entry, ne, c₀, _, fresh, append before (.time slot accts (.nil _))⟩ (next _ _ numbered step)
      (keeps _ _ numbered step start)

/-- Every market of a reached chain is numbered. -/
theorem reached_numbered (ops : OpsStep) {dep : Deployment} {c : Chain}
    (reached : Reached Percolator.Core.dispatch dep c) : Numbered c dep.progId := by
  obtain ⟨entry, ne, c₀, history, fresh, path⟩ := reached
  have start : Reached Percolator.Core.dispatch dep c₀ := ⟨entry, ne, c₀, [], fresh, .nil _⟩
  have none : Numbered c₀ dep.progId := fun _ k is => absurd is.1 (fresh k)
  exact (along ops (Inv := fun _ => True) path start none trivial fun _ _ _ _ _ => trivial).1

/-- **2a**, from the list of operations. -/
theorem rulesNeverChange (ops : OpsStep) : RulesNeverChange := by
  intro dep d k c c' reached was ⟨between, path⟩ is same
  have numbered := reached_numbered ops reached
  obtain ⟨live, below⟩ := numbered d k was
  let first := marketNow c k
  have end_ := along ops (Inv := fun x => LiveDex x dep.progId d ∧ first.marketId < (dexNow x d).nextMarketId ∧
      (IsMarket x dep.progId d k → OnlyMarketCounters first (marketNow x k) ∨
        first.marketId < (marketNow x k).marketId))
    path reached numbered ⟨live, below, fun _ => .inl (counters_refl _)⟩ (by
      intro a b numbered step ⟨live, below, market⟩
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

end Percolator.Core.Proofs.Never
