import Percolator.Core.Proofs.HistoryOps

/-!
# One step changes the records of one DEX only

`OneDex` is what a step shows: there is a DEX such that every record of another one keeps its data and its owner, a
record that the step makes included. `dexesAreApart` gets sentence 4 of the never page from it: the vault of the other
DEX follows from the books (`MoneyStep.books`), because none of its records moved.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Apart

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.Never Percolator.Core.Proofs.Booked

/-- Account `k` keeps its data and its owner, unless it is a record of `x` only. -/
def Only (pid x : Pubkey) (c c' : Chain) (k : Pubkey) : Prop :=
  ∀ y, y ≠ x → OfDex c pid y k ∨ OfDex c' pid y k →
    (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧ (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner

def OneDex (pid : Pubkey) (c c' : Chain) : Prop := ∃ x, ∀ k, Only pid x c c' k

/-- One for each `IxOp`. -/
def ApartOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (c c' : Chain) metas sg data calls,
  Reached Percolator.Core.program dep c → Numbered c dep.progId → (∀ dex, Sane c dep.progId dex) →
  byteArrayRead data 0 = op → EntryStep dep c (.ours metas sg data calls) c' → OneDex dep.progId c c'

/-! ### The kinds of account -/

theorem Only.same {pid x k : Pubkey} {c c' : Chain} (data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data)
    (owner : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner) : Only pid x c c' k :=
  fun _ _ _ => ⟨data, owner⟩

/-- If `k` is a record in `c`, it is one of `x`. -/
def Home (x : Pubkey) (c : Chain) (k : Pubkey) : Prop := ∀ pid y, OfDex c pid y k → y = x

theorem Only.home {pid x k : Pubkey} {c c' : Chain} (before : Home x c k) (after : Home x c' k) : Only pid x c c' k :=
  fun y ne is => absurd (is.elim (before pid y) (after pid y)) ne

private theorem sizes : Rec.Market.size.toNat ≠ Rec.Dex.size.toNat ∧
    Rec.Portfolio.accountSize.toNat ≠ Rec.Dex.size.toNat ∧
    Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide

theorem Home.market {x k : Pubkey} {c : Chain} (size : (c.acctOrEmpty k).data.size = Rec.Market.size.toNat)
    (dex : (marketAt c k).dex = x) : Home x c k := by
  rintro pid y (⟨rfl, is⟩ | is | is)
  · exact absurd (size.symm.trans is.2.1) sizes.1
  · exact is.2.2.2.symm.trans dex
  · exact absurd (is.2.1.symm.trans size) sizes.2.2

theorem Home.portfolio {x k : Pubkey} {c : Chain}
    (size : (c.acctOrEmpty k).data.size = Rec.Portfolio.accountSize.toNat) (dex : (portfolioAt c k).dex = x) :
    Home x c k := by
  rintro pid y (⟨rfl, is⟩ | is | is)
  · exact absurd (size.symm.trans is.2.1) sizes.2.1
  · exact absurd (size.symm.trans is.2.1) sizes.2.2
  · exact is.2.2.2.symm.trans dex

theorem Home.dex {x : Pubkey} {c : Chain} (size : (c.acctOrEmpty x).data.size = Rec.Dex.size.toNat) : Home x c x := by
  rintro pid y (⟨same, -⟩ | is | is)
  · exact same.symm
  · exact absurd (is.2.1.symm.trans size) sizes.1
  · exact absurd (is.2.1.symm.trans size) sizes.2.1

/-- An account of no record's length. -/
theorem Home.none {x k : Pubkey} {c : Chain}
    (size : (c.acctOrEmpty k).data.size = 165 ∨ (c.acctOrEmpty k).data.size = 0) : Home x c k := by
  have no : ∀ n : Nat, n = 165 ∨ n = 0 → n ≠ Rec.Dex.size.toNat ∧ n ≠ Rec.Market.size.toNat ∧
      n ≠ Rec.Portfolio.accountSize.toNat := by
    rintro n (rfl | rfl)
    all_goals decide
  obtain ⟨d, m, p⟩ := no _ size
  rintro pid y (⟨rfl, is⟩ | is | is)
  · exact absurd is.2.1 d
  · exact absurd is.2.1 m
  · exact absurd is.2.1 p

/-- An account that was never used is no record: its first four bytes are 0. -/
theorem Home.blank {x k : Pubkey} {c : Chain} (zero : byteArrayReadU32 (c.acctOrEmpty k).data 0 = 0) : Home x c k := by
  have no : (0 : UInt32) ≠ Rec.Dex.marker ∧ (0 : UInt32) ≠ Rec.Market.marker ∧
      (0 : UInt32) ≠ Rec.Portfolio.marker := by decide
  rintro pid y (⟨rfl, is⟩ | is | is)
  · exact absurd (zero.symm.trans is.2.2) no.1
  · exact absurd (zero.symm.trans is.2.2.1) no.2.1
  · exact absurd (zero.symm.trans is.2.2.1) no.2.2

/-- Only the accounts in `keys` change. -/
theorem of_keys {pid x : Pubkey} {c c' : Chain} (keys : List Pubkey)
    (rest : ∀ k ∉ keys, c'.acctOrEmpty k = c.acctOrEmpty k) (each : ∀ k ∈ keys, Only pid x c c' k) :
    OneDex pid c c' := ⟨x, fun k => by
  by_cases mine : k ∈ keys
  · exact each k mine
  · exact .same (by rw [rest k mine]) (by rw [rest k mine])⟩

/-! ### From the instruction to the end of the transaction -/

private theorem ofDex_size {c : Chain} {pid y k : Pubkey} (is : OfDex c pid y k) :
    (c.acctOrEmpty k).data.size ≠ 0 := by
  have no : Rec.Dex.size.toNat ≠ 0 ∧ Rec.Market.size.toNat ≠ 0 ∧ Rec.Portfolio.accountSize.toNat ≠ 0 := by decide
  rcases is with ⟨rfl, is⟩ | is | is
  · exact is.2.1 ▸ no.1
  · exact is.2.1 ▸ no.2.1
  · exact is.2.1 ▸ no.2.2

theorem of_after {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    (step : Step d.pid d.c d.committed) (numbered : Numbered d.c d.pid)
    (sane : ∀ dex, Sane d.committed d.pid dex) (one : OneDex d.pid d.c d.after) : OneDex d.pid d.c d.committed := by
  obtain ⟨x, each⟩ := one
  refine ⟨x, fun k y ne is => ?_⟩
  have either := removed d.c d.committed k
  rw [← d.after_eq ok] at either
  rcases either with eq | ⟨-, empty, zero, -⟩
  · have result := each k y ne (is.imp id fun now => by
      rcases now with ⟨rfl, now⟩ | now | now
      · refine .inl ⟨rfl, ?_⟩
        unfold DexOf at now ⊢
        rwa [eq]
      · refine .inr (.inl ?_)
        unfold MarketOf marketAt at now ⊢
        rwa [eq]
      · refine .inr (.inr ?_)
        unfold PortfolioOf portfolioAt at now ⊢
        rwa [eq])
    rwa [eq] at result
  · rcases is with was | now
    · have kept := (each k y ne (.inl was)).1
      exact absurd (kept ▸ empty) (ofDex_size was)
    · refine absurd zero ?_
      rcases now with ⟨rfl, now⟩ | now | now
      · rcases step.fresh _ now with old | new
        · exact (step.dexes _ ⟨old, (numbered.dexes _ old).1⟩).1.2
        · exact new.1
      · exact (sane y).2.2.2 k (.inl now)
      · exact (sane y).2.2.2 k (.inr now)

/-- About the handler's own attempts, and about the chain right after the instruction. -/
theorem of_each {op : UInt8} {run : Ptr → SolanaM Unit} (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ d : Attempt run op 0, d.ok → Numbered d.c d.pid → (∀ dex, Sane d.c d.pid dex) →
      OneDex d.pid d.c d.after) : ApartOpStep op :=
  fun dep c c' metas sg data calls reached numbered sane byte step => by
    have after := saneOpStep_all op dep c c' metas sg data calls reached numbered sane byte step
    exact of_handler routed (Q := fun a b => a = c → Step dep.progId c b ∧ (∀ dex, Sane b dep.progId dex) →
        OneDex dep.progId a b)
      reached byte step (fun d ok pid same _ after => by
        rw [← pid, ← same] at after
        rw [← pid, ← same] at numbered sane
        rw [← pid]
        exact of_after d ok after.1 numbered after.2 (each d ok numbered sane)) rfl after

/-! ### The sentence -/

/-- **Sentence 4 of the never page.** -/
theorem dexesAreApart (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, ApartOpStep op) :
    Audit.Never.DexesAreApart := by
  intro dep a b k j c c' e ⟨reached, isA, one⟩ isB ne onlyIt isK changed isJ
  have numbered := reached_numbered opsStep reached
  have money := HistoryMoneyAll.vaults_cover opsStep reached
  have touches : OneDex dep.progId c c' := by
    cases e with
    | ours metas sg data calls =>
      have entry : dep.entrypoint = Percolator.Core.program := reached.1
      obtain ⟨bounds, ran⟩ := one.ran
      rw [entry] at ran
      exact each _ (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2 dep c c' metas sg data calls reached numbered
        (reached_sane opsStep reached).2 rfl one
    | other p =>
      refine absurd ?_ changed
      rcases isK with was | now
      · have owner : (c.acctOrEmpty k).owner = dep.progId := by
          rcases was with ⟨rfl, is⟩ | is | is
          all_goals exact is.1
        exact (other_data reached.2.1 one k owner).2.1
      · refine (other_records reached.2.1 one a k ?_).2
        rcases now with ⟨rfl, is⟩ | is | is
        · exact .inr (.inr is)
        · exact .inl is
        · exact .inr (.inl is)
  obtain ⟨x, only⟩ := touches
  have isX : a = x := Decidable.byContradiction fun other => changed (only k a other isK).1
  have other : b ≠ x := fun same => ne (isX.trans same.symm)
  refine ⟨(only j b other (.inl isJ)).1, ?_⟩
  -- no record of `b` moved, so the books say that its vault did not fall
  have does := (money_entry opsStep HistoryMoneyAll.opMoney_all reached money one).2
  obtain ⟨mine, -, gained, -⟩ := does.books b isB onlyIt (money.safe b isB onlyIt)
  have owed : ∀ r, owedBy c' dep.progId b r = owedBy c dep.progId b r := by
    intro r
    by_cases record : OfDex c dep.progId b r ∨ OfDex c' dep.progId b r
    · obtain ⟨data, owner⟩ := only r b other record
      unfold owedBy MarketOf PortfolioOf marketAt portfolioAt
      simp only [data, owner]
      congr
    · have none_ : ∀ s : Chain, ¬ OfDex s dep.progId b r → owedBy s dep.progId b r = 0 := fun s no =>
        (ite_eq_right fun m => no (.inr (.inl m))).trans (ite_eq_right fun p => no (.inr (.inr p)))
      rw [none_ c fun is => record (.inl is), none_ c' fun is => record (.inr is)]
  have sum : owedByAll c' dep.progId b mine = owedByAll c dep.progId b mine := by
    unfold owedByAll
    rw [List.map_congr_left fun r _ => owed r]
  omega

end Percolator.Core.Proofs.Apart
