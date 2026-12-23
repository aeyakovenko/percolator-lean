import Percolator.Core.Proofs.HistoryRun
import Percolator.Core.Proofs.Booked

/-!
# The vault over a history

Along every history, the vault of a DEX that only the program signs for stays usable and holds what the DEX owes
(`money_reached`), if each operation shows `OpMoney`. Steps of other programs, time and the removal of empty accounts
are proved here.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never
open Percolator.Core.Audit.Headline (OnlyItSigns VaultUsable)
open Percolator.Core.Proofs.Booked

/-- `b` is the token account `a`, except for its balance and its SOL. -/
structure SameVault (a b : ChainAcct) : Prop where
  init : a.isInitSplTokenV1 → b.isInitSplTokenV1
  mint : b.splMint = a.splMint
  owner : b.splOwner = a.splOwner
  delegate : b.splDelegateOpt = a.splDelegateOpt
  close : b.splCloseAuthOpt = a.splCloseAuthOpt
  native : b.splIsNative = a.splIsNative
  funded : a.lamports ≠ 0 → b.lamports ≠ 0

theorem sameVault_refl {a b : ChainAcct} (same : b = a) : SameVault a b := by
  subst same
  exact ⟨id, rfl, rfl, rfl, rfl, rfl, id⟩

/-- The vault of the DEX is usable, holds SOL, and holds what the DEX owes. -/
def Safe (c : Chain) (pid dex : Pubkey) : Prop :=
  VaultUsable c dex ∧ (c.acctOrEmpty (vaultOf c dex)).lamports ≠ 0 ∧ VaultCovers c pid dex (vaultOf c dex)

structure Money (dep : Deployment) (c : Chain) : Prop where
  safe : ∀ d, DexOf c dep.progId d → OnlyItSigns dep (vaultOf c d) → Safe c dep.progId d
  apart : ∀ d e, DexOf c dep.progId d → DexOf c dep.progId e → vaultOf c d = vaultOf c e →
    OnlyItSigns dep (vaultOf c e) → d = e

/-- What one step owes: the DEXes that were there stay safe, and a new one starts safe with a vault of its own. -/
structure MoneyStep (dep : Deployment) (c c' : Chain) : Prop where
  keeps : ∀ d, DexOf c dep.progId d → OnlyItSigns dep (vaultOf c d) → Safe c dep.progId d → Safe c' dep.progId d
  starts : ∀ d, DexOf c' dep.progId d → ¬ DexOf c dep.progId d → OnlyItSigns dep (vaultOf c' d) →
    Safe c' dep.progId d ∧ ∀ e, DexOf c' dep.progId e → vaultOf c' e = vaultOf c' d → e = d

theorem vault_step {pid d : Pubkey} {c c' : Chain} (step : Step pid c c') (numbered : Numbered c pid)
    (was : DexOf c pid d) : DexOf c' pid d ∧ vaultOf c' d = vaultOf c d ∧
    (dexNow c' d).quoteMint = (dexNow c d).quoteMint := by
  have live : LiveDex c pid d := ⟨was, (numbered.dexes d was).1⟩
  have keys := step.keys d live
  refine ⟨(step.dexes d live).1.1, ?_, ?_⟩
  · unfold vaultOf
    rw [keys]
  · rw [keys]

theorem money_step {dep : Deployment} {c c' : Chain} (old : Money dep c) (step : Step dep.progId c c')
    (numbered : Numbered c dep.progId) (does : MoneyStep dep c c') : Money dep c' := by
  have safe : ∀ d, DexOf c' dep.progId d → OnlyItSigns dep (vaultOf c' d) → Safe c' dep.progId d := by
    intro d is only
    by_cases was : DexOf c dep.progId d
    · have before := vault_step step numbered was
      rw [before.2.1] at only
      exact does.keeps d was only (old.safe d was only)
    · exact (does.starts d is was only).1
  refine ⟨safe, fun d e isD isE same only => ?_⟩
  have onlyD : OnlyItSigns dep (vaultOf c' d) := same ▸ only
  by_cases wasD : DexOf c dep.progId d
  · by_cases wasE : DexOf c dep.progId e
    · have d_ := (vault_step step numbered wasD).2.1
      have e_ := (vault_step step numbered wasE).2.1
      rw [d_, e_] at same
      rw [e_] at only
      exact old.apart d e wasD wasE same only
    · exact (does.starts e isE wasE only).2 d isD same
  · exact ((does.starts d isD wasD onlyD).2 e isE same.symm).symm

/-- A safe vault stays safe if it stays the same token account, its balance covers what it did, and no account records
    more. -/
theorem safe_of {pid d : Pubkey} {c c' : Chain} (step : Step pid c c') (numbered : Numbered c pid)
    (was : DexOf c pid d) (old : Safe c pid d)
    (same : SameVault (c.acctOrEmpty (vaultOf c d)) (c'.acctOrEmpty (vaultOf c d)))
    (covers : VaultCovers c' pid d (vaultOf c d)) : Safe c' pid d := by
  obtain ⟨usable, funded, -⟩ := old
  obtain ⟨-, vault, mint⟩ := vault_step step numbered was
  obtain ⟨init, mintIs, owner, delegate, close, native⟩ := usable
  refine ⟨?_, ?_, ?_⟩
  · change (c'.acctOrEmpty (vaultOf c' d)).isInitSplTokenV1 ∧
      (c'.acctOrEmpty (vaultOf c' d)).splMint = (dexNow c' d).quoteMint ∧
      (c'.acctOrEmpty (vaultOf c' d)).splOwner = vaultOf c' d ∧
      (c'.acctOrEmpty (vaultOf c' d)).splDelegateOpt = 0 ∧
      (c'.acctOrEmpty (vaultOf c' d)).splCloseAuthOpt = 0 ∧ (c'.acctOrEmpty (vaultOf c' d)).splIsNative = 0
    rw [vault, mint]
    exact ⟨same.init init, same.mint.trans mintIs, same.owner.trans owner, same.delegate.trans delegate,
      same.close.trans close, same.native.trans native⟩
  · rw [vault]
    exact same.funded funded
  · rw [vault]
    exact covers

private theorem covers_le {pid d v : Pubkey} {c c' : Chain} (old : VaultCovers c pid d v)
    (owed : ∀ k, owedBy c' pid d k ≤ owedBy c pid d k) (more : tokens c v ≤ tokens c' v) : VaultCovers c' pid d v := by
  intro ks once
  refine Nat.le_trans ?_ (Nat.le_trans (old ks once) more)
  unfold owedByAll
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (owed k) (ih (List.nodup_cons.mp once).2)

private theorem owedBy_congr {pid d k : Pubkey} {c c' : Chain}
    (owner : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)
    (data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) : owedBy c' pid d k = owedBy c pid d k := by
  have m : MarketOf c' pid d k ↔ MarketOf c pid d k := by unfold MarketOf marketAt; rw [owner, data]
  have p : PortfolioOf c' pid d k ↔ PortfolioOf c pid d k := by unfold PortfolioOf portfolioAt; rw [owner, data]
  simp only [owedBy, m, p, marketAt, portfolioAt, data]

private theorem vault_init {pid d : Pubkey} {c : Chain} (old : Safe c pid d) :
    (c.acctOrEmpty (vaultOf c d)).isInitSplTokenV1 := old.1.1

/-! ### Steps without a call of this program -/

/-- A step that leaves no new DEX, makes no account record more, and keeps every vault that only the program signs for,
    with at least its tokens. -/
theorem moneyStep_outside {dep : Deployment} {c c' : Chain} (step : Step dep.progId c c')
    (numbered : Numbered c dep.progId) (news : ∀ d, DexOf c' dep.progId d → DexOf c dep.progId d)
    (owed : ∀ d k, owedBy c' dep.progId d k ≤ owedBy c dep.progId d k)
    (vaults : ∀ v, OnlyItSigns dep v → (c.acctOrEmpty v).isInitSplTokenV1 → (c.acctOrEmpty v).lamports ≠ 0 →
      (c.acctOrEmpty v).splDelegateOpt = 0 → (c.acctOrEmpty v).splCloseAuthOpt = 0 → (c.acctOrEmpty v).splOwner = v →
      SameVault (c.acctOrEmpty v) (c'.acctOrEmpty v) ∧
      (c.acctOrEmpty v).splAmount.toNat ≤ (c'.acctOrEmpty v).splAmount.toNat) : MoneyStep dep c c' := by
  refine ⟨fun d was only old => ?_, fun d is new => absurd (news d is) new⟩
  have usable := old.1
  obtain ⟨same, more⟩ := vaults _ only (vault_init old) old.2.1 usable.2.2.2.1 usable.2.2.2.2.1 usable.2.2.1
  refine safe_of step numbered was old same (covers_le old.2.2 (owed d) ?_)
  rw [tokens_eq (.inl (vault_init old).1), tokens_eq (.inl (same.init (vault_init old)).1)]
  exact more

theorem moneyStep_time {dep : Deployment} {c c' : Chain} (numbered : Numbered c dep.progId)
    (accts : c'.accts = c.accts) : MoneyStep dep c c' := by
  have same : ∀ k, c'.acctOrEmpty k = c.acctOrEmpty k := fun k => by
    unfold Chain.acctOrEmpty
    rw [accts]
  refine moneyStep_outside (step_time accts) numbered (fun d is => ?_) (fun d k => ?_) fun v _ _ _ _ _ _ => ?_
  · unfold DexOf at is ⊢
    rwa [same] at is
  · rw [owedBy_same (same k)]
    exact Nat.le_refl _
  · rw [same]
    exact ⟨sameVault_refl rfl, Nat.le_refl _⟩

theorem moneyStep_reap {dep : Deployment} {c : Chain} (ours : dep.progId ≠ Pubkey.zero)
    (numbered : Numbered c dep.progId) : MoneyStep dep c (reapZeroLamportAccounts c) := by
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
  refine moneyStep_outside (step_reap ours) numbered (fun d is => ?_) (fun d k => ?_) fun v _ _ funded _ _ _ => ?_
  · rcases either d with same | ⟨gone, -⟩
    · unfold DexOf at is ⊢
      rwa [same] at is
    · exact absurd (is.1.symm.trans gone) ours
  · rcases either k with same | ⟨gone, -⟩
    · rw [owedBy_same same]
      exact Nat.le_refl _
    · rw [owedBy_owner (by rw [gone]; exact Ne.symm ours)]
      exact Nat.zero_le _
  · rcases either v with same | ⟨-, empty⟩
    · rw [same]
      exact ⟨sameVault_refl rfl, Nat.le_refl _⟩
    · exact absurd empty funded

theorem moneyStep_other {dep : Deployment} {c c' : Chain} {p : Pubkey} (ours : dep.progId ≠ Pubkey.zero)
    (numbered : Numbered c dep.progId) (step : EntryStep dep c (.other p) c') : MoneyStep dep c c' := by
  have records := other_records ours step
  have history := other_step ours step
  refine moneyStep_outside history numbered (fun d is => ?_) (fun d k => ?_) fun v only init funded free open_ own => ?_
  · obtain ⟨owner, data⟩ := records d d (.inr (.inr is))
    unfold DexOf at is ⊢
    rwa [owner, data] at is
  · by_cases is : MarketOf c' dep.progId d k ∨ PortfolioOf c' dep.progId d k
    · obtain ⟨owner, data⟩ := records d k (is.imp id .inl)
      rw [owedBy_congr owner data]
      exact Nat.le_refl _
    · have none_ : owedBy c' dep.progId d k = 0 :=
        (ite_eq_right fun m => is (.inl m)).trans (ite_eq_right fun q => is (.inr q))
      rw [none_]
      exact Nat.zero_le _
  · cases step with
    | other notOurs rules _ =>
      have cannot : ExternalCannotSign dep.isOffCurve dep.isProgPda dep.userSigns v := .inl ⟨only.1, only.2.1⟩
      cases get : c.accts v with
      | none =>
        refine absurd init.2.1 ?_
        simp only [Chain.acctOrEmpty, get]
        decide
      | some a =>
        have here : c.acctOrEmpty v = a := by simp only [Chain.acctOrEmpty, get]
        rw [here] at init funded free open_ own ⊢
        have positive : ∀ n : UInt64, a.lamports.toNat ≤ n.toNat → n ≠ 0 := by
          intro n more zero
          rw [zero] at more
          exact funded (UInt64.toNat_inj.mp (Nat.le_zero.mp more))
        by_cases token : p = splTokenProgId
        · obtain ⟨signers, valid, rule⟩ := rules.splTokenRule token
          rcases rule v a get init with
            ⟨a', after, init', mint, owner, delegate, -, close, -, amount, more, native⟩ | signed | ⟨set, -⟩ | ⟨set, -⟩
          · have now : c'.acctOrEmpty v = a' := by simp only [Chain.acctOrEmpty, after]
            rw [now]
            exact ⟨⟨fun _ => init', mint, owner, delegate, close, native, fun _ => positive _ more⟩, amount⟩
          · exact absurd (own ▸ cannot) (valid _ signed)
          · exact absurd free set
          · exact absurd open_ set
        · obtain ⟨lamports, more, after⟩ := rules.ownerRule v a get (by rw [init.1]; exact Ne.symm token)
          have now : c'.acctOrEmpty v = { a with lamports := lamports } := by simp only [Chain.acctOrEmpty, after]
          rw [now]
          exact ⟨⟨id, rfl, rfl, rfl, rfl, rfl, fun _ => positive _ more⟩, Nat.le_refl _⟩

/-! ### The history -/

/-- What one operation shows about the vaults, for every call of it in a reached chain. -/
def OpMoney (op : UInt8) : Prop := ∀ (dep : Deployment) (c c' : Chain) metas sg data calls,
  Reached Percolator.Core.program dep c → Numbered c dep.progId → (∀ dex, Positions.Sane c dep.progId dex) →
  Money dep c → byteArrayRead data 0 = op → EntryStep dep c (.ours metas sg data calls) c' →
  Step dep.progId c c' → MoneyStep dep c c'

theorem money_reached (ops : OpsStep) (each : ∀ op, OpMoney op) {dep : Deployment} {c : Chain}
    (reached : Reached Percolator.Core.program dep c) : Money dep c := by
  obtain ⟨entry, ne, c₀, history, fresh, path⟩ := reached
  have start : Reached Percolator.Core.program dep c₀ := ⟨entry, ne, c₀, [], fresh, .nil _⟩
  have money : Money dep c₀ := ⟨fun d is => absurd is.1 (fresh d), fun d _ is => absurd is.1 (fresh d)⟩
  clear entry ne fresh
  induction path with
  | nil => exact money
  | @entry a b _ e rest one _ ih =>
    have numbered := reached_numbered ops start
    have sane := (reached_sane ops start).2
    have ours : dep.progId ≠ Pubkey.zero := start.2.1
    have both : Step dep.progId a b ∧ MoneyStep dep a b := by
      cases e with
      | ours metas sg data calls =>
        have step := (ops dep a b metas sg data calls start numbered sane one).1
        exact ⟨step, each _ dep a b metas sg data calls start numbered sane money rfl one step⟩
      | other p => exact ⟨other_step ours one, moneyStep_other ours numbered one⟩
    refine ih ?_ (money_step money both.1 numbered both.2)
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := start
    exact ⟨entry, ne, c₀, _, fresh, path_append before (.entry one (.nil _))⟩
  | @reap a _ _ _ ih =>
    have numbered := reached_numbered ops start
    have ours : dep.progId ≠ Pubkey.zero := start.2.1
    refine ih ?_ (money_step money (step_reap ours) numbered (moneyStep_reap ours numbered))
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := start
    exact ⟨entry, ne, c₀, _, fresh, path_append before (.reap (.nil _))⟩
  | @time a b _ _ slot accts _ ih =>
    have numbered := reached_numbered ops start
    refine ih ?_ (money_step money (step_time accts) numbered (moneyStep_time numbered accts))
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := start
    exact ⟨entry, ne, c₀, _, fresh, path_append before (.time slot accts (.nil _))⟩

end Percolator.Core.Proofs.Never
