import Percolator.Core.Audit.OwnerOps
import Percolator.Core.Audit.WithdrawCollateral
import Percolator.Core.Proofs.Claim
import Percolator.Core.Proofs.CreateMarketSane
import Percolator.Core.Proofs.OwnerOps
import Percolator.Core.Proofs.PayIn
import Percolator.Core.Proofs.PotPayout
import LeanSVM.Verify.Hygiene

/-!
# `TheMoneyIsThere` of seven pages follows from the sentences that stay

Each old sentence with its old text. Its premises are sentences of the same page, nothing else about the program: the
other lemmas used here speak of any records (`Booked`), any market (`settled_sum`) or any call.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.OldMoney.PayInPage
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core
open Percolator.Core.Audit.Positions Percolator.Core.Audit.Payment
open Percolator.Core.Audit.PayIn

/-- 6. The money stays complete. What the goal records grows by exactly the tokens that arrive in the vault, and nothing
    else that this program records changes. For every other dex nothing changes, if its own vault is locked. -/
def TheMoneyIsThere : Prop := ∀ (kind : Goal) (d : Call kind), d.ok →
  FundedTransfer d.source.old d.vault.old d.amount →
  MoneyBooked d.pid d.dex.key d.vault.key [d.goal.key] d.c d.after ∧
  ∀ dex vault, dex ≠ d.dex.key → vault ≠ d.vault.key → Locked d.c d.pid d.sg vault →
    MoneyBooked d.pid dex vault [] d.c d.after

theorem books (onlyIf : PayIn.OnlyIf) (goalGetsIt : GoalGetsIt)
    (nothingElseChanges : NothingElseChanges) (tokensArrive : TokensArrive) (kind : Goal) (d : Call kind) (ok : d.ok)
    (stays : d.committed.acctOrEmpty d.vault.key = d.after.acctOrEmpty d.vault.key) :
    MoneyBooked d.pid d.dex.key d.vault.key [d.goal.key] d.c d.after ∧
    ∀ dex vault, dex ≠ d.dex.key → vault ≠ d.vault.key → Locked d.c d.pid d.sg vault →
      MoneyBooked d.pid dex vault [] d.c d.after := by
  have moved := (tokensArrive kind d ok).2.2.2
  have vaultOld : (d.c.acctOrEmpty d.vault.key).data.size = 165 := moved.destination.2.1
  have vaultNow : (d.after.acctOrEmpty d.vault.key).data.size = 165 := by
    rw [← stays]
    exact moved.destinationBytes.2.1.trans vaultOld
  have sourceOld : (d.c.acctOrEmpty d.source.key).data.size = 165 := moved.source.2.1
  have sourceNow : (d.after.acctOrEmpty d.source.key).data.size ≠ Rec.Market.size.toNat ∧
      (d.after.acctOrEmpty d.source.key).data.size ≠ Rec.Portfolio.accountSize.toNat := by
    have token : (d.committed.acctOrEmpty d.source.key).data.size = 165 := moved.sourceBytes.2.1.trans sourceOld
    have sizes : (165 : Nat) ≠ Rec.Market.size.toNat ∧ (165 : Nat) ≠ Rec.Portfolio.accountSize.toNat ∧
        (0 : Nat) ≠ Rec.Market.size.toNat ∧ (0 : Nat) ≠ Rec.Portfolio.accountSize.toNat := by decide
    have either : (d.after.acctOrEmpty d.source.key).data.size = 165 ∨
        (d.after.acctOrEmpty d.source.key).data.size = 0 := by
      rw [d.after_eq ok]
      cases get : d.committed.accts d.source.key with
      | none =>
        have none_ : (removeEmptied d.c d.committed).acctOrEmpty d.source.key =
            d.committed.acctOrEmpty d.source.key := by
          simp [removeEmptied, Chain.acctOrEmpty, get]
        rw [none_]
        exact .inl token
      | some a =>
        by_cases gone : a.lamports = 0 ∧ ¬ SameAcct (d.committed.acctOrEmpty d.source.key)
            (d.c.acctOrEmpty d.source.key)
        · have empty : (removeEmptied d.c d.committed).accts d.source.key = none := by
            simp only [removeEmptied, get, ite_eq_left gone]
          exact .inr (by simp [Chain.acctOrEmpty, empty])
        · have kept : (removeEmptied d.c d.committed).accts d.source.key = some a := by
            simp only [removeEmptied, get, ite_eq_right gone]
          rw [show (removeEmptied d.c d.committed).acctOrEmpty d.source.key =
            d.committed.acctOrEmpty d.source.key by simp [Chain.acctOrEmpty, kept, get]]
          exact .inl token
    rcases either with size | size <;> rw [size]
    · exact ⟨sizes.1, sizes.2.1⟩
    · exact ⟨sizes.2.2.1, sizes.2.2.2⟩
  have allowed := onlyIf.1 kind d ok
  obtain ⟨_, _, _, _, _, _, _, takes, signed, -, -, -, -, -, -, room⟩ := allowed
  obtain ⟨record, dexIs, isOpen⟩ := (takes_iff ..).mp takes
  obtain ⟨sum, -, taken, -⟩ := goalGetsIt kind d ok
  obtain ⟨now, -, -⟩ := (takes_iff ..).mp taken
  have others (dx k : Pubkey) (ne : k ≠ d.goal.key) : owedBy d.after d.pid dx k = owedBy d.c d.pid dx k := by
    have sized {c : Chain} (size : (c.acctOrEmpty k).data.size = 165) : owedBy c d.pid dx k = 0 :=
      Proofs.Booked.owedBy_size (by rw [size]; decide) (by rw [size]; decide)
    by_cases v : k = d.vault.key
    · subst v
      rw [sized vaultNow, sized vaultOld]
    by_cases t : k = d.source.key
    · subst t
      rw [sized sourceOld]
      exact Proofs.Booked.owedBy_size sourceNow.1 sourceNow.2
    exact Proofs.Booked.owedBy_same (d.after_of_onlyChanges ok (nothingElseChanges kind d ok).1 (by simp [ne, v, t]))
  have goalNow : d.after.acctOrEmpty d.goal.key = d.goal.new := rfl
  have goalOld : d.c.acctOrEmpty d.goal.key = d.goal.old := rfl
  have mine : owedBy d.after d.pid d.dex.key d.goal.key =
      owedBy d.c d.pid d.dex.key d.goal.key + d.amount.toNat := by
    have added (a b : UInt64) (fits : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]
    cases kind
    · have pfl (c : Chain) (a : ChainAcct) (is : c.acctOrEmpty d.goal.key = a)
          (r : IsRecord a d.pid Rec.Portfolio.accountSize Rec.Portfolio.marker)
          (dx : (Rec.Portfolio.readBytes a.data).dex = d.dex.key) :
          PortfolioOf c d.pid d.dex.key d.goal.key ∧
            portfolioAt c d.goal.key = Rec.Portfolio.readBytes a.data := by
        have view : portfolioAt c d.goal.key = Rec.Portfolio.readBytes a.data := by
          unfold portfolioAt
          rw [is]
        refine ⟨?_, view⟩
        unfold PortfolioOf
        rw [view, is]
        exact ⟨r.2.1, r.2.2.1, r.2.2.2, dx⟩
      have sameDex : (Rec.Portfolio.readBytes d.goal.new.data).dex = d.dex.key := by
        have := (takes_iff ..).mp taken
        exact this.2.1
      obtain ⟨isNew, viewNew⟩ := pfl d.after d.goal.new goalNow now sameDex
      obtain ⟨isOld, viewOld⟩ := pfl d.c d.goal.old goalOld record dexIs
      rw [Proofs.Booked.owedBy_portfolio isNew, Proofs.Booked.owedBy_portfolio isOld, ite_eq_left rfl,
        ite_eq_left rfl, viewNew, viewOld]
      change Rec.Portfolio.readBytes d.goal.new.data = _ at sum
      rw [sum]
      have more := added (Rec.Portfolio.readBytes d.goal.old.data).capital d.amount room
      dsimp only
      omega
    all_goals
      have mkt (c : Chain) (a : ChainAcct) (is : c.acctOrEmpty d.goal.key = a)
          (r : IsRecord a d.pid Rec.Market.size Rec.Market.marker)
          (dx : (Rec.Market.readBytes a.data).dex = d.dex.key) :
          MarketOf c d.pid d.dex.key d.goal.key ∧
            marketAt c d.goal.key = Rec.Market.readBytes a.data := by
        have view : marketAt c d.goal.key = Rec.Market.readBytes a.data := by
          unfold marketAt
          rw [is]
        refine ⟨?_, view⟩
        unfold MarketOf
        rw [view, is]
        exact ⟨r.2.1, r.2.2.1, r.2.2.2, dx⟩
      have sameDex : (Rec.Market.readBytes d.goal.new.data).dex = d.dex.key := by
        have := (takes_iff ..).mp taken
        exact this.2.1
      obtain ⟨isNew, viewNew⟩ := mkt d.after d.goal.new goalNow now sameDex
      obtain ⟨isOld, viewOld⟩ := mkt d.c d.goal.old goalOld record dexIs
      rw [Proofs.Booked.owedBy_market isNew, Proofs.Booked.owedBy_market isOld, ite_eq_left rfl,
        ite_eq_left rfl, viewNew, viewOld]
      change Rec.Market.readBytes d.goal.new.data = _ at sum
      rw [sum]
    · have more := added (Rec.Market.readBytes d.goal.old.data).insurance d.amount room
      simp only 
      omega
    · have more := added (Rec.Market.readBytes d.goal.old.data).buffer d.amount room
      simp only 
      omega
  have vaultToken : tokens d.after d.vault.key = tokens d.c d.vault.key + d.amount.toNat := by
    have owner : (d.after.acctOrEmpty d.vault.key).owner = splTokenProgId := by
      rw [← stays]
      exact moved.destinationBytes.1.trans moved.destination.1
    rw [Proofs.Booked.tokens_eq (.inl owner), Proofs.Booked.tokens_eq (.inl moved.destination.1), ← stays]
    exact moved.arrived
  refine ⟨⟨?_, fun k out => others _ k (by simpa using out)⟩, fun dex vault otherDex otherVault locked => ?_⟩
  · simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  · have notSource : vault ≠ d.source.key := by
      rintro rfl
      rcases moved.allowed with own | ⟨delegate, -, -⟩
      · exact locked.2.2.2 (locked.2.1.symm.trans own ▸ signed)
      · exact absurd (locked.2.2.1.symm.trans delegate) (by decide)
    have notGoal : vault ≠ d.goal.key := by
      intro e
      have size : (d.c.acctOrEmpty d.goal.key).data.size = kind.size.toNat := record.2.2.1
      have owned : (d.c.acctOrEmpty d.goal.key).owner = d.pid := record.2.1
      exact locked.1 (e ▸ owned)
    have kept := d.after_of_onlyChanges ok (nothingElseChanges kind d ok).1 (k := vault) (by simp [notGoal, notSource, otherVault])
    refine ⟨by simp only [owedByAll, List.map_nil, List.sum_nil, tokens, kept], fun k _ => ?_⟩
    by_cases here : k = d.goal.key
    · subst here
      have zero (c : Chain) (a : ChainAcct) (is : c.acctOrEmpty d.goal.key = a)
          (r : IsRecord a d.pid kind.size kind.marker) (dx : kind.dexOf a.data = d.dex.key) :
          owedBy c d.pid dex d.goal.key = 0 := by
        have notDex : ¬ d.dex.key = dex := fun e => otherDex e.symm
        cases kind
        all_goals
          have r' := r
          first
            | have view : portfolioAt c d.goal.key = Rec.Portfolio.readBytes a.data := by
                unfold portfolioAt
                rw [is]
              have isP : PortfolioOf c d.pid d.dex.key d.goal.key := by
                unfold PortfolioOf
                rw [view, is]
                exact ⟨r.2.1, r.2.2.1, r.2.2.2, dx⟩
              rw [Proofs.Booked.owedBy_portfolio isP, ite_eq_right notDex]
            | have view : marketAt c d.goal.key = Rec.Market.readBytes a.data := by
                unfold marketAt
                rw [is]
              have isM : MarketOf c d.pid d.dex.key d.goal.key := by
                unfold MarketOf
                rw [view, is]
                exact ⟨r.2.1, r.2.2.1, r.2.2.2, dx⟩
              rw [Proofs.Booked.owedBy_market isM, ite_eq_right notDex]
      obtain ⟨-, newDex, -⟩ := (takes_iff ..).mp taken
      rw [zero d.after d.goal.new goalNow now newDex, zero d.c d.goal.old goalOld record dexIs]
    · exact others dex k here

theorem follows (onlyIf : PayIn.OnlyIf) (goalGetsIt : GoalGetsIt)
    (nothingElseChanges : NothingElseChanges) (tokensArrive : TokensArrive) :
    TheMoneyIsThere := by
  intro kind d ok funded
  have moved := (tokensArrive kind d ok).2.2.2
  refine books onlyIf goalGetsIt nothingElseChanges tokensArrive kind d ok (d.after_acct ok (.inl ?_)).symm
  obtain ⟨-, has, -⟩ := funded
  by_cases native : (d.c.acctOrEmpty d.source.key).splIsNative = 0
  · rw [moved.unwrapped native]
    exact has
  · intro empty
    have arrived := (moved.wrapped native).2
    rw [empty] at arrived
    simp only [UInt64.toNat_zero] at arrived
    exact has (UInt64.toNat_inj.mp (by
      change (d.c.acctOrEmpty d.vault.key).lamports.toNat = 0
      omega))

end Percolator.Core.Audit.OldMoney.PayInPage

namespace Percolator.Core.Audit.OldMoney.PotPayoutPage
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core
open Percolator.Core.Audit.Positions Percolator.Core.Audit.Payment
open Percolator.Core.Audit.PotPayout

/-- 6. The money stays complete. What the market records goes down by exactly the tokens that leave the vault, and
    nothing else that this program records changes. For every other dex nothing changes, if its own vault is locked and
    is not the receiving account (then it only gets more tokens). -/
def TheMoneyIsThere : Prop := ∀ (pot : Pot) (d : Call pot), d.ok →
  FundedTransfer d.vault.old d.dest.old d.amount →
  MoneyBooked d.pid d.dex.key d.vault.key [d.mkt.key] d.c d.after ∧
  ∀ dex vault, dex ≠ d.dex.key → vault ≠ d.vault.key → Locked d.c d.pid d.sg vault → vault ≠ d.dest.key →
    MoneyBooked d.pid dex vault [] d.c d.after

theorem marketAfter (onlyIf : PotPayout.OnlyIf) (onlyThisPotPays : OnlyThisPotPays) {pot : Pot} {d : Call pot}
    (ok : d.ok) :
    d.after.acctOrEmpty d.mkt.key = d.mkt.new ∧ marketAt d.after d.mkt.key =
      (pot.take d.mkt.before d.amount) ∧
    marketAt d.c d.mkt.key = d.mkt.before ∧
    (∀ dex, MarketOf d.after d.pid dex d.mkt.key ↔ MarketOf d.c d.pid dex d.mkt.key) ∧
    MarketOf d.c d.pid d.dex.key d.mkt.key := by
  obtain ⟨after, only, record⟩ := onlyThisPotPays pot d ok
  have old := (onlyIf.1 pot d ok)
  obtain ⟨_, _, _, _, _, _, _, market, dexIs, -⟩ := old
  have now : marketAt d.after d.mkt.key =
      (pot.take d.mkt.before d.amount) := by
    change Rec.Market.readBytes d.mkt.new.data = _
    exact after
  have before : marketAt d.c d.mkt.key = d.mkt.before := by
    rfl
  have sameDex : (pot.take d.mkt.before d.amount).dex = d.mkt.before.dex := by cases pot <;> rfl
  refine ⟨rfl, now, before, fun dex => ?_, ?_⟩
  · unfold MarketOf
    rw [now, before]
    change d.mkt.new.owner = d.pid ∧ d.mkt.new.data.size = Rec.Market.size.toNat ∧
        byteArrayReadU32 d.mkt.new.data 0 = Rec.Market.marker ∧ (pot.take d.mkt.before d.amount).dex = dex ↔
      d.mkt.old.owner = d.pid ∧ d.mkt.old.data.size = Rec.Market.size.toNat ∧
        byteArrayReadU32 d.mkt.old.data 0 = Rec.Market.marker ∧ d.mkt.before.dex = dex
    rw [sameDex, record.2.1, record.2.2.1, record.2.2.2, market.2.1, market.2.2.1, market.2.2.2]
  · unfold MarketOf
    rw [before]
    exact ⟨market.2.1, market.2.2.1, market.2.2.2, dexIs⟩

theorem follows (onlyIf : PotPayout.OnlyIf) (onlyThisPotPays : OnlyThisPotPays)
    (nothingElseChanges : NothingElseChanges) (tokensArrive : TokensArrive) : TheMoneyIsThere := by
  intro pot d ok funded
  have moved := d.transferredFunded ok (tokensArrive pot d ok).2.2 funded
  obtain ⟨vaultNow, destNow, vaultOld, destOld⟩ :=
    (⟨moved.sourceBytes.2.1.trans moved.source.2.1, moved.destinationBytes.2.1.trans moved.destination.2.1,
      moved.source.2.1, moved.destination.2.1⟩ : _ ∧ _ ∧ _ ∧ _)
  obtain ⟨_, now, before, same, market⟩ := marketAfter onlyIf onlyThisPotPays ok
  have enough : d.amount ≤ pot.held d.mkt.before := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, enough⟩ := onlyIf.1 pot d ok
    exact enough
  have others (dx k : Pubkey) (ne : k ≠ d.mkt.key) : owedBy d.after d.pid dx k = owedBy d.c d.pid dx k := by
    have sized {c : Chain} (size : (c.acctOrEmpty k).data.size = 165) : owedBy c d.pid dx k = 0 :=
      Proofs.Booked.owedBy_size (by rw [size]; decide) (by rw [size]; decide)
    by_cases v : k = d.vault.key
    · subst v
      rw [sized vaultNow, sized vaultOld]
    by_cases t : k = d.dest.key
    · subst t
      rw [sized destNow, sized destOld]
    exact Proofs.Booked.owedBy_same (d.after_of_onlyChanges ok (nothingElseChanges pot d ok).1 (by simp [ne, v, t]))
  have paid : d.amount.toNat ≤ (pot.held d.mkt.before).toNat := UInt64.le_iff_toNat_le.mp enough
  have mine : owedBy d.after d.pid d.dex.key d.mkt.key + d.amount.toNat =
      owedBy d.c d.pid d.dex.key d.mkt.key := by
    rw [Proofs.Booked.owedBy_market ((same _).mpr market), Proofs.Booked.owedBy_market market,
      ite_eq_left rfl, ite_eq_left rfl, now, before]
    cases pot
    all_goals
      have less := UInt64.toNat_sub_of_le _ _ enough
      simp only [Pot.take, Pot.held] at less paid ⊢
      omega
  have vaultToken : tokens d.after d.vault.key + d.amount.toNat = tokens d.c d.vault.key := by
    rw [Proofs.Booked.tokens_eq (.inl (moved.sourceBytes.1.trans moved.source.1)),
      Proofs.Booked.tokens_eq (.inl moved.source.1)]
    exact moved.left
  refine ⟨⟨?_, fun k out => others _ k (by simpa using out)⟩, fun dex vault otherDex otherVault locked notDest => ?_⟩
  · simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  · have notMarket : vault ≠ d.mkt.key := fun e => locked.1 (e ▸ market.1)
    have kept := d.after_of_onlyChanges ok (k := vault) (nothingElseChanges pot d ok).1 (by simp [notMarket, notDest, otherVault])
    refine ⟨by
      simp only [owedByAll, List.map_nil, List.sum_nil, tokens, kept], fun k _ => ?_⟩
    by_cases here : k = d.mkt.key
    · subst here
      rw [Proofs.Booked.owedBy_market ((same _).mpr market), Proofs.Booked.owedBy_market market,
        ite_eq_right (Ne.symm otherDex), ite_eq_right (Ne.symm otherDex)]
    · exact others dex k here

end Percolator.Core.Audit.OldMoney.PotPayoutPage

namespace Percolator.Core.Audit.OldMoney.OwnerOpsPage
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core
open Percolator.Core.Audit.Positions Percolator.Core.Audit.Payment
open Percolator.Core.Audit.OwnerOps

/-- No record of the DEX loses money. `vault ≠ d.pfl.key` always holds in practice: the vault is a token account and
the closed account is a record of this program. The same is true of the market that Op 26 closes. -/
def ClosePflMoney : Prop := ∀ d : ClosePfl, d.ok →
  ∀ dex vault, vault ≠ d.pfl.key → MoneyBooked d.pid dex vault [d.pfl.key] d.c d.after

def CloseMktMoney : Prop := ∀ d : CloseMkt, d.ok →
  ∀ dex vault, vault ≠ d.mkt.key → MoneyBooked d.pid dex vault [d.mkt.key] d.c d.after

theorem portfolio (onlyIf : ClosePfl.OnlyIf) (effect : ClosePfl.Effect) : ClosePflMoney := by
  intro d ok dex vault apart
  obtain ⟨closed, _, paid, only⟩ := effect d ok
  obtain ⟨_, _, _, _, _, _, record, _, capital, locked, _⟩ := onlyIf d ok
  obtain ⟨_, _, size, _⟩ := record
  have size' : (d.c.acctOrEmpty d.pfl.key).data.size = 904 := size
  refine balanced_close d ok only paid closed.2.1 closed.2.2 (fun dex => ?_) dex vault apart
  have m : ¬ MarketOf d.c d.pid dex d.pfl.key := fun h => by
    have := h.2.1
    rw [size'] at this
    exact absurd this (by decide)
  unfold owedBy
  rw [ite_eq_right m]
  split
  · change (d.pfl.before.capital.toNat + d.pfl.before.totalLockedMm.toNat) = 0
    rw [capital, locked]
    rfl
  · rfl

theorem market (onlyIf : CloseMkt.OnlyIf) (effect : CloseMkt.Effect) : CloseMktMoney := by
  intro d ok dex vault apart
  obtain ⟨closed, _, paid, only⟩ := effect d ok
  obtain ⟨_, _, _, _, _, record, _, _, _, _, pool, ins, buffer, rewards, _⟩ := onlyIf d ok
  obtain ⟨_, _, size, _⟩ := record
  have size' : (d.c.acctOrEmpty d.mkt.key).data.size = 424 := size
  refine balanced_close d ok only paid closed.2.1 closed.2.2 (fun dex => ?_) dex vault apart
  have p : ¬ PortfolioOf d.c d.pid dex d.mkt.key := fun h => by
    have := h.2.1
    rw [size'] at this
    exact absurd this (by decide)
  have sum : d.mkt.before.realizedPool.toNat + d.mkt.before.insurance.toNat + d.mkt.before.rewardAccrued.toNat +
      d.mkt.before.buffer.toNat = 0 := by
    rw [pool, ins, rewards, buffer]
    rfl
  unfold owedBy
  dsimp only
  rw [ite_eq_right p]
  split
  · exact sum
  · rfl

end Percolator.Core.Audit.OldMoney.OwnerOpsPage

namespace Percolator.Core.Audit.OldMoney.ResolvePage
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core
open Percolator.Core.Audit.Positions Percolator.Core.Audit.Payment
open Percolator.Core.Audit.Resolve

def ResolveMoney : Prop := ∀ d : ResolveCall, d.ok →
  ∀ dex vault, MoneyBooked d.pid dex vault [d.mkt.key] d.c d.after

def ClaimMoney : Prop := ∀ d : ClaimCall, d.ok →
  ∀ vault, MoneyBooked d.pid d.mkt.before.dex vault [d.mkt.key, d.pfl.key] d.c d.after

theorem resolve (onlyIf : ResolveCall.OnlyIf) (effect : ResolveCall.Effect) : ResolveMoney := by
  intro d ok dex vault
  obtain ⟨after, data, record, only⟩ := effect d ok
  obtain ⟨_, _, _, old, _, _, _, _, _, _, room⟩ := onlyIf d ok
  have now : d.after.acctOrEmpty d.mkt.key = d.mkt.new := rfl
  have changed : Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data = settled d.resolved := by
    rw [now]
    exact after
  have kept : (settled d.resolved).dex = d.mkt.before.dex ∧
      (settled d.resolved).oracleAuth = d.mkt.before.oracleAuth := by
    unfold settled Percolator.Core.Audit.Resolve.handOn
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  obtain ⟨_, owned, size, marker⟩ := record
  obtain ⟨_, oldOwned, oldSize, oldMarker⟩ := old
  refine balanced_market d only ok (owned.trans oldOwned.symm) (size.trans oldSize.symm)
    ⟨oldOwned, oldSize, oldMarker⟩ marker ?_ ?_ ?_ dex vault
  · rw [changed]
    exact kept.1
  · have key := congrArg Rec.Market.oracleAuth changed
    rw [kept.2] at key
    exact congrArg Pubkey.w2 key
  · simp only [changed, settled_sum d.resolved room]
    rfl

theorem claim (onlyIf : ClaimCall.OnlyIf) (effect : ClaimCall.Effect) : ClaimMoney := by
  intro d ok vault
  obtain ⟨pflAfter, mktAfter, _, _, mktData, pflData, mktRec, pflRec, only⟩ := effect d ok
  obtain ⟨_, distinct, _, _, _, rm, rp, dex, _, _, _, _, _, _, _, enough, _, room, homeRoom⟩ := onlyIf d ok
  have apart : d.mkt.key ≠ d.pfl.key := by
    have count := (onlyIf d ok).1
    exact d.apart_of_distinct (i := Impl.Claim.Claim.mkt) (j := Impl.Claim.Claim.pfl) count distinct
      (by change (0 : Fin 2) ≠ 1; decide)
  have small := d.mkt.before.realizedPool.toNat_lt
  have value : (UInt64.ofNat d.pay).toNat = d.pay := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt enough small)
  obtain ⟨_, mOwned, mSize, mMarker⟩ := mktRec
  obtain ⟨_, pOwned, pSize, pMarker⟩ := pflRec
  obtain ⟨_, mOwned0, mSize0, mMarker0⟩ := rm
  obtain ⟨_, pOwned0, pSize0, pMarker0⟩ := rp
  -- the two records after
  have m1 : Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data = settled d.paid := mktAfter
  have p1 : Rec.Portfolio.readBytes (d.after.acctOrEmpty d.pfl.key).data =
      { d.pfl.before with capital := d.pfl.before.capital + UInt64.ofNat d.pay } := pflAfter
  have m0 : Rec.Market.readBytes (d.c.acctOrEmpty d.mkt.key).data = d.mkt.before := rfl
  have p0 : Rec.Portfolio.readBytes (d.c.acctOrEmpty d.pfl.key).data = d.pfl.before := rfl
  have kept : (settled d.paid).dex = d.mkt.before.dex ∧ (settled d.paid).oracleAuth = d.mkt.before.oracleAuth := by
    unfold settled Percolator.Core.Audit.Resolve.handOn
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  -- the money
  have market : owedBy d.after d.pid d.mkt.before.dex d.mkt.key + d.pay =
      owedBy d.c d.pid d.mkt.before.dex d.mkt.key := by
    have is0 : MarketOf d.c d.pid d.mkt.before.dex d.mkt.key := ⟨mOwned0, mSize0, mMarker0, rfl⟩
    have is1 : MarketOf d.after d.pid d.mkt.before.dex d.mkt.key := by
      refine ⟨mOwned, mSize, mMarker, ?_⟩
      change (Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data).dex = _
      rw [m1]
      exact kept.1
    unfold owedBy
    simp only [ite_eq_left is0, ite_eq_left is1]
    have sum := settled_sum d.paid homeRoom
    have pool : d.paid.realizedPool.toNat = d.mkt.before.realizedPool.toNat - d.pay := by
      change (d.mkt.before.realizedPool - UInt64.ofNat d.pay).toNat = _
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), value]
    rw [← m1] at sum
    have same : d.paid.insurance = d.mkt.before.insurance ∧ d.paid.rewardAccrued = d.mkt.before.rewardAccrued ∧
        d.paid.buffer = d.mkt.before.buffer := ⟨rfl, rfl, rfl⟩
    rw [pool, same.1, same.2.1, same.2.2] at sum
    change (Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data).realizedPool.toNat +
      (Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data).insurance.toNat +
      (Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data).rewardAccrued.toNat +
      (Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data).buffer.toNat + d.pay =
      d.mkt.before.realizedPool.toNat + d.mkt.before.insurance.toNat + d.mkt.before.rewardAccrued.toNat +
        d.mkt.before.buffer.toNat
    omega
  have portfolio : owedBy d.after d.pid d.mkt.before.dex d.pfl.key =
      owedBy d.c d.pid d.mkt.before.dex d.pfl.key + d.pay := by
    have is0 : PortfolioOf d.c d.pid d.mkt.before.dex d.pfl.key := ⟨pOwned0, pSize0, pMarker0, dex⟩
    have is1 : PortfolioOf d.after d.pid d.mkt.before.dex d.pfl.key := by
      refine ⟨pOwned, pSize, pMarker, ?_⟩
      change (Rec.Portfolio.readBytes (d.after.acctOrEmpty d.pfl.key).data).dex = _
      rw [p1]
      exact dex
    have not0 : ¬ MarketOf d.c d.pid d.mkt.before.dex d.pfl.key := fun m => by
      exact absurd (m.2.1.symm.trans pSize0) (by decide)
    have not1 : ¬ MarketOf d.after d.pid d.mkt.before.dex d.pfl.key := fun m => by
      exact absurd (m.2.1.symm.trans pSize) (by decide)
    unfold owedBy
    simp only [ite_eq_right not0, ite_eq_right not1, ite_eq_left is0, ite_eq_left is1]
    change (Rec.Portfolio.readBytes (d.after.acctOrEmpty d.pfl.key).data).capital.toNat +
      (Rec.Portfolio.readBytes (d.after.acctOrEmpty d.pfl.key).data).totalLockedMm.toNat =
      d.pfl.before.capital.toNat + d.pfl.before.totalLockedMm.toNat + d.pay
    rw [p1]
    change (d.pfl.before.capital + UInt64.ofNat d.pay).toNat + d.pfl.before.totalLockedMm.toNat = _
    rw [toNat_add_of _ _ (by rw [value]; exact room), value]
    omega
  -- the tokens
  have other : ∀ k, k ≠ d.mkt.key → k ≠ d.pfl.key → d.after.acctOrEmpty k = d.c.acctOrEmpty k := fun k a b =>
    d.after_of_onlyChanges ok only (by simp [a, b])
  have token : tokens d.after vault = tokens d.c vault := by
    by_cases atM : vault = d.mkt.key
    · subst atM
      have amount : (d.after.acctOrEmpty d.mkt.key).splAmount = (d.c.acctOrEmpty d.mkt.key).splAmount := by
        have key := congrArg Rec.Market.oracleAuth m1
        rw [kept.2] at key
        exact congrArg Pubkey.w2 key
      unfold tokens
      simp only [show (d.after.acctOrEmpty d.mkt.key).owner = (d.c.acctOrEmpty d.mkt.key).owner from
        mOwned.trans mOwned0.symm, amount]
    · by_cases atP : vault = d.pfl.key
      · subst atP
        have amount : (d.after.acctOrEmpty d.pfl.key).splAmount = (d.c.acctOrEmpty d.pfl.key).splAmount := by
          exact congrArg Pubkey.w3 (congrArg Rec.Portfolio.owner p1)
        unfold tokens
        simp only [show (d.after.acctOrEmpty d.pfl.key).owner = (d.c.acctOrEmpty d.pfl.key).owner from
          pOwned.trans pOwned0.symm, amount]
      · unfold tokens
        rw [other vault atM atP]
  refine ⟨?_, fun k out => ?_⟩
  · simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, token]
    omega
  · have a : k ≠ d.mkt.key := fun h => out (h ▸ List.mem_cons_self)
    have b : k ≠ d.pfl.key := fun h => out (h ▸ List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have h := other k a b
    have m : MarketOf d.after d.pid d.mkt.before.dex k = MarketOf d.c d.pid d.mkt.before.dex k := by
      unfold MarketOf marketAt
      rw [h]
    have p : PortfolioOf d.after d.pid d.mkt.before.dex k = PortfolioOf d.c d.pid d.mkt.before.dex k := by
      unfold PortfolioOf portfolioAt
      rw [h]
    unfold owedBy
    simp only [marketAt, portfolioAt, h, m, p]

end Percolator.Core.Audit.OldMoney.ResolvePage

namespace Percolator.Core.Audit.OldMoney.CreateMarketPage
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core
open Percolator.Core.Audit.Positions Percolator.Core.Audit.Payment
open Percolator.Core.Audit.CreateMarket

/-- 6. The new market owes nothing and holds nothing, so every dex is as well backed as before. -/
def TheMoneyIsThere : Prop := ∀ d : Call, d.ok → ∀ dex vault, vault ≠ d.market.key →
  MoneyBooked d.pid dex vault [d.market.key] d.c d.after

theorem follows (works : Works) (asked : ExactlyAsAsked) (rest : NothingElseChanges) : TheMoneyIsThere := by
  intro d ok dex vault ne
  have allowed := (works.1 d).mp ok
  have old : IsRecord d.market.old d.pid Rec.Market.size 0 := allowed.2.2.2.2.2.2.2.2.1
  have dexIs : IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker := allowed.2.2.2.2.2.2.1
  obtain ⟨changes, -, only, counts⟩ := rest d ok
  have other {k : Pubkey} (a : k ≠ d.dex.key) (b : k ≠ d.market.key) : d.after.acctOrEmpty k = d.c.acctOrEmpty k :=
    d.after_of_onlyChanges ok changes (by simp [a, b])
  have noMarket : ¬ MarketOf d.c d.pid dex d.market.key := fun h => absurd (old.2.2.2.symm.trans h.2.2.1) (by decide)
  have noPortfolio : ¬ PortfolioOf d.c d.pid dex d.market.key :=
    fun h => absurd (old.2.2.1.symm.trans h.2.1) (by decide)
  have before : (d.c.acctOrEmpty d.dex.key).data.size = 80 := dexIs.2.2.1
  have now : (d.after.acctOrEmpty d.dex.key).data.size = 80 := only.2.2.trans before
  have was : owedBy d.c d.pid dex d.market.key = 0 := (ite_eq_right noMarket).trans (ite_eq_right noPortfolio)
  have is_ : owedBy d.after d.pid dex d.market.key = 0 := by
    unfold owedBy
    dsimp only
    rw [show marketAt d.after d.market.key = _ from (asked d ok).2.2]
    have none_ : ¬ PortfolioOf d.after d.pid dex d.market.key :=
      fun h => absurd ((asked d ok).2.1.2.2.1.symm.trans h.2.1) (by decide)
    split
    · rfl
    · rfl
  have still : tokens d.after vault = tokens d.c vault := by
    by_cases e : vault = d.dex.key
    · subst e
      have owner : (d.after.acctOrEmpty d.dex.key).owner = (d.c.acctOrEmpty d.dex.key).owner := by
        change d.dex.new.owner = _
        rw [only.2.1]
        rfl
      have amount : (d.after.acctOrEmpty d.dex.key).splAmount = (d.c.acctOrEmpty d.dex.key).splAmount := by
        exact congrArg (·.vaultPda.w3) counts
      simp only [tokens, owner, amount]
    · simp only [tokens, other e ne]
  refine ⟨?_, fun k out => ?_⟩
  · simp only [owedByAll, List.map_cons, List.map_nil, was, is_, still]
  · by_cases e : k = d.dex.key
    · subst e
      rw [Proofs.Booked.owedBy_size (now ▸ by decide) (now ▸ by decide), Proofs.Booked.owedBy_size (before ▸ by decide)
        (before ▸ by decide)]
    · exact Proofs.Booked.owedBy_same (other e (by simpa using out))

end Percolator.Core.Audit.OldMoney.CreateMarketPage

namespace Percolator.Core.Audit.OldMoney.WithdrawPage
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core
open Percolator.Core.Audit.Positions Percolator.Core.Audit.Payment
open Percolator.Core.Audit.Withdraw

/-- 7. The money stays complete. What the portfolio records goes down by exactly the tokens that leave the vault, and
    nothing else that this program records changes. For every other dex nothing changes, if its own vault is locked and
    is not the receiving account (then it only gets more tokens). -/
def TheMoneyIsThere : Prop := ∀ d : Call, d.ok → FundedTransfer d.vault.old d.dest.old d.amount →
  MoneyBooked d.pid d.dex.key d.vault.key [d.pfl.key] d.c d.after ∧
  ∀ dex vault, dex ≠ d.dex.key → vault ≠ d.vault.key → Locked d.c d.pid d.sg vault → vault ≠ d.dest.key →
    MoneyBooked d.pid dex vault [] d.c d.after

theorem follows (onlyIf : Withdraw.OnlyIf) (pays : YourFreeMoneyPays) (arrive : TokensArrive)
    (rest : NothingElseChanges) : TheMoneyIsThere := by
  intro d ok funded
  obtain ⟨basic, -⟩ := onlyIf.1 d ok
  obtain ⟨-, -, -, -, -, -, record, dexIs, -, -, -, -, -, -, -, -, enough, -⟩ := basic
  have moved := arrive d ok funded
  have only := (rest d ok).1
  have was : PortfolioOf d.c d.pid d.dex.key d.pfl.key := ⟨record.2.1, record.2.2.1, record.2.2.2, dexIs⟩
  have pfl := (pays d ok).2.2.2
  have still : PortfolioOf d.after d.pid d.dex.key d.pfl.key :=
    ⟨pfl.2.1, pfl.2.2.1, pfl.2.2.2, (congrArg Rec.Portfolio.dex (pays d ok).1).trans dexIs⟩
  have now : portfolioAt d.after d.pfl.key =
    { portfolioAt d.c d.pfl.key with capital := d.pfl.before.capital - d.amount } := (pays d ok).1
  have none {k : Pubkey} (c : Chain) (z : (c.acctOrEmpty k).data.size = 165) (dx : Pubkey) :
      owedBy c d.pid dx k = 0 := Proofs.Booked.owedBy_size (z ▸ by decide) (z ▸ by decide)
  have vaultOld := moved.source.2.1
  have destOld := moved.destination.2.1
  have vaultNow := moved.sourceBytes.2.1.trans vaultOld
  have destNow := moved.destinationBytes.2.1.trans destOld
  have others (dx k : Pubkey) (hk : k ≠ d.pfl.key) : owedBy d.after d.pid dx k = owedBy d.c d.pid dx k := by
    by_cases h1 : k = d.vault.key
    · subst h1
      rw [none _ vaultNow, none _ vaultOld]
    by_cases h2 : k = d.dest.key
    · subst h2
      rw [none _ destNow, none _ destOld]
    exact Proofs.Booked.owedBy_same (d.after_of_onlyChanges ok only (by simp [hk, h1, h2]))
  constructor
  · refine ⟨?_, fun k hk => others _ k (by simpa using hk)⟩
    have tokensOld : tokens d.c d.vault.key = (d.c.acctOrEmpty d.vault.key).splAmount.toNat := by
      unfold tokens
      exact ite_eq_left (.inl moved.source.1)
    have tokensNow : tokens d.after d.vault.key = (d.after.acctOrEmpty d.vault.key).splAmount.toNat := by
      unfold tokens
      exact ite_eq_left (.inl (moved.sourceBytes.1.trans moved.source.1))
    have less := UInt64.toNat_sub_of_le d.pfl.before.capital d.amount enough
    have fit := UInt64.le_iff_toNat_le.mp enough
    have left := moved.left
    simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [Proofs.Booked.owedBy_portfolio still, Proofs.Booked.owedBy_portfolio was, ite_eq_left rfl, ite_eq_left rfl, now,
      tokensOld, tokensNow]
    change (d.pfl.before.capital - d.amount).toNat + d.pfl.before.totalLockedMm.toNat + 0 + _ =
      d.pfl.before.capital.toNat + d.pfl.before.totalLockedMm.toNat + 0 + _
    omega
  · intro dex vault other notVault locked notDest
    have notPfl : vault ≠ d.pfl.key := fun e => locked.1 (e ▸ record.2.1)
    have same : d.after.acctOrEmpty vault = d.c.acctOrEmpty vault :=
      d.after_of_onlyChanges ok only (by simp [notPfl, notVault, notDest])
    refine ⟨by simp only [owedByAll, List.map_nil, List.sum_nil, tokens, same], fun k _ => ?_⟩
    by_cases mine : k = d.pfl.key
    · subst mine
      have zero {c : Chain} (is : PortfolioOf c d.pid d.dex.key d.pfl.key) : owedBy c d.pid dex d.pfl.key = 0 := by
        have notM : ¬ MarketOf c d.pid dex d.pfl.key := fun m => absurd (is.2.1.symm.trans m.2.1) (by decide)
        have notP : ¬ PortfolioOf c d.pid dex d.pfl.key := fun p => other (p.2.2.2.symm.trans is.2.2.2)
        unfold owedBy
        simp only [notM, notP, ↓reduceIte]
      rw [zero still, zero was]
    · exact others dex k mine

end Percolator.Core.Audit.OldMoney.WithdrawPage

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Audit.OldMoney."
