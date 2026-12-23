import Percolator.Core.Proofs.Kept
import Percolator.Core.Proofs.InitPortfolio
import Percolator.Core.Proofs.Claim
import Percolator.Core.Proofs.Deposit
import Percolator.Core.Proofs.Pots
import Percolator.Core.Proofs.Resolve
import Percolator.Core.Proofs.PortfolioSane
import Percolator.Core.Proofs.ClearPositionSane

/-!
# What each operation does to the records

One lemma for each finished operation, over its own call: it keeps `Kept` (see `Kept.lean`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit.Never Percolator.Core.Audit.Resolve
open Percolator.Core.Audit (IsMarket splV1AuthOk)
open Percolator.Core.Proofs.CashFrame LeanSVM.Verify.ConstructiveChainAuto Percolator.Verify.AbstractVaultSpecs
open Percolator.Verify.AbstractToken2022VaultCpi Percolator.Verify.TypedChainComposition
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.TxForward LeanSVM.Verify.CpiReadback
open LeanSVM.Verify.Token2022Transfer Percolator.Core.VaultOps Percolator.Core.Impl

/-! ### One lemma per operation -/

/-- The record of the market after one store, with all its bytes. -/
private theorem marketStored {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {b : Slots c ms sg ix pid} {s0 s1 s t : SvmState} {amount : UInt64} {m : Rec.Market → Rec.Market}
    (nd : ∀ i, b.nonDup i = true) (start : s0 = withFrame .empty (b.sPreCpi defaultCpiHandler))
    (a : StateSlot b 1 Percolator.Market.size)
    (new : Rec.Market.read s1 (b.dataPtr 1) = m (Rec.Market.read s0 (b.dataPtr 1)))
    (f2 : MemStackOr s1 s (TxCommitFrame.dirtyData b [0])) (e : TokenEffectGen b 3 5 4 2 amount s t)
    (r : TxCommitFrame.SlotReadback b t 1) :
    Rec.Market.readBytes ((commitTx c ms sg t).acctOrEmpty (b.key 1)).data =
      m (Rec.Market.readBytes (b.acct 1).data) := by
  have old : Rec.Market.read s0 (b.dataPtr 1) = Rec.Market.readBytes (b.acct 1).data := by
    rw [start]
    exact (show Rec.Market.read (withFrame .empty (b.sPreCpi defaultCpiHandler)) (b.dataPtr 1) =
        Rec.Market.read (b.sPreCpi defaultCpiHandler) (b.dataPtr 1) from rfl).trans
      ((readCpi Rec.Market.read b _).trans (a.readPre (svm_codec Rec.Market) (nd 1)).symm)
  rw [old] at new
  have back := r.readStruct (svm_codec Rec.Market) a.fits
  have sent := xfer_keeps_state (svm_codec Rec.Market) nd e a (by decide) (by decide)
  have kept := a.keep (svm_codec Rec.Market) (nd 1) f2 (by decide)
  exact back.trans (sent.trans (kept.trans new))

/-- A payment into a market: the record with all its bytes. The words of `Audit/Deposit.lean` do not name two unused
    ones. -/
theorem deposit_market (d : Audit.Deposit.Call) (ok : d.ok) (funded : d.funded) (market : d.kind ≠ .portfolio) :
    MarketAt (d.c.acctOrEmpty d.goal.key) d.pid ∧ MarketAt (d.after.acctOrEmpty d.goal.key) d.pid ∧
    (Rec.Market.readBytes (d.c.acctOrEmpty d.goal.key).data).dex = d.dex.key ∧
    OnlyMarketCounters (Rec.Market.readBytes (d.c.acctOrEmpty d.goal.key).data)
      (Rec.Market.readBytes (d.after.acctOrEmpty d.goal.key).data) ∧
    Audit.Headline.InsuranceStays d.sg (Audit.marketRec d.c d.goal.key) (Audit.marketRec d.after d.goal.key) := by
  obtain ⟨t, b, s, p⟩ := Deposit.paid d ok
  obtain ⟨_, owner, lamports, size⟩ := p.goalAfter funded
  obtain ⟨r, _⟩ := p.keeps (i := 1) (by decide) (by decide) p.goal.writable (funded.1 d.goal.key (by simp))
  obtain ⟨s1, s2, h1, -, -, -, f2⟩ := p.steps
  have genuine := p.genuine.2
  have lives := funded.1 d.goal.key (by simp)
  have isMarket : IsMarket d.c d.pid d.dex.key d.goal.key := by
    revert genuine market
    cases d.kind with
    | portfolio => exact fun no _ => absurd rfl no
    | insurance => exact fun _ h => h.1
    | buffer => exact fun _ h => h.1
  have was : MarketAt (d.c.acctOrEmpty d.goal.key) d.pid :=
    ⟨lives, isMarket.1, isMarket.2.1, isMarket.2.2.1⟩
  have marker : (Audit.marketRec d.after d.goal.key).magic = (Audit.marketRec d.c d.goal.key).magic := by
    have now := (p.goalAfter funded).1
    revert now market
    cases d.kind with
    | portfolio => exact fun no _ => absurd rfl no
    | insurance => exact fun _ now => (congrArg Percolator.Market.magic now).trans rfl
    | buffer => exact fun _ now => (congrArg Percolator.Market.magic now).trans rfl
  have rules : OnlyMarketCounters (Rec.Market.readBytes (d.c.acctOrEmpty d.goal.key).data)
      (Rec.Market.readBytes (d.after.acctOrEmpty d.goal.key).data) := by
    have g := p.goal
    have z := p.goalIs.1
    rw [p.after]
    revert g h1 z market
    cases d.kind with
    | portfolio => exact fun no _ _ _ => absurd rfl no
    | insurance =>
      intro _ h1 g _
      have eq : Rec.Market.readBytes ((commitTx d.c d.metas d.sg t).acctOrEmpty d.goal.key).data =
          { Rec.Market.readBytes (d.c.acctOrEmpty d.goal.key).data with
            insurance := d.market.insurance + d.amount } :=
        marketStored (m := fun m => { m with insurance := d.market.insurance + d.amount }) p.nd rfl g
          (Rec.Market.read_after_set_insurance (b.dataPtr 1) _ _ s1 g.span h1).1 f2 p.paid r
      unfold OnlyMarketCounters
      rw [eq]
    | buffer =>
      intro _ h1 g _
      have eq : Rec.Market.readBytes ((commitTx d.c d.metas d.sg t).acctOrEmpty d.goal.key).data =
          { Rec.Market.readBytes (d.c.acctOrEmpty d.goal.key).data with buffer := d.market.buffer + d.amount } :=
        marketStored (m := fun m => { m with buffer := d.market.buffer + d.amount }) p.nd rfl g
          (Rec.Market.read_after_set_buffer (b.dataPtr 1) _ _ s1 g.span h1).1 f2 p.paid r
      unfold OnlyMarketCounters
      rw [eq]
  have money : Audit.Headline.InsuranceStays d.sg d.market (Audit.marketRec d.after d.goal.key) := by
    have gets := (Deposit.goalGetsIt d ok).2 funded
    intro _ _
    revert gets market
    cases d.kind with
    | portfolio => exact fun no _ => absurd rfl no
    | insurance =>
      intro _ gets
      rw [gets.2]
      have more : d.market.insurance.toNat ≤ (d.market.insurance + d.amount).toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt gets.1]
        omega
      exact ⟨fun _ => Nat.add_le_add_right more _, fun _ _ => more⟩
    | buffer =>
      intro _ gets
      rw [gets.2]
      exact ⟨fun _ => Nat.le_refl _, fun _ _ => Nat.le_refl _⟩
  refine ⟨was, ⟨?_, owner, size.trans isMarket.2.1, marker.trans isMarket.2.2.1⟩, isMarket.2.2.2, rules, money⟩
  rw [lamports]
  exact lives


/-- Op 16. -/
private theorem handed (m : Rec.Market) (key : m.insuranceAuth ≠ Pubkey.zero) (room : Room m) :
    (Audit.Resolve.handOn m).insurance.toNat = m.insurance.toNat + m.realizedPool.toNat + (looseBuffer m).toNat ∧
    (Audit.Resolve.handOn m).insFronted = m.insFronted := by
  unfold Room at room
  rw [ite_eq_left key] at room
  unfold Fits at room
  unfold Audit.Resolve.handOn
  rw [ite_eq_left key]
  refine ⟨?_, rfl⟩
  change (m.insurance + m.realizedPool + looseBuffer m).toNat = _
  rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_add_mod, Nat.mod_eq_of_lt room]

/-- A step that ends a market's claims does not lower its insurance. -/
private theorem insurance_settled (m : Rec.Market) (key : m.insuranceAuth ≠ Pubkey.zero)
    (room : m.totalPosPnl = 0 → Room m) :
    m.insurance.toNat ≤ (settled m).insurance.toNat ∧ (settled m).insFronted = m.insFronted := by
  unfold settled
  split
  · rename_i none
    obtain ⟨sum, lent⟩ := handed m key (room none)
    exact ⟨by omega, lent⟩
  · exact ⟨Nat.le_refl _, rfl⟩

theorem resolve_kept (d : ResolveCall) (ok : d.ok) : Kept d.pid d.mkt.before.dex d.sg d.c d.after := by
  intro k
  obtain ⟨_, _, _, was, winding, _, _, _, _, _, room⟩ := resolve_onlyIf d ok
  obtain ⟨after, _, is, only⟩ := resolve_effect d ok
  by_cases mine : k = d.mkt.key
  · subst mine
    refine .market was is rfl ?_ ?money
    case money =>
      intro key _
      have resolved : d.mkt.after.status = STATUS_RESOLVED := by
        rw [after]
        unfold settled Audit.Resolve.handOn ResolveCall.resolved
        split
        · split <;> rfl
        · rfl
      refine ⟨fun same => ?_, fun _ _ => ?_⟩
      · have open_ : STATUS_WINDDOWN ≠ STATUS_RESOLVED := by decide
        exact absurd (winding.symm.trans (same resolved)) open_
      · change d.mkt.before.insurance.toNat ≤ d.mkt.after.insurance.toNat
        rw [after]
        exact (insurance_settled d.resolved key room).1
    change OnlyMarketCounters d.mkt.before d.mkt.after
    rw [after]
    unfold settled Audit.Resolve.handOn ResolveCall.resolved
    split
    · split <;> rfl
    · rfl
  · exact .same (d.after_of_onlyChanges ok only (by simpa using mine))

/-- Op 17. -/
theorem claim_kept (d : ClaimCall) (ok : d.ok) : Kept d.pid d.mkt.before.dex d.sg d.c d.after := by
  intro k
  obtain ⟨_, _, _, _, _, was, pflWas, same, resolved, _, _, _, _, _, _, _, _, _, room⟩ := claim_onlyIf d ok
  obtain ⟨pflAfter, after, _, _, _, _, is, pflIs, only⟩ := claim_effect d ok
  by_cases mkt : k = d.mkt.key
  · subst mkt
    refine .market was is rfl ?_ ?money
    case money =>
      intro key _
      refine ⟨fun _ => ?_, fun _ notYet => absurd resolved notYet⟩
      change d.mkt.before.insurance.toNat + d.mkt.before.insFronted.toNat ≤
        d.mkt.after.insurance.toNat + d.mkt.after.insFronted.toNat
      rw [after]
      obtain ⟨more, lent⟩ := insurance_settled d.paid key room
      rw [lent]
      exact Nat.add_le_add_right more _
    change OnlyMarketCounters d.mkt.before d.mkt.after
    rw [after]
    unfold settled Audit.Resolve.handOn ClaimCall.paid
    split
    · split <;> rfl
    · rfl
  by_cases pfl : k = d.pfl.key
  · subst pfl
    refine .portfolio pflWas pflIs same ?_
    change d.pfl.after.dex = d.mkt.before.dex
    rw [pflAfter]
    exact same
  exact .same (d.after_of_onlyChanges ok only (by simp [mkt, pfl]))

/-- Op 5. The portfolio account holds lamports. -/
theorem initPortfolio_kept (d : Audit.InitPortfolio.Call) (ok : d.ok) (funded : d.funded) :
    Kept d.pid d.dex.key d.sg d.c d.after := by
  intro k
  by_cases mine : k = d.pfl.key
  · subst mine
    have S := InitPortfolio.setup_ok d ok
    obtain ⟨fs, ev, ran⟩ := (InitPortfolio.ok_iff d S).mp ok
    obtain ⟨sat, _, size, _⟩ := (InitPortfolio.eval_iff d S fs ev).mp ran
    have owned : (d.c.acctOrEmpty d.pfl.key).owner = d.pid :=
      (sat _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).owner
    have size : (d.c.acctOrEmpty d.pfl.key).data.size = PflOff.size.toNat := by
      have bound := d.fits.2.1 d.pfl (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have same := congrArg UInt64.toNat size
      rwa [UInt64.toNat_ofNat_of_lt' (show (d.c.acctOrEmpty d.pfl.key).data.size < 2 ^ 64 by omega)] at same
    have now := (InitPortfolio.exactlyAnEmptyPortfolio d ok).1
    have record := (InitPortfolio.exactlyAnEmptyPortfolio d ok).2.1
    have lamports := (InitPortfolio.nothingElseChanges d ok).2
    refine .opened owned size (InitPortfolio.neverOverwrites d ok) ⟨?_, now.1, now.2.1, now.2.2.1⟩ ?_
    · rw [lamports]
      exact funded
    · exact congrArg PortfolioHeader.dex record
  · rcases (InitPortfolio.nothingElseChanges d ok).1 k mine with same | ⟨gone, empty⟩
    · refine .same ?_
      unfold Chain.acctOrEmpty
      rw [same]
    · refine .removed empty ?_
      unfold Chain.acctOrEmpty
      rw [gone]
      rfl

/-- Ops 6, 8 and 24. -/
theorem deposit_kept (d : Audit.Deposit.Call) (ok : d.ok) (funded : d.funded) :
    Kept d.pid d.dex.key d.sg d.c d.after := by
  intro k
  obtain ⟨t, b, s, p⟩ := Deposit.paid d ok
  have dexIs := p.isDex
  have others := (Deposit.nothingElseChanges d ok).1 k
  obtain ⟨_, _, _, _, _, accounts, moved⟩ := Deposit.tokensArrive d ok
  have permission := Deposit.onlyWithPermission d ok
  have facts := (Deposit.nothingElseChanges d ok).2.2 funded
  by_cases goal : k = d.goal.key
  · subst goal
    by_cases market : d.kind = .portfolio
    · have genuine := p.genuine.2
      have now := (p.goalAfter funded).1
      have kept : (Audit.portfolioRec d.after d.goal.key).magic = (Audit.portfolioRec d.c d.goal.key).magic ∧
          (Audit.portfolioRec d.after d.goal.key).dex = (Audit.portfolioRec d.c d.goal.key).dex ∧
          Audit.IsPortfolio d.c d.pid d.dex.key d.goal.key := by
        revert genuine now
        rw [market]
        exact fun is now => ⟨(congrArg Percolator.PortfolioHeader.magic now.1).trans rfl,
          (congrArg Percolator.PortfolioHeader.dex now.1).trans rfl, is⟩
      obtain ⟨magic, same, owned, size, isMagic, isDex⟩ := kept
      have after := facts.1 d.goal.key (List.mem_cons_self ..)
      have lives := funded.1 d.goal.key (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      refine .portfolio ⟨lives, owned, size, isMagic⟩
        ⟨?_, after.1, after.2.2.trans size, magic.trans isMagic⟩ isDex (same.trans isDex)
      rw [after.2.1]
      exact lives
    · obtain ⟨was, now, mine, rules, money⟩ := deposit_market d ok funded market
      exact .market was now mine rules money
  by_cases dex : k = d.dex.key
  · subst dex
    have after := facts.1 d.dex.key (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    refine .dex ⟨dexIs.1, dexIs.2.1⟩ ⟨after.1, after.2.2.trans dexIs.2.1⟩ rfl ?_
    have record := (Deposit.theDexCounts d ok funded).2.2
    have sums : ∀ (g : Audit.Deposit.Goal) (x : Percolator.Dex) (n : UInt64),
        (g.dexAdds x n).version = x.version ∧ (g.dexAdds x n).vaultBump = x.vaultBump ∧
        (g.dexAdds x n).decimals = x.decimals ∧ (g.dexAdds x n).allowFreeze = x.allowFreeze ∧
        (g.dexAdds x n).quoteMint = x.quoteMint ∧ (g.dexAdds x n).vaultPda = x.vaultPda ∧
        (g.dexAdds x n).nextMarketId = x.nextMarketId ∧ (g.dexAdds x n).nextPortfolioId = x.nextPortfolioId :=
      fun g x n => by cases g <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have same := sums d.kind d.dexNow d.amount
    rw [← record] at same
    simp only [Audit.dexRec, Audit.Deposit.Call.dexNow] at same
    obtain ⟨v, vb, dc, af, qm, vp, nm, np⟩ := same
    rw [Rec.Dex.layout_readBytes, Rec.Dex.layout_readBytes]
    simp only [v, vb, dc, af, qm, vp, nm, np]
  have token : ∀ x ∈ [d.vault.key, d.from_.key], (d.c.acctOrEmpty x).owner = splTokenProgId ∧
      (d.c.acctOrEmpty x).data.size = 165 := fun x m => ⟨(accounts x m).1, (accounts x m).2.1⟩
  by_cases vault : k = d.vault.key
  · subst vault
    have was := token d.vault.key (List.mem_cons_self ..)
    have only := facts.2.1
    refine .token was ⟨only.1.trans was.1, only.2.1.trans was.2⟩ fun fell => ?_
    have more := (moved funded).1
    have old : Audit.tokens d.c d.vault.key = (d.c.acctOrEmpty d.vault.key).splAmount.toNat :=
      Money.tokens_eq (.inl was.1)
    have new : Audit.tokens d.after d.vault.key = (d.after.acctOrEmpty d.vault.key).splAmount.toNat :=
      Money.tokens_eq (.inl (only.1.trans was.1))
    omega
  by_cases from_ : k = d.from_.key
  · subst from_
    have was := token d.from_.key (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have only := facts.2.2.1
    exact .token was ⟨only.1.trans was.1, only.2.1.trans was.2⟩ fun _ =>
      .inr ⟨d.payer.key, permission.1, d.amount, permission.2⟩
  rcases others (by simp [goal, dex, from_, vault]) with same | ⟨_, empty, gone⟩
  · refine .same ?_
    unfold Chain.acctOrEmpty
    rw [same]
  · refine .removed empty ?_
    unfold Chain.acctOrEmpty
    rw [gone]
    rfl

/-- Ops 9 and 25: a key takes from a pot of a market. -/
theorem pots_kept (d : Audit.Pots.Call) (ok : d.ok) (funded : d.funded) :
    Kept d.pid d.dex.key d.sg d.c d.after := by
  intro k
  obtain ⟨t, b, s, p⟩ := Pots.paid d ok
  obtain ⟨dexIs, marketIs⟩ := p.genuine
  have others := (Pots.nothingElseChanges d ok).1 k
  obtain ⟨vaultIs, _, _, _, accounts, moved⟩ := Pots.tokensArrive d ok
  have facts := (Pots.nothingElseChanges d ok).2.2 funded
  obtain ⟨record, dexRecord, _⟩ := p.records funded
  by_cases mkt : k = d.mkt.key
  · subst mkt
    have lives := funded.1 d.mkt.key (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have after := facts.1 d.mkt.key (List.mem_cons_self ..)
    have size : (d.after.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := by
      exact (p.sizes funded).1.trans marketIs.2.1
    have magic : (Audit.marketRec d.after d.mkt.key).magic = (Audit.marketRec d.c d.mkt.key).magic := by
      rw [record]
      change (d.pot.takeMarket d.market d.amount).magic = d.market.magic
      cases d.pot <;> rfl
    obtain ⟨i, v, bytes⟩ := p.marketBytes funded
    refine .market ⟨lives, marketIs.1, marketIs.2.1, marketIs.2.2.1⟩
      ⟨?_, after.1, size, magic.trans marketIs.2.2.1⟩ marketIs.2.2.2 ?_ ?money
    case money =>
      change Audit.Headline.InsuranceStays d.sg d.market (Audit.marketRec d.after d.mkt.key)
      intro _ stranger
      have named := Pots.onlyTheNamedKey d ok
      rw [record]
      revert named
      cases d.pot with
      | insurance =>
        intro named
        have same : d.market.insuranceAuth = d.auth.key := named.1
        exact absurd (show d.market.insuranceAuth ∈ d.sg from same ▸ named.2.1) stranger
      | buffer => exact fun _ => ⟨fun _ => Nat.le_refl _, fun _ _ => Nat.le_refl _⟩
    · rw [after.2]
      exact lives
    · unfold OnlyMarketCounters
      rw [bytes]
  by_cases dex : k = d.dex.key
  · subst dex
    have after := facts.1 d.dex.key (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have size : (d.after.acctOrEmpty d.dex.key).data.size = Dex.size.toNat := by
      exact (p.sizes funded).2.trans dexIs.2.1
    refine .dex ⟨dexIs.1, dexIs.2.1⟩ ⟨after.1, size⟩ rfl ?_
    have same : ∀ (pot : Audit.Pots.Pot) (x : Percolator.Dex) (n : UInt64),
        (pot.takeDex x n).version = x.version ∧ (pot.takeDex x n).vaultBump = x.vaultBump ∧
        (pot.takeDex x n).decimals = x.decimals ∧ (pot.takeDex x n).allowFreeze = x.allowFreeze ∧
        (pot.takeDex x n).quoteMint = x.quoteMint ∧ (pot.takeDex x n).vaultPda = x.vaultPda ∧
        (pot.takeDex x n).nextMarketId = x.nextMarketId ∧ (pot.takeDex x n).nextPortfolioId = x.nextPortfolioId :=
      fun pot x n => by cases pot <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have fields := same d.pot d.dexNow d.amount
    rw [← dexRecord] at fields
    simp only [Audit.dexRec, Audit.Pots.Call.dexNow] at fields
    obtain ⟨v, vb, dc, af, qm, vp, nm, np⟩ := fields
    rw [Rec.Dex.layout_readBytes, Rec.Dex.layout_readBytes]
    simp only [v, vb, dc, af, qm, vp, nm, np]
  have token : ∀ x ∈ [d.vault.key, d.destTok.key], (d.c.acctOrEmpty x).owner = splTokenProgId ∧
      (d.c.acctOrEmpty x).data.size = 165 := fun x m => ⟨(accounts x m).1, (accounts x m).2.1⟩
  by_cases vault : k = d.vault.key
  · subst vault
    have was := token d.vault.key (List.mem_cons_self ..)
    have only := facts.2.2.1
    exact .token was ⟨only.1.trans was.1, only.2.1.trans was.2⟩ fun _ => .inl vaultIs
  by_cases dest : k = d.destTok.key
  · subst dest
    have was := token d.destTok.key (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have only := facts.2.1
    refine .token was ⟨only.1.trans was.1, only.2.1.trans was.2⟩ fun fell => ?_
    have more := (moved funded).1
    have old : Audit.tokens d.c d.destTok.key = (d.c.acctOrEmpty d.destTok.key).splAmount.toNat :=
      Money.tokens_eq (.inl was.1)
    have new : Audit.tokens d.after d.destTok.key = (d.after.acctOrEmpty d.destTok.key).splAmount.toNat :=
      Money.tokens_eq (.inl (only.1.trans was.1))
    omega
  rcases others (by simp [mkt, dex, dest, vault]) with same | ⟨_, empty, gone⟩
  · refine .same ?_
    unfold Chain.acctOrEmpty
    rw [same]
  · refine .removed empty ?_
    unfold Chain.acctOrEmpty
    rw [gone]
    rfl

private theorem sides_keep_rules {a b : Rec.Market} {u v : UInt32}
    (h : Audit.Positions.OnlyMoneyAndSides (Rec.Market.toLayout u a) (Rec.Market.toLayout v b)) :
    OnlyMarketCounters a b := by
  unfold Audit.Positions.OnlyMoneyAndSides Rec.Market.toLayout at h
  unfold OnlyMarketCounters
  cases a
  cases b
  simp only [Percolator.Market.mk.injEq] at h
  simp only [Rec.Market.mk.injEq]
  simp_all

/-- Refresh and mode 0 of the liquidation. -/
theorem portfolio_kept {op : UInt8} (r : Audit.PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose)
    (h : r.Happened) (funded : ∀ k ∈ r.portfolio.key :: r.markets.map (·.key), (r.c.acctOrEmpty k).lamports ≠ 0) :
    Kept r.pid r.dex.key r.sg r.c r.after := by
  intro k
  have isP := PortfolioThen.is_portfolio which h
  rcases PortfolioSane.kinds which h k with rfl | ⟨l, m, rfl⟩ | same
  · have after := (PortfolioSane.portfolio_iff which h r.portfolio.key).mpr isP
    obtain ⟨-, mine, -⟩ := PortfolioRan.onlyTheseAccounts r which h.1
    have lives := funded r.portfolio.key (List.mem_cons_self ..)
    have still : (r.after.acctOrEmpty r.portfolio.key).lamports ≠ 0 := by
      change r.portfolio.new.lamports ≠ 0
      rw [mine.2.1]
      exact lives
    have dexOf : ∀ c, (Rec.Portfolio.readBytes (c.acctOrEmpty r.portfolio.key).data).dex =
        (Audit.portfolioRec c r.portfolio.key).dex := fun c => by
      unfold Audit.portfolioRec
      rw [Rec.Portfolio.layout_readBytes]
      rfl
    exact .portfolio ⟨lives, isP.1, isP.2.1, isP.2.2.1⟩ ⟨still, after.1, after.2.1, after.2.2.1⟩
      ((dexOf r.c).trans isP.2.2.2) ((dexOf r.after).trans after.2.2.2)
  · have isM := ((h.2.2.1 _ isP).2.2.2 l m).1
    have after := (PortfolioSane.market_iff which h l.market).mpr isM
    obtain ⟨-, -, lamports⟩ := PortfolioSane.market_account which h m
    have listed : l.market ∈ r.markets.map (·.key) := by
      obtain ⟨-, -, perm, -⟩ := PortfolioRan.wholePortfolio r which h
      exact perm.mem_iff.mpr (List.mem_map.mpr ⟨l, m, rfl⟩)
    have lives := funded l.market (List.mem_cons_of_mem _ listed)
    have recOf : ∀ c, Audit.marketRec c l.market = Rec.Market.toLayout
        (byteArrayReadU32 (c.acctOrEmpty l.market).data 0) (Rec.Market.readBytes (c.acctOrEmpty l.market).data) :=
      fun c => Rec.Market.layout_readBytes _
    refine .market ⟨lives, isM.1, isM.2.1, isM.2.2.1⟩ ⟨by rwa [lamports], after.1, after.2.1, after.2.2.1⟩
      ?_ (sides_keep_rules (u := byteArrayReadU32 (r.c.acctOrEmpty l.market).data 0)
        (v := byteArrayReadU32 (r.after.acctOrEmpty l.market).data 0) ?_) ?_
    · have d := isM.2.2.2
      rw [recOf] at d
      exact d
    · rw [← recOf, ← recOf]
      exact PortfolioAgain.only_sides which h m
    · intro _ _
      have books := PortfolioMoney.marketMoney r which h l m
      obtain ⟨-, insurance, lent, -⟩ := books
      have status := (PortfolioSane.rules which h isM).2
      refine ⟨fun _ => ?_, fun now notYet => ?_⟩
      · change (r.m l).insurance.toNat + (r.m l).insFronted.toNat ≤
          (Audit.marketRec r.after l.market).insurance.toNat + (Audit.marketRec r.after l.market).insFronted.toNat
        omega
      · rcases status with same | winding
        · exact absurd (same.symm.trans now) notYet
        · have other : STATUS_WINDDOWN ≠ STATUS_RESOLVED := by decide
          exact absurd (winding.symm.trans now) other
  · exact .same same

/-- Op 13. -/
theorem clear_kept (r : Audit.ClearPosition.Clear) : Kept r.pid r.dex r.sg r.c r.after := by
  intro k
  obtain ⟨⟨l, only, free, others⟩, -, market, portfolio, lamports, rest, -⟩ := ClearPosition.closesOnePosition r
  have wasMarket : IsMarket r.c r.pid r.dex r.mkt.key := only.2.1
  have funded := r.sane.2.2.2
  have same (p : Pubkey) (m : p ∈ [r.mkt.key, r.pfl.key]) := lamports p m
  by_cases mkt : k = r.mkt.key
  · subst mkt
    have lives := funded _ (.inl wasMarket)
    have now := same r.mkt.key (List.mem_cons_self ..)
    have recOf : ∀ c, Audit.marketRec c r.mkt.key = Rec.Market.toLayout
        (byteArrayReadU32 (c.acctOrEmpty r.mkt.key).data 0) (Rec.Market.readBytes (c.acctOrEmpty r.mkt.key).data) :=
      fun c => Rec.Market.layout_readBytes _
    have moved : Audit.marketRec r.after r.mkt.key = { Audit.marketRec r.c r.mkt.key with
        oiLong := (Audit.marketRec r.after r.mkt.key).oiLong,
        oiShort := (Audit.marketRec r.after r.mkt.key).oiShort,
        rawBasisLong := (Audit.marketRec r.after r.mkt.key).rawBasisLong,
        rawBasisShort := (Audit.marketRec r.after r.mkt.key).rawBasisShort,
        adlLong := (Audit.marketRec r.after r.mkt.key).adlLong,
        adlShort := (Audit.marketRec r.after r.mkt.key).adlShort,
        activeLegs := (Audit.marketRec r.after r.mkt.key).activeLegs } := others.1
    refine .market ⟨lives, wasMarket.1, wasMarket.2.1, wasMarket.2.2.1⟩
      ⟨by rwa [now], market.1, market.2.1, market.2.2.1⟩ ?_ (sides_keep_rules
        (u := byteArrayReadU32 (r.c.acctOrEmpty r.mkt.key).data 0)
        (v := byteArrayReadU32 (r.after.acctOrEmpty r.mkt.key).data 0) ?_) ?_
    · have d := wasMarket.2.2.2
      rw [recOf] at d
      exact d
    · rw [← recOf, ← recOf]
      unfold Audit.Positions.OnlyMoneyAndSides
      rw [moved]
    · change Audit.Headline.InsuranceStays r.sg (Audit.marketRec r.c r.mkt.key) (Audit.marketRec r.after r.mkt.key)
      rw [moved]
      intro _ _
      exact ⟨fun _ => Nat.le_refl _, fun now notYet => absurd now notYet⟩
  by_cases pfl : k = r.pfl.key
  · subst pfl
    have lives := funded _ (.inr r.ours)
    have now := same r.pfl.key (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have dexOf : ∀ c, (Rec.Portfolio.readBytes (c.acctOrEmpty r.pfl.key).data).dex =
        (Audit.portfolioRec c r.pfl.key).dex := fun c => by
      unfold Audit.portfolioRec
      rw [Rec.Portfolio.layout_readBytes]
      rfl
    exact .portfolio ⟨lives, r.ours.1, r.ours.2.1, r.ours.2.2.1⟩
      ⟨by rwa [now], portfolio.1, portfolio.2.1, portfolio.2.2.1⟩
      ((dexOf r.c).trans r.ours.2.2.2) ((dexOf r.after).trans portfolio.2.2.2)
  refine .same ?_
  unfold Chain.acctOrEmpty
  rw [rest k (by simp [mkt, pfl])]

end Percolator.Core.Proofs.Never
