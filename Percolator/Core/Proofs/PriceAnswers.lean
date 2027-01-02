import LeanSVM.Verify.CalleeAnswersTransfer
import Percolator.Core.Audit.PriceAnswers
import Percolator.Core.Proofs.RealCall
import Percolator.Core.Proofs.Price

/-!
# Percolator.Core.Proofs.PriceAnswers

A call of Core's price instruction, made by another program: if Core would take the price it runs on the accounts as
they are, and Core's own run of it is what a `cpi` that answers is made of.
-/

set_option autoImplicit false

namespace Percolator.Core.Proofs.PriceAnswers

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open Percolator Percolator.Core.Audit Percolator.Core.Audit.Cranks Percolator.Core.Audit.PriceAnswers
open Percolator.Core.Proofs (RealCall)

/-- A price that Core takes is one that its instruction runs on. -/
theorem core_runs {c c₁ : Chain} {caller core market oracle : Pubkey} {text_ : List UInt8}
    {written : List (Pubkey × Contract.Words)} (takes : CoreWouldTake c caller core market oracle text_)
    (wrote : Wrote c c₁ caller written) (apart : market ∉ written.map Prod.fst ∧ oracle ∉ written.map Prod.fst) :
    Runs caller core Percolator.Core.program text_ (asked market oracle) c₁ := by
  obtain ⟨-, d, chain, program, signs, data, listed, lim, may⟩ := takes
  subst chain
  have same : ∀ m ∈ d.metas, c₁.acctOrEmpty m.key = d.c.acctOrEmpty m.key := fun m member => by
    refine wrote.others _ ?_
    have : m.key ∈ d.metas.map TxAccMeta.key := List.mem_map_of_mem member
    rw [listed] at this
    rcases List.mem_cons.mp this with here | this
    · exact here ▸ apart.1
    · exact List.mem_singleton.mp this ▸ apart.2
  have fits : AgaveTxBounds c₁ d.metas d.sg d.ix := by
    have specs : ∀ (metas seen : List TxAccMeta) (keys : List Pubkey), (∀ m ∈ seen, m ∈ d.metas) →
        txAccSpecsAux c₁ metas d.sg keys seen = txAccSpecsAux d.c metas d.sg keys seen := fun metas seen => by
      induction seen with
      | nil => exact fun _ _ => rfl
      | cons m rest ih =>
        intro keys inside
        have here := same m (inside m (List.mem_cons_self ..))
        have later : ∀ n ∈ rest, n ∈ d.metas := fun n member => inside n (List.mem_cons_of_mem _ member)
        simp only [txAccSpecsAux, here, ih _ later]
    have bounds := d.fits
    unfold AgaveTxBounds txAccSpecs at bounds ⊢
    rw [specs _ _ _ fun _ member => member]
    exact ⟨bounds.1, fun m member => (same m member).symm ▸ bounds.2.1 m member, bounds.2.2⟩
  have listedKeys : (asked market oracle).map (·.1) = d.metas.map TxAccMeta.key := by
    rw [listed]
    rfl
  have unique : ((asked market oracle).map (·.1)).Nodup := listedKeys ▸ may.2.1
  have signers : ∀ key, key ∈ d.sg ↔ ∃ w, (key, w, true) ∈ asked market oracle := fun key => by
    simp [signs, asked]
  have text : d.ix.data.toList = text_ := by
    rw [data]
  have bounds : AgaveTxBounds c₁ (metasOf (asked market oracle)) d.sg d.ix := listed ▸ fits
  have unique_ : (((metasOf (asked market oracle)).take 2).map TxAccMeta.key).Nodup := by
    rw [show (metasOf (asked market oracle)).take 2 = metasOf (asked market oracle) from rfl, ← listed]
    exact may.2.1
  have runs : ∀ inner linked returns, CpiPolicyNested d.pid inner → PinnedUnlinked linked →
      ∃ post, Handler.entry (fun slot => Core.Impl.NewPrice.newPrice ⟨slot, c₁.unixTimestamp⟩) getClockSlot 1 ACC_MEM_LO
        { serializeTxWithCpi c₁ (metasOf (asked market oracle)) d.sg d.ix d.pid inner with
          linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post :=
    fun inner linked returns policy unlinked => by
      let e : Price :=
        { d with
          c := c₁
          cpi := inner
          linked := linked
          returns := returns
          policy := policy
          unlinked := unlinked
          fits := fits }
      have allowed : e.Allowed := by
        have old : e.mkt.old = d.mkt.old := by
          refine same _ ?_
          change d.metas[0]'_ ∈ d.metas
          exact List.getElem_mem _
        have before : e.mkt.before = d.mkt.before := by
          change Percolator.Rec.Market.readBytes e.mkt.old.data = Percolator.Rec.Market.readBytes d.mkt.old.data
          rw [old]
        have slot : e.c.slot = d.c.slot := wrote.slot
        have new : e.new = d.new := rfl
        have writable : e.mkt.writable = d.mkt.writable := rfl
        have signed : e.oracle.signed = d.oracle.signed := rfl
        have key : e.oracle.key = d.oracle.key := rfl
        have distinct : e.Distinct = d.Distinct := rfl
        have metas : e.metas = d.metas := rfl
        have ixSame : e.ix = d.ix := rfl
        have pidSame : e.pid = d.pid := rfl
        unfold Price.Allowed Price.kLong Price.kShort Price.long Price.short Price.exact Price.step Price.gain
          Price.funding Price.owed Price.empty Price.diff Price.budget Price.dt at may ⊢
        simp only [before, old, slot, new, writable, signed, key, distinct, metas, ixSame, pidSame] at may ⊢
        exact may
      have held : Positions.Limits e.mkt.before := by
        have old : e.mkt.old = d.mkt.old := by
          refine same _ ?_
          change d.metas[0]'_ ∈ d.metas
          exact List.getElem_mem _
        change Positions.Limits (Percolator.Rec.Market.readBytes e.mkt.old.data)
        rw [old]
        exact lim
      obtain ⟨post, done⟩ := (Percolator.Core.Audit.Cranks.price_works e held).mpr allowed
      refine ⟨post, ?_⟩
      rw [← listed]
      have short : ((e.metas.take 2).map TxAccMeta.key).Nodup :=
        (may.2.1 : e.Distinct).sublist ((List.take_sublist 2 e.metas).map _)
      refine (Handler.entryTimed_start Core.Impl.NewPrice.newPrice 1 e.cpi e.linked e.returns e.fits e.enough
        short).symm.trans ?_
      exact (exactly_ok e.fits (show e.start.mem = _ from rfl)
        ((Percolator.Core.Audit.Cranks.routes_price e.c e.metas e.sg e.ix e.pid e.start e.fits rfl e.opcode.1
          e.opcode.2).symm.trans done.1) (show 2 < 2 ^ 64 by decide)).2
  have whole : Runs caller d.pid (Handler.entry (fun slot => Core.Impl.NewPrice.newPrice ⟨slot, c₁.unixTimestamp⟩) getClockSlot 1) text_
      (asked market oracle) c₁ :=
    VerifiedCpiHandler.runs_of_quiet (fun slot => Core.Impl.NewPrice.newPrice ⟨slot, c₁.unixTimestamp⟩)
      (Percolator.Core.Audit.Cranks.price_safe _)
      (Percolator.Core.Audit.Cranks.price_bounded _) (fun _ _ _ _ => rfl)
      (accounts := asked market oracle) rfl caller text
      signers unique bounds runs
  rw [← program]
  obtain ⟨sg, ix, ixData, signs', keys, bounds', ran⟩ := whole
  refine ⟨sg, ix, ixData, signs', keys, bounds', fun inner linked returns policy unlinked => ?_⟩
  obtain ⟨post, run, rest⟩ := ran inner linked returns policy unlinked
  refine ⟨post, ?_, rest⟩
  have sameIx : ix = d.ix := by
    have := congrArg List.toArray (ixData.trans text.symm)
    rw [Array.toArray_toList, Array.toArray_toList] at this
    exact ByteArray.ext this
  have nonempty : 0 < ix.size := sameIx ▸ d.opcode.1
  have byte : byteArrayRead ix 0 = IxOp.updateOracle := sameIx ▸ d.opcode.2
  have count : (metasOf (asked market oracle)).length = 2 := rfl
  refine (Percolator.Core.Audit.Cranks.routes_price c₁ (metasOf (asked market oracle)) sg ix d.pid
    { serializeTxWithCpi c₁ (metasOf (asked market oracle)) sg ix d.pid inner with
      linkedCalleeProgs := linked
      cpiReturnDataHandler := returns } bounds' rfl nonempty byte).trans ?_
  refine (exactly_run (n := 2) (pid := d.pid) bounds' (by rfl) (by decide)).trans ?_
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine (Handler.entryTimed_start Core.Impl.NewPrice.newPrice 1 inner linked returns bounds' (Nat.le_of_eq count.symm)
    (unique_ : (((metasOf (asked market oracle)).take 2).map TxAccMeta.key).Nodup)).trans run

/-- An account that is left with lamports is not one that was removed. -/
theorem of_lives {old new : Chain} {k : Pubkey} (lives : ((removeEmptied old new).acctOrEmpty k).lamports ≠ 0) :
    (removeEmptied old new).acctOrEmpty k = new.acctOrEmpty k := by
  cases get : new.accts k with
  | none => simp only [Chain.acctOrEmpty, removeEmptied, get]
  | some a =>
    by_cases emptied : a.lamports = 0 ∧ ¬ SameAcct (new.acctOrEmpty k) (old.acctOrEmpty k)
    · have gone : (removeEmptied old new).accts k = none := by simp [removeEmptied, get, emptied]
      exact absurd (by simp only [Chain.acctOrEmpty, gone]) lives
    · have stays : (removeEmptied old new).accts k = some a := by simp only [removeEmptied, get, emptied, ↓reduceIte]
      simp only [Chain.acctOrEmpty, stays, get]

/-- A price that Core takes, as a successful instruction of Core that keeps its accounts' owners, lamports and
sizes: what a `cpi` that answers this call is made of (`RealCall.accepts`). -/
theorem payment (p : Price) {market oracle : Pubkey} {data : List UInt8} (sg : p.sg = [oracle])
    (ix : p.ix = ⟨data.toArray⟩) (metas : p.metas = metasOf (asked market oracle)) (allowed : p.Allowed)
    (lim : Positions.Limits p.mkt.before)
    (small : ∀ a ∈ asked market oracle, (p.c.acctOrEmpty a.1).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat) :
    ∃ r : RealCall, r.program = p.pid ∧ r.data = data ∧ r.accounts = asked market oracle ∧ r.start = p.c ∧
      r.entry = Percolator.Core.program ∧ r.left = p.committed := by
  have okay : p.ok := (price_works _ lim).mpr allowed
  have key : p.mkt.key = market := by
    change (p.metas[0]'_).key = market
    simp only [metas]
    rfl
  have apart : oracle ≠ market := by
    have distinct : (p.metas.map TxAccMeta.key).Nodup := allowed.2.1
    rw [metas] at distinct
    exact fun equal => (List.nodup_cons.mp distinct).1 (List.mem_singleton.mpr equal.symm)
  have ran : CalleeRan p.pid Percolator.Core.program data (asked market oracle) p.c p.committed := by
    obtain ⟨post, done, accepted⟩ := okay
    have committed : p.committed = commitIx p.c (metasOf (asked market oracle)) [oracle] post := by
      unfold Attempt.committed
      rw [p.result_of_run done accepted, ← metas, ← sg]
    have entry : Percolator.Core.program ACC_MEM_LO p.start = .ok () post := done
    have start : p.start = { serializeTxWithCpi p.c (metasOf (asked market oracle)) [oracle] p.ix p.pid p.cpi with
        linkedCalleeProgs := p.linked, cpiReturnDataHandler := p.returns } := by
      rw [← metas, ← sg]
      rfl
    rw [start] at entry
    refine ⟨p.cpi, p.linked, p.returns, [oracle], p.ix, post, p.policy, p.unlinked, by rw [ix], fun k => ?_,
      ?_, entry, by rw [← metas, ← sg]; exact accepted, committed⟩
    constructor
    · intro member
      rw [List.mem_singleton.mp member]
      exact ⟨false, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
    · rintro ⟨w, member⟩
      simp only [asked, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, Bool.true_eq_false, and_false,
        false_or, and_true] at member
      exact List.mem_singleton.mpr member.1
    · rw [← metas, ← sg]
      exact p.fits
  have kept : ∀ a ∈ asked market oracle,
      (p.committed.acctOrEmpty a.1).owner = (p.c.acctOrEmpty a.1).owner ∧
      (p.committed.acctOrEmpty a.1).lamports = (p.c.acctOrEmpty a.1).lamports ∧
      (p.committed.acctOrEmpty a.1).data.size = (p.c.acctOrEmpty a.1).data.size := by
    obtain ⟨_, -, -, only, -, others⟩ := price_written _ okay
    intro a member
    simp only [asked, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · have owner : p.mkt.new.owner = p.mkt.old.owner := congrArg (·.owner) only.2.1
      have lamports : p.mkt.new.lamports = p.mkt.old.lamports := congrArg (·.lamports) only.2.1
      have after : p.after = removeEmptied p.c p.committed := by
        obtain ⟨post, done, accepted⟩ := okay
        unfold Attempt.after
        rw [p.result_of_run done accepted]
      have old : p.mkt.old = p.c.acctOrEmpty market := by
        change p.c.acctOrEmpty p.mkt.key = _
        rw [key]
      have new : p.mkt.new = p.committed.acctOrEmpty market := by
        change p.after.acctOrEmpty p.mkt.key = _
        rw [key, after]
        refine of_lives ?_
        rw [← after, ← key]
        change p.mkt.new.lamports ≠ 0
        rw [lamports]
        exact only.1
      have size : p.mkt.new.data.size = p.mkt.old.data.size := only.2.2
      rw [new, old] at owner lamports size
      exact ⟨owner, lamports, size⟩
    · have same : p.committed.acctOrEmpty oracle = p.c.acctOrEmpty oracle :=
        others oracle (show oracle ∉ [p.mkt.key] from key.symm ▸ fun m => apart (List.mem_singleton.mp m))
      change (p.committed.acctOrEmpty oracle).owner = (p.c.acctOrEmpty oracle).owner ∧
        (p.committed.acctOrEmpty oracle).lamports = (p.c.acctOrEmpty oracle).lamports ∧
        (p.committed.acctOrEmpty oracle).data.size = (p.c.acctOrEmpty oracle).data.size
      rw [same]
      exact ⟨rfl, rfl, rfl⟩
  exact ⟨{ program := p.pid, entry := Percolator.Core.program, data := data, accounts := asked market oracle,
           start := p.c, left := p.committed, ran := ran, kept := kept, small := small }, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Percolator.Core.Proofs.PriceAnswers
