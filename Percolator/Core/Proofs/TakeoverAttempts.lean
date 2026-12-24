import Percolator.Core.Proofs.TakeoverCalls
import Percolator.Core.Proofs.TradeShows

/-!
# What the handler of Op 15 shows the table

`takes`: an accepted takeover is a `Done` with the right signature, and it changes no record of another DEX. The second
part assumes nothing about any DEX: it follows from the checks on the accounts and from which accounts are written.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverAttempts

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.OfferCall
open LeanSVM.Verify.VerifiedHandler (prefixIndex)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText
open Percolator.Core.Impl.TakeoverProgram
open Percolator.Core.Proofs.TakeoverRan (inp)

/-- Everything that is written is one of the two portfolios or a passed market. -/
theorem written {x : Query.Inputs (Fin 4)} {b : OfferCall.Asked Read St} {out : List (Pubkey × ByteArray)}
    (ran : call.after x x b () = .ok out) :
    ∀ p ∈ out, p.1 = x.key 1 ∨ p.1 = x.key 2 ∨ ∃ e ∈ x.rest, e.key = p.1 := by
  have stepped_ : ∀ (l : List (TrailEntry × Nat)) (d d' : OfferCall.Done St), (∀ a ∈ l, a.1 ∈ x.rest) →
      (∀ p ∈ d.markets, ∃ e ∈ x.rest, e.key = p.1) → l.foldlM (call.stepOne x x ()) d = .ok d' →
      ∀ p ∈ d'.markets, ∃ e ∈ x.rest, e.key = p.1 := by
    intro l
    induction l with
    | nil =>
      intro d d' _ had ran
      cases ran
      exact had
    | cons a l ih =>
      intro d d' all had ran
      rw [List.foldlM_cons] at ran
      obtain ⟨m, one, rest⟩ := Join.bind_ok.mp ran
      refine ih m d' (fun b h => all b (List.mem_cons_of_mem _ h)) ?_ rest
      obtain ⟨e, i⟩ := a
      by_cases asked : call.traded x i = true
      · obtain ⟨j, T, k, M, v, -, -, -, rfl⟩ := (TakeoverRan.step_one asked one).ran
        intro p mem
        rcases List.mem_append.mp mem with old | new
        · exact had p old
        · rw [List.mem_singleton.mp new]
          exact ⟨e, all (e, i) List.mem_cons_self, rfl⟩
      · rw [TakeoverRan.step_skip x d (e, i) (Bool.eq_false_iff.mpr asked)] at one
        cases one
        exact had
  have topped_ : ∀ (l : List (TrailEntry × Nat)) (d d' : OfferCall.Done St),
      l.foldlM (call.topBoth topUp x) d = .ok d' → d'.markets = d.markets := by
    intro l
    induction l with
    | nil =>
      intro d d' ran
      cases ran
      rfl
    | cons a l ih =>
      intro d d' ran
      rw [List.foldlM_cons] at ran
      obtain ⟨m, one, rest⟩ := Join.bind_ok.mp ran
      rw [ih _ _ rest]
      obtain ⟨e, i⟩ := a
      by_cases asked : call.traded x i = true
      · obtain ⟨T, M, s, s', -, -, rfl⟩ := (TakeoverRan.top_one asked one).ran
        rfl
      · rw [TakeoverRan.top_skip x d (e, i) (Bool.eq_false_iff.mpr asked)] at one
        cases one
        rfl
  unfold OfferCall.after at ran
  dsimp only at ran
  obtain ⟨d1, stepped, ran⟩ := Join.bind_ok.mp ran
  obtain ⟨s, -, ran⟩ := Join.bind_ok.mp ran
  obtain ⟨d3, topped, ran⟩ := Join.bind_ok.mp ran
  obtain ⟨takerSums, -, ran⟩ := Join.bind_ok.mp ran
  obtain ⟨makerSums, -, ran⟩ := Join.bind_ok.mp ran
  obtain ⟨v, -, ran⟩ := Join.bind_ok.mp ran
  have markets : ∀ p ∈ d3.markets, ∃ e ∈ x.rest, e.key = p.1 := by
    rw [topped_ _ _ _ topped]
    change ∀ p ∈ d1.markets, ∃ e ∈ x.rest, e.key = p.1
    exact stepped_ _ _ _ (fun a mem => List.fst_mem_of_mem_zipIdx mem) (by intro _ h; cases h) stepped
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
  intro p mem
  rw [← ran] at mem
  rcases List.mem_append.mp mem with m | two
  · exact .inr (.inr (markets p m))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at two
    rcases two with rfl | rfl
    · exact .inr (.inl rfl)
    · exact .inl rfl

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- What the checks say of an account that may be written: it is a record of the DEX of the call, of one size. -/
theorem of_this_dex (count : 4 ≤ ms.length) {b : OfferCall.Asked Read St}
    (did : call.before (inp c ms sg ix pid count) c.slot = .ok b) {k : Pubkey}
    (may : k = (inp c ms sg ix pid count).key 1 ∨ k = (inp c ms sg ix pid count).key 2 ∨
      ∃ e ∈ (inp c ms sg ix pid count).rest, e.key = k) {dex : Pubkey}
    (is : MarketOf c pid dex k ∨ PortfolioOf c pid dex k) : dex = (inp c ms sg ix pid count).key 0 := by
  obtain ⟨a, pre, admits, -⟩ := (Join.before_iff call _ _ _).mp did
  unfold OfferCall.Rep.preEval at pre
  split at pre
  · cases pre
  split at pre
  · cases pre
  obtain ⟨specs, -, read⟩ := (VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ _ _).mp pre
  have portfolios := TakeoverRan.read_eval count read
  dsimp only at portfolios
  obtain ⟨-, dexL, dexT, -⟩ := portfolios
  have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  have portfolio (i : Fin 4) (mem : (i, Impl.TradeRecords.portfolioSpec) ∈ call.reads.specs)
      (field : byteArrayReadPubkey ((inp c ms sg ix pid count).acct i).data Rec.Portfolio.dexOff.toNat =
        (inp c ms sg ix pid count).key 0) (here : k = (inp c ms sg ix pid count).key i) :
      dex = (inp c ms sg ix pid count).key 0 := by
    have size : UInt64.ofNat (c.acctOrEmpty k).data.size = Rec.Portfolio.accountSize := by
      rw [here]
      exact (specs _ mem).exactSize _ rfl
    rcases is with m | p
    · refine absurd ?_ sizes
      rw [← size, m.2.1, UInt64.ofNat_toNat]
    · refine p.2.2.2.symm.trans ?_
      rw [here]
      exact field
  rcases may with here | here | ⟨e, at_, rfl⟩
  · exact portfolio 1 (by simp [call, reads]) dexL here
  · exact portfolio 2 (by simp [call, reads]) dexT here
  have acct : e.acct = c.acctOrEmpty e.key := by
    obtain ⟨j, -, rfl⟩ := mem_trailingEntries at_
    rfl
  have ok := admits e at_
  unfold OfferCall.admit at ok
  split at ok
  · cases ok
  obtain ⟨⟨⟩, checked, refs⟩ := Join.bind_ok.mp ok
  have spec := (VerifiedHandler.AccountSpec.check_eval_ok_iff _ _ _).mp checked
  have size : UInt64.ofNat (c.acctOrEmpty e.key).data.size = Rec.Market.size := by
    rw [← acct]
    exact spec.exactSize _ rfl
  have field : byteArrayReadPubkey (c.acctOrEmpty e.key).data Rec.Market.dexOff.toNat =
      (inp c ms sg ix pid count).key 0 := by
    rw [← acct]
    simp only [call, reads, List.forIn_cons, List.forIn_nil] at refs
    by_cases same : byteArrayReadPubkey e.acct.data Rec.Market.dexOff.toNat = (inp c ms sg ix pid count).key 0
    · exact same
    · rw [ite_eq_left (bne_iff_ne.mpr same)] at refs
      cases refs
  rcases is with m | p
  · exact m.2.2.2.symm.trans field
  · refine absurd ?_ sizes
    rw [← size, p.2.1, UInt64.ofNat_toNat]

theorem takes (d : Attempt Percolator.Core.Impl.TakeoverProgram.entry 15 0) (ok : d.ok) : TradeAttempts.Takes d := by
  have ran_ := d.ran ok
  obtain ⟨st, post, same, stack, now, time, calls_, caller, privileges, lens, rent, policy, unlinked, run, done_,
    made⟩ := ran_
  obtain ⟨count, b, out, did, noCalls, after, replied⟩ := Percolator.Core.Impl.TakeoverProgram.ran d.c d.committed
    d.metas d.sg d.ix d.pid d.calls st.cpiHandler d.fits (by decide)
    ⟨st, post, rfl, same, stack, now, time, calls_, caller, privileges, lens, rent, policy, unlinked, run, done_,
      made⟩
  let r : Call := { d with enough := count }
  have afterIs : d.after = removeEmptied d.c d.committed := d.after_eq ok
  refine ⟨(inp d.c d.metas d.sg d.ix d.pid count).key 0, fun y k other is => ?_, fun sane => ?_⟩
  · have out_ : k ∉ out.map Prod.fst := fun mem => by
      obtain ⟨p, at_, rfl⟩ := List.mem_map.mp mem
      exact other (of_this_dex count did (written after p at_) is)
    have kept : d.committed.acctOrEmpty k = d.c.acctOrEmpty k := replied.others k out_ (by omega)
    rw [afterIs, ← kept]
    unfold removeEmptied Chain.acctOrEmpty
    dsimp only
    cases get : d.committed.accts k with
    | none => rfl
    | some a =>
      dsimp only
      rw [ite_eq_right]
      intro gone
      have is_ : d.committed.acctOrEmpty k = a := by
        unfold Chain.acctOrEmpty
        rw [get]
      refine gone.2 ?_
      rw [← is_, kept]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have does := TakeoverCalls.does r ⟨ok, sane⟩
    refine ⟨r.hit, rfl, ⟨rfl, rfl, rfl, does.done, ?_, fun k out_ => ?_⟩⟩
    · unfold TradeAttempts.entryOf
      rw [noCalls]
      exact does.signed
    · obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, rest⟩ := does.done.calculation
      have now : d.after = d.committed := does.now
      rw [← now]
      exact rest k out_

/-- **Op 15 in the first three tables.** -/
theorem firstRows : TradeAttempts.FirstRows IxOp.takeover :=
  .takes (Percolator.Core.routes (by simp [Percolator.Core.rows] :
    (IxOp.takeover, Impl.TakeoverProgram.entry) ∈ Percolator.Core.rows)) takes

end Percolator.Core.Proofs.TakeoverAttempts
