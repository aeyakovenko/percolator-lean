import LeanSVM.Verify.TransactionHandlerPda
import Percolator.Oracles.Audit.AdapterInit

/-! `InitPromises` from `Handler.ran_pda_no_call`. -/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterInit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Oracle Percolator.OracleAdapter
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslPdaExt HandlerContract
open Percolator.Oracles.Audit.AdapterInit

theorem plain_eq : initAdapterPlain = fun input => Handler.entryPda plainAuthority initPlain (input := input) :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem quote_eq : initAdapterQuote = fun input => Handler.entryPda quoteAuthority initQuote (input := input) :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

variable {n : Nat} {adp percProg mkt : Fin n} {read : Query (Fin n) 117 AdapterSetup}
  {signer : PdaSigner (Fin n)}

theorem safe : (initHandler adp percProg mkt read signer).toUpdateN.Safe := by
  refine (initHandler adp percProg mkt read signer).toVerifiedHandlerN.safe
    (tSpecs := fun _ => freshAdapter)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  intro f hf
  have inside : ∀ r : Rec.Adapter, ((Rec.Adapter.init r).words.all
      fun f => decide (f.1.toNat + 8 ≤ 464)) = true := fun _ => rfl
  exact of_decide_eq_true (List.all_eq_true.mp (inside _) f hf)

theorem bounded (inside : ∀ x : Query.Inputs (Fin n), 117 ≤ x.ix.size →
      UInt64.ofNat (x.acct mkt).data.size = MktOff.size → read.bounded x) :
    (initHandler adp percProg mkt read signer).toUpdateN.Bounded := by
  refine (initHandler adp percProg mkt read signer).toVerifiedHandlerN.bounded (fun p hp => ?_)
    (fun x long sat _ => ?_)
  · simp only [initHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 464 by decide⟩
    · exact ⟨trivial, show MktOff.magic.toNat + 4 ≤ MktOff.size.toNat by decide⟩
  · have size : UInt64.ofNat (x.acct mkt).data.size = MktOff.size :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize _ rfl
    exact inside x long size

theorem bind_inv {ι α β : Type} {l : Nat} {q : Query ι l α} {f : α → Query ι l β} {x : Query.Inputs ι} {y : β}
    (h : (q >>= f).eval x = .ok y) : ∃ a, q.eval x = .ok a ∧ (f a).eval x = .ok y := by
  change (q.eval x >>= fun a => (f a).eval x) = .ok y at h
  cases e : q.eval x with
  | error => rw [e] at h; exact nomatch h
  | ok a => rw [e] at h; exact ⟨a, rfl, h⟩

theorem check_inv {ι : Type} {l : Nat} {b : Bool} {err : UInt64} {x : Query.Inputs ι} {u : Unit}
    (h : (Query.check (l := l) b err).eval x = .ok u) : b = true := by
  change (if b then Except.ok () else .error err) = .ok u at h
  cases b
  · exact nomatch h
  · rfl

theorem setup_ok {auth percProg mkt feed : Fin n} {hasQuote : Bool} {quote : Query (Fin n) 117 QuotePins}
    {x : Query.Inputs (Fin n)} {s : AdapterSetup}
    (h : (adapterSetup auth percProg mkt feed hasQuote quote).eval x = .ok s) :
    ∃ q, quote.eval x = .ok q ∧ Checked x auth percProg mkt feed hasQuote s ∧
      s.quoteFeed = q.account ∧ s.quoteFeedOwner = q.owner ∧ s.quoteFeedId = q.id := by
  unfold adapterSetup at h
  obtain ⟨len, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cLen := check_inv h1
  obtain ⟨lam, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cLive := check_inv h1
  obtain ⟨st, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cStatus := check_inv h1
  obtain ⟨oa, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cOracle := check_inv h1
  obtain ⟨mm, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cStep := check_inv h1
  obtain ⟨ft, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨qft, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨age, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨conf, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨fund, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cFt := check_inv h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cQft := check_inv h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cLim := check_inv h1
  obtain ⟨fid, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨hyb, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨alpha, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨dev, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨ewma, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cAvg := check_inv h1
  obtain ⟨q, hq, h⟩ := bind_inv h
  obtain ⟨k1, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨k2, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨k3, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨k4, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨k5, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  cases Except.ok.inj h
  refine ⟨q, hq, ?_, rfl, rfl, rfl⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, ge_iff_le,
    gt_iff_lt] at cLen cLive cStatus cOracle cStep cFt cLim cAvg
  obtain ⟨⟨⟨age1, age2⟩, conf1⟩, fund1⟩ := cLim
  obtain ⟨⟨⟨⟨hyb1, alpha1⟩, dev1⟩, ewma1⟩, avg⟩ := cAvg
  refine { length := cLen, authority := rfl, percProg := rfl, market := rfl, feedAccount := rfl,
           feedOwner := rfl, feedAlive := cLive, marketStatus := cStatus, marketOracle := cOracle,
           marketStep := cStep, feedType := ⟨rfl, cFt⟩, quoteFeedType := ⟨rfl, ?_⟩,
           maxFeedAge := ⟨rfl, age1, age2⟩, maxConfBps := ⟨rfl, conf1⟩, fundingBps := ⟨rfl, fund1⟩,
           feedId := rfl, hybrid := hyb1, alpha := ⟨rfl, alpha1⟩, maxDev := ⟨rfl, dev1⟩,
           initEwma := ⟨rfl, ewma1⟩, noAverage := ?_, flags := rfl }
  · cases hasQuote
    · simpa using cQft
    · simpa using cQft
  · intro a0 h0
    change byteArrayReadU64 x.ix (93 : UInt64).toNat = 0 at a0
    rcases avg with (pos | hy) | zero
    · rw [a0] at pos; exact absurd pos (by decide)
    · exact absurd h0 hy
    · exact zero

/-- The read stays inside the accounts and the data. -/
theorem setup_bounded {auth percProg mkt feed : Fin n} {hasQuote : Bool} {quote : Query (Fin n) 117 QuotePins}
    (inside : ∀ x : Query.Inputs (Fin n), 117 ≤ x.ix.size → quote.bounded x) (x : Query.Inputs (Fin n))
    (long : 117 ≤ x.ix.size) (size : UInt64.ofNat (x.acct mkt).data.size = MktOff.size) :
    (adapterSetup auth percProg mkt feed hasQuote quote).bounded x := by
  unfold adapterSetup
  repeat' first
    | exact trivial
    | exact inside x long
    | apply And.intro
    | intro _ _
  all_goals first
    | exact Nat.le_trans (show _ ≤ 117 by decide) long
    | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct mkt).data.size).toNat
       rw [size]
       decide)

theorem pins_bounded {quote : Fin n} (x : Query.Inputs (Fin n)) : (quotePins quote).bounded x := by
  unfold quotePins
  repeat' first
    | exact trivial
    | apply And.intro
    | intro _ _

theorem pins_ok {quote : Fin n} {x : Query.Inputs (Fin n)} {q : QuotePins}
    (h : (quotePins quote).eval x = .ok q) :
    (x.acct quote).lamports ≠ 0 ∧ q.account = x.key quote ∧ q.owner = (x.acct quote).owner ∧
      q.id = byteArrayReadPubkey x.ix 60 := by
  unfold quotePins at h
  obtain ⟨lam, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have live := check_inv h1
  obtain ⟨k1, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨k2, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨k3, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  cases Except.ok.inj h
  exact ⟨by simpa using live, rfl, rfl, rfl⟩

theorem plainPromise : PlainInit := by
  intro c c' ms sg ix pid calls bounds ran
  rw [plain_eq] at ran
  obtain ⟨_, s, _, saw, checked, -, read, -, -, none, wrote⟩ :=
    Handler.ran_pda_no_call initPlain (fun _ => safe)
      (fun _ => bounded fun x long size => setup_bounded (fun _ _ => trivial) x long size)
      (fun _ _ _ _ => rfl) bounds ran
  obtain ⟨q, hq, ok, a, b, d⟩ := setup_ok read
  cases Except.ok.inj hq
  exact ⟨_, s, saw, checked, ok, a, b, d, none, wrote⟩

theorem quotePromise : QuoteInit := by
  intro c c' ms sg ix pid calls bounds ran
  rw [quote_eq] at ran
  obtain ⟨_, s, _, saw, checked, -, read, -, -, none, wrote⟩ :=
    Handler.ran_pda_no_call initQuote (fun _ => safe)
      (fun _ => bounded fun x long size => setup_bounded (fun x _ => pins_bounded x) x long size)
      (fun _ _ _ _ => rfl) bounds ran
  obtain ⟨q, hq, ok, a, b, d⟩ := setup_ok read
  obtain ⟨live, ka, ko, ki⟩ := pins_ok hq
  exact ⟨_, s, saw, checked, ok, a.trans ka, b.trans ko, live, d.trans ki, none, wrote⟩

theorem initPromises : InitPromises := ⟨plainPromise, quotePromise⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.AdapterInit."

end Percolator.Oracles.Proofs.AdapterInit
