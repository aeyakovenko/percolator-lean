import LeanSVM.Verify.TransactionHandlerPda
import LeanSVM.Verify.TransactionHandlerPdaWorks
import LeanSVM.Verify.HandlerMeetsPda
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.TypedRecordLemmas
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.LinkedCpiAuto
import Percolator.Oracles.Audit.AdapterInit

/-! Op 0 of the adapter: the promises of `Percolator.Oracles.Audit.AdapterInit`. -/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterInit

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslPdaExt HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open Percolator Percolator.Oracle Percolator.OracleAdapter
open LeanSVM.Verify.FrameAuto
open Percolator.Oracles.Audit.AdapterInit

/-! ### The handler -/

variable {n : Nat} {adp percProg mkt : Fin n} {read : Query (Fin n) 109 AdapterSetup}
  {signer : PdaSigner (Fin n)}

theorem safe : (initHandler adp percProg mkt read signer).toUpdateN.Safe := by
  refine (initHandler adp percProg mkt read signer).toVerifiedHandlerN.safe
    (tSpecs := fun _ => freshAdapter)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  intro f hf
  have inside : ∀ r : Rec.Adapter, ((Rec.Adapter.init r).words.all
      fun f => decide (f.1.toNat + 8 ≤ Rec.Adapter.size.toNat)) = true := fun _ => rfl
  exact of_decide_eq_true (List.all_eq_true.mp (inside _) f hf)

theorem bounded (inside : ∀ x : Query.Inputs (Fin n), 109 ≤ x.ix.size →
      UInt64.ofNat (x.acct mkt).data.size = MktOff.size → read.bounded x) :
    (initHandler adp percProg mkt read signer).toUpdateN.Bounded := by
  refine (initHandler adp percProg mkt read signer).toVerifiedHandlerN.bounded (fun p hp => ?_)
    (fun x long sat _ => ?_)
  · simp only [initHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ Rec.Adapter.size.toNat by decide⟩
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

/-- What the handler's checks say about its accounts `x`. -/
structure Checked {n : Nat} (x : Query.Inputs (Fin n)) (auth percProg mkt feed : Fin n) (hasQuote : Bool)
    (s : AdapterSetup) : Prop where
  length        : UInt64.ofNat x.ix.size = 109
  authority     : s.authority = x.key auth
  percProg      : s.percProg = x.key percProg
  market        : s.market = x.key mkt
  feedAccount   : s.feedAccount = x.key feed
  feedOwner     : s.feedOwner = (x.acct feed).owner
  feedAlive     : (x.acct feed).lamports ≠ 0
  named         : byteArrayReadPubkey (x.acct mkt).data MktOff.oracleAuth.toNat = x.key auth
  feedType      : s.feedType = byteArrayRead x.ix 2 ∧ s.feedType ≤ FEED_SWITCHBOARD
  quoteFeedType : s.quoteFeedType = byteArrayRead x.ix 3 ∧
                    if hasQuote then s.quoteFeedType ≤ FEED_SWITCHBOARD else s.quoteFeedType = 0
  maxFeedAge    : s.maxFeedAge = byteArrayReadU64 x.ix 4 ∧ 1 ≤ s.maxFeedAge ∧
                    s.maxFeedAge ≤ MAX_ORACLE_STALENESS
  maxConfBps    : s.maxConfBps = byteArrayReadU64 x.ix 12 ∧ s.maxConfBps ≤ BPS_DEN
  fundingBps    : s.fundingBps = byteArrayReadU64 x.ix 20 ∧ s.fundingBps ≤ BPS_DEN
  feedId        : s.feedId = byteArrayReadPubkey x.ix 28
  hybrid        : byteArrayRead x.ix 92 ≤ 1
  alpha         : s.alpha = byteArrayReadU64 x.ix 93 ∧ s.alpha ≤ BPS_DEN
  maxDev        : s.maxDev = byteArrayReadU64 x.ix 101 ∧ s.maxDev ≤ BPS_DEN
  noAverage     : s.alpha = 0 → byteArrayRead x.ix 92 = 0 → s.maxDev = 0
  flags         : s.flags = (if hasQuote then FLAG_HAS_QUOTE else 0) |||
                    (if nonZero s.feedId then FLAG_PIN_FID else 0) |||
                    (if nonZero s.quoteFeedId then FLAG_PIN_QFID else 0) |||
                    (if byteArrayRead x.ix 92 != 0 then FLAG_HYBRID_AH else 0)

theorem setup_ok {auth percProg mkt feed : Fin n} {hasQuote : Bool} {quote : Query (Fin n) 109 QuotePins}
    {x : Query.Inputs (Fin n)} {s : AdapterSetup}
    (h : (adapterSetup auth percProg mkt feed hasQuote quote).eval x = .ok s) :
    ∃ q, quote.eval x = .ok q ∧ Checked x auth percProg mkt feed hasQuote s ∧
      s.quoteFeed = q.account ∧ s.quoteFeedOwner = q.owner ∧ s.quoteFeedId = q.id := by
  unfold adapterSetup at h
  obtain ⟨len, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cLen := check_inv h1
  obtain ⟨lam, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cLive := check_inv h1
  obtain ⟨same, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cNamed := check_inv h1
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
    gt_iff_lt] at cLen cLive cNamed cFt cLim cAvg
  obtain ⟨⟨⟨age1, age2⟩, conf1⟩, fund1⟩ := cLim
  obtain ⟨⟨⟨hyb1, alpha1⟩, dev1⟩, avg⟩ := cAvg
  refine { length := cLen, authority := rfl, percProg := rfl, market := rfl, feedAccount := rfl,
           feedOwner := rfl, feedAlive := cLive, named := cNamed, feedType := ⟨rfl, cFt⟩,
           quoteFeedType := ⟨rfl, ?_⟩, maxFeedAge := ⟨rfl, age1, age2⟩, maxConfBps := ⟨rfl, conf1⟩,
           fundingBps := ⟨rfl, fund1⟩, feedId := rfl, hybrid := hyb1, alpha := ⟨rfl, alpha1⟩,
           maxDev := ⟨rfl, dev1⟩, noAverage := ?_, flags := rfl }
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
theorem setup_bounded {auth percProg mkt feed : Fin n} {hasQuote : Bool} {quote : Query (Fin n) 109 QuotePins}
    (inside : ∀ x : Query.Inputs (Fin n), 109 ≤ x.ix.size → quote.bounded x) (x : Query.Inputs (Fin n))
    (long : 109 ≤ x.ix.size) (size : UInt64.ofNat (x.acct mkt).data.size = MktOff.size) :
    (adapterSetup auth percProg mkt feed hasQuote quote).bounded x := by
  unfold adapterSetup
  repeat' first
    | exact trivial
    | exact inside x long
    | apply And.intro
    | intro _ _
  all_goals first
    | exact Nat.le_trans (show _ ≤ 109 by decide) long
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

/-! ### How the program reaches the two handlers -/

theorem plain_eq : initAdapterPlain =
    CheckedDispatch.exactly 5 (Handler.entryPda plainAuthority initPlain) := by
  have body : (fun input => unroll_entry (Handler.entryPda plainAuthority initPlain (input := input))) =
      fun input => Handler.entryPda plainAuthority initPlain (input := input) :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  funext input
  unfold initAdapterPlain
  rw [body]

theorem quote_eq : initAdapterQuote =
    CheckedDispatch.exactly 6 (Handler.entryPda quoteAuthority initQuote) := by
  have body : (fun input => unroll_entry (Handler.entryPda quoteAuthority initQuote (input := input))) =
      fun input => Handler.entryPda quoteAuthority initQuote (input := input) :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  funext input
  unfold initAdapterQuote
  rw [body]

theorem routed : Attempt.Routes Adapter.dispatch 0 Adapter.init := by
  intro c ms sg ix pid st bounds same nonEmpty op
  let b := CommitCoverage.fullBundle (progId := pid) bounds
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) same (bounds.valid_input pid)
  have long : UInt64.ofNat ix.size ≥ 1 := UInt64.le_iff_toNat_le.mpr (by
    rw [show (UInt64.ofNat ix.size).toNat = ix.size from b.ixSlice_len_toNat]
    exact nonEmpty)
  have byte : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 0 := by
    have h : b.sPre.readU8 ((TxBuilderAuto.ixSlice b).ptr + 0) = byteArrayRead ix 0 :=
      TxBuilderAuto.readIxByte b 0 nonEmpty
    rw [op] at h
    exact (congrFun same _).trans h
  unfold Adapter.dispatch
  rw [CheckedDispatch.bind_ok valid.parseIxOnly_valid]
  dsimp only
  simp only [SolanaM.require, decide_eq_true long, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.pure, loadU8,
    rawLoadU8]
  rw [byte]
  rfl

/-- `Init` chooses by the second byte: whether there is a quote feed. -/
theorem init_run {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {st : SvmState} (bounds : AgaveTxBounds c ms sg ix) (same : st.mem = (serializeTx c ms sg ix pid).mem) :
    Adapter.init ACC_MEM_LO st =
      if 2 ≤ ix.size then
        CheckedDispatch.selectOp [((0 : UInt8), initAdapterPlain), (1, initAdapterQuote)]
          Err.invalidInstructionData (byteArrayRead ix 1) ACC_MEM_LO st
      else .err Err.invalidInstructionData st := by
  let b := CommitCoverage.fullBundle (progId := pid) bounds
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) same (bounds.valid_input pid)
  have size : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
  unfold Adapter.init
  rw [CheckedDispatch.bind_ok valid.parseIxOnly_valid]
  dsimp only
  by_cases long : 2 ≤ ix.size
  · have le : UInt64.ofNat ix.size ≥ 2 := UInt64.le_iff_toNat_le.mpr (by rw [size]; exact long)
    have byte : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1) = byteArrayRead ix 1 := by
      have h : b.sPre.readU8 ((TxBuilderAuto.ixSlice b).ptr + 1) = byteArrayRead ix 1 :=
        TxBuilderAuto.readIxByte b 1 long
      exact (congrFun same _).trans h
    simp only [ite_eq_left long, SolanaM.require, decide_eq_true le, ↓reduceIte, Bind.bind, SolanaM.bind,
      SolanaM.pure, loadU8, rawLoadU8]
    rw [byte]
    rfl
  · have le : ¬ UInt64.ofNat ix.size ≥ 2 := fun h => long (by
      have := UInt64.le_iff_toNat_le.mp h
      rwa [size] at this)
    simp only [ite_eq_right long, SolanaM.require, decide_eq_false le, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, SolanaM.bind, SolanaM.fail]

end Percolator.Oracles.Proofs.AdapterInit
