import Percolator.Core.Audit.InitPortfolio
import Percolator.Core.Proofs.OpOutcomeBridge
import Percolator.Verify.AbstractSimpleSpecs
import Percolator.Verify.TypedChainComposition

/-! Proofs of the promises in `Audit/InitPortfolio.lean`. -/
namespace Percolator.Core.Proofs.InitPortfolio
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.DslPubkeyQuery
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit Percolator.Core.Audit.InitPortfolio
open Percolator.Audit

/-- Byte `j` of the record after the words `fs`, if every word that covers `j` puts `w` there. -/
theorem words_byte {k : Pubkey} {j : Nat} {w : UInt8} : ∀ (fs : Contract.Words) (db : AccountDb),
    j < (db k).data.size →
    (∃ f ∈ fs, f.1.toNat ≤ j ∧ j < f.1.toNat + 8) →
    (∀ f ∈ fs, f.1.toNat ≤ j → j < f.1.toNat + 8 → (u64ToLeBytes f.2)[j - f.1.toNat]? = some w) →
    byteArrayRead ((Contract.words k fs).apply db k).data j = w
  | [], _, _, ⟨_, h, _⟩, _ => nomatch h
  | f :: rest, db, hj, hc, hw => by
    have hsz : ((Contract.store k f.1.toNat (u64ToLeBytes f.2)).apply db k).data.size = (db k).data.size :=
      (Contract.metadata _ db k).2.2.2
    change byteArrayRead ((Contract.words k rest).apply
      ((Contract.store k f.1.toNat (u64ToLeBytes f.2)).apply db) k).data j = w
    by_cases hr : ∃ g ∈ rest, g.1.toNat ≤ j ∧ j < g.1.toNat + 8
    · exact words_byte rest _ (hsz.symm ▸ hj) hr fun g hg => hw g (List.mem_cons_of_mem _ hg)
    · have hNo : ∀ gs : Contract.Words, (¬ ∃ g ∈ gs, g.1.toNat ≤ j ∧ j < g.1.toNat + 8) →
          ¬ (Contract.words k gs).Writes k j := by
        intro gs
        induction gs with
        | nil => exact fun _ h => h
        | cons g gs ih =>
          intro hn h
          rcases h with h | h
          · exact hn ⟨g, List.mem_cons_self, h.2⟩
          · exact ih (fun ⟨x, hx, hb⟩ => hn ⟨x, List.mem_cons_of_mem _ hx, hb⟩) h
      rw [Contract.frame (hNo rest hr)]
      obtain ⟨g, hg, hlo, hhi⟩ := hc
      rcases List.mem_cons.mp hg with rfl | hg
      · have hv := hw g List.mem_cons_self hlo hhi
        simp only [Contract.apply, ite_true]
        rw [patch_byte hj, ite_eq_left hlo, hv]
        rfl
      · exact absurd ⟨g, hg, hlo, hhi⟩ hr

theorem zeroWordList_cover {j : Nat} : ∀ (n : Nat) (off : UInt64), off.toNat + 8 * n < 2 ^ 64 →
    off.toNat ≤ j → j < off.toNat + 8 * n →
    ∃ f ∈ zeroWordList n off, f.1.toNat ≤ j ∧ j < f.1.toNat + 8
  | 0, _, _, h1, h2 => by omega
  | n + 1, off, hn, h1, h2 => by
    by_cases h : j < off.toNat + 8
    · exact ⟨_, List.mem_cons_self, h1, h⟩
    · have h8 : (off + 8).toNat = off.toNat + 8 := by
        rw [UInt64.toNat_add]
        exact Nat.mod_eq_of_lt (show off.toNat + 8 < 2 ^ 64 by omega)
      obtain ⟨f, hf, hb⟩ := zeroWordList_cover (j := j) n (off + 8) (by omega) (by omega) (by omega)
      exact ⟨f, List.mem_cons_of_mem _ hf, hb⟩

theorem zeroWordList_val : ∀ (n : Nat) (off : UInt64), ∀ f ∈ zeroWordList n off, f.2 = 0
  | 0, _, _, h => nomatch h
  | n + 1, off, f, h => by
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact zeroWordList_val n _ f h

theorem zero_byte {i : Nat} (h : i < 8) : (u64ToLeBytes 0)[i]? = some 0 := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals first | rfl | omega

theorem lookup_some {c : Chain} {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty
  rw [h]

variable (d : Call)

theorem setup_of (hd : ¬ DupViolates (distinct 3) d.metas) :
    PrefixWithDup 3 (distinct 3) d.c d.metas d.sg d.ix d.pid :=
  .ofStrict ⟨d.fits, Classical.byContradiction fun h =>
    hd (dupViolates_iff_aliased_distinct.mpr ⟨by simp [Call.metas], h⟩)⟩ (by simp [Call.metas])

theorem setup_ok (h : d.ok) : PrefixWithDup 3 (distinct 3) d.c d.metas d.sg d.ix d.pid :=
  setup_of d fun hd => Bool.false_ne_true ((initPortfolio_opOutcome.2.1 _ _ _ _ _ d.fits d.isInit.1
    d.isInit.2 (by simp) hd).1.symm.trans h)

def tx (S : PrefixWithDup 3 (distinct 3) d.c d.metas d.sg d.ix d.pid) :
    OpTx 3 IxOp.initPortfolio (distinct 3) (fun m => 3 ≤ m) :=
  ⟨d.c, d.pid, d.metas, d.sg, d.ix, S.lenLe, S, d.isInit.1, d.isInit.2⟩

/-- The words that the handler writes. -/
def written : Contract.Words := zeroWordList (PflOff.size.toNat / 8) 0 ++
  (Writes.nil |> putPubkey PortfolioHeader.ownerOff d.owner.key
    |> putPubkey PortfolioHeader.dexOff d.dex.key
    |>.put PortfolioHeader.magicOff MAGIC_PORTFOLIO.toUInt64).words

theorem eval_iff (S : PrefixWithDup 3 (distinct 3) d.c d.metas d.sg d.ix d.pid) (fs : Contract.Words)
    (ev : DeclEvent) : initPortfolioHandler.toUpdateEv.eval (tx d S).inputs 0 = .ok (fs, ev) ↔
      (∀ p ∈ initPortfolioHandler.specs, p.2.Sat (tx d S).inputs p.1) ∧
      UInt64.ofNat (d.c.acctOrEmpty d.dex.key).data.size = Dex.size ∧
      UInt64.ofNat (d.c.acctOrEmpty d.pfl.key).data.size = PflOff.size ∧ written d = fs ∧ none = ev := by
  have hr : ∀ a, initPortfolioHandler.read.eval (tx d S).inputs = .ok a ↔
      UInt64.ofNat (d.c.acctOrEmpty d.dex.key).data.size = Dex.size ∧
      UInt64.ofNat (d.c.acctOrEmpty d.pfl.key).data.size = PflOff.size ∧ (d.dex.key, d.owner.key) = a := by
    intro a
    change (if (UInt64.ofNat (d.c.acctOrEmpty d.dex.key).data.size == Dex.size) = true then _ else _ :
      Except UInt64 Unit).bind _ = _ ↔ _
    by_cases h0 : UInt64.ofNat (d.c.acctOrEmpty d.dex.key).data.size = Dex.size
    · by_cases h1 : UInt64.ofNat (d.c.acctOrEmpty d.pfl.key).data.size = PflOff.size
      · rw [ite_eq_left (beq_iff_eq.mpr h0)]
        change (if (UInt64.ofNat (d.c.acctOrEmpty d.pfl.key).data.size == PflOff.size) = true then _ else _ :
          Except UInt64 Unit).bind _ = _ ↔ _
        rw [ite_eq_left (beq_iff_eq.mpr h1)]
        exact ⟨fun h => ⟨h0, h1, Except.ok.inj h⟩, fun h => congrArg Except.ok h.2.2⟩
      · rw [ite_eq_left (beq_iff_eq.mpr h0)]
        change (if (UInt64.ofNat (d.c.acctOrEmpty d.pfl.key).data.size == PflOff.size) = true then _ else _ :
          Except UInt64 Unit).bind _ = _ ↔ _
        rw [ite_eq_right (fun h => h1 (beq_iff_eq.mp h))]
        exact ⟨fun h => (nomatch h), fun h => absurd h.2.1 h1⟩
    · rw [ite_eq_right (fun h => h0 (beq_iff_eq.mp h))]
      exact ⟨fun h => (nomatch h), fun h => absurd h.1 h0⟩
  rw [UpdateEv.eval_ok_iff]
  constructor
  · rintro ⟨_, a, ha, b, hb, hfs, hev⟩
    obtain ⟨sat, _, hread⟩ := (VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ _ _).mp ha
    obtain ⟨h0, h1, rfl⟩ := (hr a).mp hread
    cases hb
    exact ⟨sat, h0, h1, hfs, hev⟩
  · rintro ⟨sat, h0, h1, hfs, hev⟩
    exact ⟨d.isInit.1, _, (VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ _ _).mpr
      ⟨sat, fun p hp => (nomatch hp), (hr _).mpr ⟨h0, h1, rfl⟩⟩, _, rfl, hfs, hev⟩

theorem ok_iff (S : PrefixWithDup 3 (distinct 3) d.c d.metas d.sg d.ix d.pid) :
    d.ok ↔ ∃ fs ev, initPortfolioHandler.toUpdateEv.eval (tx d S).inputs 0 = .ok (fs, ev) :=
  (initPortfolio_opOutcome.passes_iff (tx d S)).trans
    (Percolator.Verify.WindDown.updateEv_enabled initPortfolio_safe _ 0)

/-- What a success tells about the accounts before the call. -/
theorem checked (h : d.ok) : (∀ p ∈ initPortfolioHandler.specs, p.2.Sat (tx d (setup_ok d h)).inputs p.1) ∧
    UInt64.ofNat (d.c.acctOrEmpty d.dex.key).data.size = Dex.size ∧
    UInt64.ofNat (d.c.acctOrEmpty d.pfl.key).data.size = PflOff.size := by
  obtain ⟨fs, ev, hEv⟩ := (ok_iff d (setup_ok d h)).mp h
  obtain ⟨sat, h0, h1, _⟩ := (eval_iff d _ fs ev).mp hEv
  exact ⟨sat, h0, h1⟩

theorem dex_size (z : UInt64.ofNat (d.c.acctOrEmpty d.dex.key).data.size = Dex.size) :
    (d.c.acctOrEmpty d.dex.key).data.size = Dex.size.toNat := by
  have small := d.fits.2.1 d.dex List.mem_cons_self
  rw [← z, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) small)]

theorem after_eq (h : d.ok) :
    d.after.accts = (Contract.words d.pfl.key (written d)).commit ⟨d.pid, d.metas, d.sg⟩ d.c := by
  have hEff := initPortfolio_opOutcome.exact_effect (tx d (setup_ok d h)) h
  obtain ⟨fs, ev, hEv⟩ := (ok_iff d (setup_ok d h)).mp h
  obtain ⟨_, _, _, rfl, _⟩ := (eval_iff d _ fs ev).mp hEv
  refine hEff.trans ?_
  change (Query.Update.contract d.pfl.key (match initPortfolioHandler.toUpdateEv.eval
    (tx d (setup_ok d h)).inputs 0 with | .error e => .error e | .ok (fs, _) => .ok fs)).commit _ _ = _
  rw [hEv]
  rfl

theorem writable (h : d.ok) : metaIsWritable d.metas d.pfl.key = true :=
  ((checked d h).1 (1, freshPflSpec) (by simp [initPortfolioHandler])).writable rfl

theorem words_lamports (k : Pubkey) (db : AccountDb) (x : Pubkey) :
    ∀ fs : Contract.Words, ((Contract.words k fs).apply db x).lamports = (db x).lamports := by
  intro fs
  induction fs generalizing db with
  | nil => rfl
  | cons f fs ih =>
    refine (ih ((Contract.store k f.1.toNat (u64ToLeBytes f.2)).apply db)).trans ?_
    simp only [Contract.apply]
    split
    · rfl
    · rfl

theorem funded_of_live (h : d.ok) (live : Live d.c d.metas) : d.funded := by
  have hs := (checked d h).2.2
  unfold Call.funded
  unfold Chain.acctOrEmpty at hs ⊢
  cases hc : d.c.accts d.pfl.key with
  | none =>
    rw [hc] at hs
    change UInt64.ofNat ByteArray.empty.size = PflOff.size at hs
    exact absurd hs (by decide)
  | some a => exact live _ (writable d h) a hc

theorem live_account (hf : d.funded) (a : ChainAcct) (has : d.c.accts d.pfl.key = some a) :
    a.lamports ≠ 0 := by
  have l := hf
  unfold Call.funded at l
  unfold Chain.acctOrEmpty at l
  rw [has] at l
  exact l

theorem after_pfl (h : d.ok) (hf : d.funded) : d.after.acctOrEmpty d.pfl.key =
    (Contract.words d.pfl.key (written d)).apply d.c.acctOrEmpty d.pfl.key := by
  have hl := words_lamports d.pfl.key d.c.acctOrEmpty d.pfl.key (written d)
  have hne : ((Contract.words d.pfl.key (written d)).apply d.c.acctOrEmpty d.pfl.key).lamports ≠ 0 := by
    rw [hl]
    exact hf
  refine lookup_some ?_
  rw [after_eq d h]
  simp only [Contract.commit, writable d h, ite_true, beq_iff_eq]
  exact ite_eq_right hne

theorem effect (h : d.ok) (hf : d.funded) : (d.after.acctOrEmpty d.pfl.key).owner = d.pid ∧
    (d.after.acctOrEmpty d.pfl.key).data.size = 976 ∧
    portfolioRec d.after d.pfl.key = { Percolator.Verify.AbstractSimpleSpecs.zeroHeader with
      magic := MAGIC_PORTFOLIO, dex := d.dex.key, owner := d.owner.key } := by
  have hOk : coreOk d.c d.pid d.metas d.sg d.ix = true := h
  cases hD : Percolator.Core.dispatch ACC_MEM_LO (serializeTx d.c d.metas d.sg d.ix d.pid) with
  | err _ _ =>
    unfold coreOk at hOk
    rw [hD] at hOk
    exact absurd hOk Bool.false_ne_true
  | ok u t =>
    obtain ⟨o, hCode, hHand⟩ := Percolator.Verify.TypedChainComposition.routeOK d.fits
      (hCpi := defaultCpiHandler) hD
    have ho : o = .initPortfolio := by
      have hC : o.code = IxOp.initPortfolio := hCode.symm.trans d.isInit.2
      cases o
      all_goals first | rfl | exact absurd hC (by decide)
    subst ho
    obtain ⟨⟨b, _, ⟨a, ha, own, hsz, hdr, _⟩, _⟩, _⟩ :=
      Percolator.Verify.AbstractSimpleSpecs.initPortfolio_record d.fits
        (fun _ _ a has => live_account d hf a has) hHand
    have hRun : d.after = commitTx d.c d.metas d.sg t := by
      unfold Call.after runCore executeChainTxn
      change (match Percolator.Core.dispatch ACC_MEM_LO (serializeTx d.c d.metas d.sg d.ix d.pid) with
        | .ok () sPost => commitTx d.c d.metas d.sg sPost
        | .err _ _ => d.c) = _
      rw [hD]
    have hAcc : d.after.acctOrEmpty d.pfl.key = a := by
      refine lookup_some ?_
      rw [hRun]
      exact ha
    unfold portfolioRec
    rw [hAcc]
    exact ⟨own, hsz, hdr⟩

theorem written_words : written d = zeroWordList 122 0 ++
    [(0, MAGIC_PORTFOLIO.toUInt64),
     (PortfolioHeader.dexOff, d.dex.key.w0), (PortfolioHeader.dexOff + 8, d.dex.key.w1),
     (PortfolioHeader.dexOff + 16, d.dex.key.w2), (PortfolioHeader.dexOff + 24, d.dex.key.w3),
     (PortfolioHeader.ownerOff, d.owner.key.w0), (PortfolioHeader.ownerOff + 8, d.owner.key.w1),
     (PortfolioHeader.ownerOff + 16, d.owner.key.w2), (PortfolioHeader.ownerOff + 24, d.owner.key.w3)] := rfl

/-- Every byte outside the three named fields is zero. -/
theorem zero_bytes (h : d.ok) (hf : d.funded) (b : Nat) (hb : b < 976)
    (out : (4 ≤ b ∧ b < 24) ∨ 88 ≤ b) : byteArrayRead (d.after.acctOrEmpty d.pfl.key).data b = 0 := by
  have hsz : (d.c.acctOrEmpty d.pfl.key).data.size = 976 := by
    have hs := (effect d h hf).2.1
    rw [after_pfl d h hf, (Contract.metadata _ _ _).2.2.2] at hs
    exact hs
  rw [after_pfl d h hf, written_words]
  refine words_byte _ _ (hsz.symm ▸ hb) ?_ ?_
  · obtain ⟨f, hm, hc⟩ := zeroWordList_cover (j := b) 122 0 (by decide) (Nat.zero_le _) (by
      change b < 0 + 8 * 122
      omega)
    exact ⟨f, List.mem_append_left _ hm, hc⟩
  · intro f hm hlo hhi
    rcases List.mem_append.mp hm with hm | hm
    · rw [zeroWordList_val _ _ f hm]
      exact zero_byte (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hhi : b < 0 + 8 := hhi
        have hb4 : b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by omega
        rcases hb4 with rfl | rfl | rfl | rfl
        all_goals rfl
      · have h1 : 24 ≤ b := hlo
        have h2 : b < 24 + 8 := hhi
        omega
      · have h1 : 32 ≤ b := hlo
        have h2 : b < 32 + 8 := hhi
        omega
      · have h1 : 40 ≤ b := hlo
        have h2 : b < 40 + 8 := hhi
        omega
      · have h1 : 48 ≤ b := hlo
        have h2 : b < 48 + 8 := hhi
        omega
      · have h1 : 56 ≤ b := hlo
        have h2 : b < 56 + 8 := hhi
        omega
      · have h1 : 64 ≤ b := hlo
        have h2 : b < 64 + 8 := hhi
        omega
      · have h1 : 72 ≤ b := hlo
        have h2 : b < 72 + 8 := hhi
        omega
      · have h1 : 80 ≤ b := hlo
        have h2 : b < 80 + 8 := hhi
        omega

/-! ### The promises -/

theorem neverOverwrites : NeverOverwrites := fun d h =>
  ((checked d h).1 (1, freshPflSpec) (by simp [initPortfolioHandler])).tag _ _ rfl

theorem exactlyAnEmptyPortfolio : ExactlyAnEmptyPortfolio := by
  intro d h hf
  obtain ⟨own, size, hdr⟩ := effect d h hf
  refine ⟨⟨own, size, by rw [hdr], by rw [hdr]⟩, hdr, fun b out => ?_⟩
  by_cases hb : b < 976
  · exact zero_bytes d h hf b hb out
  · unfold byteArrayRead
    exact dite_eq_right (size.symm ▸ hb)

theorem ownerSigned : OwnerSigned := fun d h =>
  decide_eq_true_eq.mp (((checked d h).1 (2, signerSpec) (by simp [initPortfolioHandler])).signer rfl)

theorem genuineDex : GenuineDex := fun d h =>
  have s := (checked d h).1 (0, simpleDexSpec false) (by simp [initPortfolioHandler])
  have z : (UInt64.ofNat (d.c.acctOrEmpty d.dex.key).data.size) = Dex.size := (checked d h).2.1
  ⟨s.owner, dex_size d z, s.tag _ _ rfl⟩

theorem nothingElseChanges : NothingElseChanges := by
  intro d h
  refine ⟨fun k hk => ?_, ?_⟩
  · have other : (Contract.words d.pfl.key (written d)).apply d.c.acctOrEmpty k = d.c.acctOrEmpty k :=
      Query.Update2.words_other d.pfl.key k (written d) _ hk
    rw [after_eq d h]
    unfold Contract.commit
    cases w : metaIsWritable d.metas k with
    | false => simp
    | true =>
      dsimp only
      rw [other]
      cases hc : d.c.accts k with
      | none => simp [Chain.acctOrEmpty, hc]
      | some a =>
        by_cases hl : a.lamports = 0
        · exact .inr (by simp [Chain.acctOrEmpty, hc, hl])
        · exact .inl (by simp [Chain.acctOrEmpty, hc, hl])
  · by_cases hf : (d.c.acctOrEmpty d.pfl.key).lamports = 0
    · have hl := words_lamports d.pfl.key d.c.acctOrEmpty d.pfl.key (written d)
      have gone : d.after.accts d.pfl.key = none := by
        rw [after_eq d h]
        simp only [Contract.commit, writable d h, ite_true, beq_iff_eq]
        exact ite_eq_left (hl.trans hf)
      rw [hf]
      simp [Chain.acctOrEmpty, gone]
    · rw [after_pfl d h hf]
      exact words_lamports ..

theorem refusalChangesNothing : RefusalChangesNothing := by
  intro d h
  have hOk : coreOk d.c d.pid d.metas d.sg d.ix = false := Bool.eq_false_iff.mpr h
  unfold Call.after runCore executeChainTxn
  change (match Percolator.Core.dispatch ACC_MEM_LO (serializeTx d.c d.metas d.sg d.ix d.pid) with
    | .ok () sPost => commitTx d.c d.metas d.sg sPost
    | .err _ _ => d.c).accts = _
  cases hD : Percolator.Core.dispatch ACC_MEM_LO (serializeTx d.c d.metas d.sg d.ix d.pid) with
  | err _ _ => rfl
  | ok u t =>
    unfold coreOk at hOk
    rw [hD] at hOk
    exact absurd hOk.symm Bool.false_ne_true

theorem initWorks : InitWorks := by
  intro d ⟨dexOwn, dexSize, dexMagic⟩ pflOwn pflSize fresh wr signed ne0 ne1
  have ne2 : d.dex.key ≠ d.pfl.key := by
    intro e
    have m0 : (dexRec d.c d.dex.key).magic = 0 := by
      unfold dexRec
      rw [e]
      exact fresh
    exact absurd (dexMagic.symm.trans m0) (by decide)
  have S : PrefixWithDup 3 (distinct 3) d.c d.metas d.sg d.ix d.pid := .ofStrict ⟨d.fits, by
    simp [Call.metas, ne2, Ne.symm ne0, Ne.symm ne1]⟩ (by simp [Call.metas])
  have h0 : UInt64.ofNat (d.c.acctOrEmpty d.dex.key).data.size = Dex.size := by
    rw [dexSize]
    rfl
  have h1 : UInt64.ofNat (d.c.acctOrEmpty d.pfl.key).data.size = PflOff.size := by
    rw [pflSize]
    rfl
  refine (ok_iff d S).mpr ⟨_, _, (eval_iff d S _ _).mpr ⟨?_, h0, h1, rfl, rfl⟩⟩
  intro p hp
  simp only [initPortfolioHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨fun h => (nomatch h), fun h => (nomatch h), dexOwn, fun _ => UInt64.le_of_eq h0.symm,
      fun _ _ h => (nomatch h), fun _ _ h => by
        cases h
        exact dexMagic⟩
  · exact ⟨fun _ => wr, fun h => (nomatch h), pflOwn, fun _ => UInt64.le_of_eq h1.symm,
      fun _ _ h => (nomatch h), fun _ _ h => by
        cases h
        exact fresh⟩
  · exact ⟨fun h => (nomatch h), fun _ => decide_eq_true signed, trivial, fun h => absurd h (by decide),
      fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

end Percolator.Core.Proofs.InitPortfolio

namespace Percolator.Core.Proofs
open LeanSVM LeanSVM.Verify Percolator.Core.Audit

theorem initPortfolioPromises_proved : InitPortfolioPromises :=
  ⟨InitPortfolio.neverOverwrites, InitPortfolio.exactlyAnEmptyPortfolio, InitPortfolio.ownerSigned,
    InitPortfolio.genuineDex, InitPortfolio.nothingElseChanges, InitPortfolio.refusalChangesNothing,
    InitPortfolio.initWorks⟩

theorem initPortfolioPromisesNV_proved : InitPortfolioPromisesNV := by
  obtain ⟨c, pid, dex, pfl, owner, _, _, S, live, pos, tag, _, _, ok, _, _, _, _, _, S'⟩ := initPortfolio_example
  let signed : InitPortfolio.Call := ⟨c, pid, [owner], initPortfolioIx, _, _, _, [], S.bounds, pos, tag⟩
  refine ⟨signed, ⟨c, pid, [], initPortfolioIx, _, _, _, [], S'.bounds, pos, tag⟩,
    InitPortfolio.funded_of_live signed ok live, rfl, ok, rfl, rfl, rfl, rfl, rfl, fun h => ?_⟩
  exact absurd (InitPortfolio.ownerSigned _ h) List.not_mem_nil

end Percolator.Core.Proofs
