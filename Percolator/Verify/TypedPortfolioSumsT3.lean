import Percolator.Verify.TypedChainSums
import Percolator.Verify.TypedTradeWire3

macro "#audit_namespace " ns:str : command =>
  `(command| #eval show Lean.Elab.Command.CommandElabM Unit from Lean.Elab.Command.liftTermElabM do
    LeanSVM.Verify.Hygiene.auditNamespace $ns:str)

namespace Percolator.Verify.TypedPortfolioSumsT3

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.Hygiene
open TypedChainComposition TypedChainSums TypedChainSums.Transport TypedTradeWire3

private theorem with_key {p d key : Pubkey} {db : AccountDb}
    (h : PortfolioSums p db d) :
    ∃ keys : List Pubkey, keys.Nodup ∧ key ∈ keys ∧
      (∀ k a, PortfolioAt p d db k a → k ∈ keys) ∧
      sumListMap (portfolioCreditAt p d db) keys = (dexOf (db.acctOrEmpty d)).totalCapital.toNat := by
  classical
  obtain ⟨keys, nd, cover, hs⟩ := h
  by_cases mem : key ∈ keys
  · exact ⟨keys, nd, mem, cover, hs⟩
  · have zero : portfolioCreditAt p d db key = 0 := by
      unfold portfolioCreditAt accountCreditAt
      cases ha : db.accts key with
      | none => rfl
      | some a =>
        have no : ¬ (IsPflAcct p a ∧ (pflOf a).dex = d) :=
          fun live => mem (cover key a ⟨ha, live⟩)
        simp [no]
    exact ⟨key :: keys, List.nodup_cons.mpr ⟨mem, nd⟩, by simp,
      fun k a live => List.mem_cons_of_mem _ (cover k a live), by simp [sumListMap, zero, hs]⟩

/-- Two distinct changed credits, without natural-number subtraction. -/
theorem of_two_update {p d k1 k2 : Pubkey} {db post : AccountDb}
    (h : PortfolioSums p db d) (ne : k1 ≠ k2)
    (cover : ∀ k a, PortfolioAt p d post k a →
      k = k1 ∨ k = k2 ∨ ∃ old, PortfolioAt p d db k old)
    (other : ∀ k, k ≠ k1 → k ≠ k2 → portfolioCreditAt p d post k = portfolioCreditAt p d db k)
    (delta : (dexOf (post.acctOrEmpty d)).totalCapital.toNat +
        portfolioCreditAt p d db k1 + portfolioCreditAt p d db k2 =
      (dexOf (db.acctOrEmpty d)).totalCapital.toNat +
        portfolioCreditAt p d post k1 + portfolioCreditAt p d post k2) : PortfolioSums p post d := by
  classical
  obtain ⟨ks, nd, m1, hc, hs⟩ := with_key (key := k1) h
  obtain ⟨keys, nd, m1, m2, hc, hs⟩ :
      ∃ keys : List Pubkey, keys.Nodup ∧ k1 ∈ keys ∧ k2 ∈ keys ∧
        (∀ k a, PortfolioAt p d db k a → k ∈ keys) ∧
        sumListMap (portfolioCreditAt p d db) keys =
          (dexOf (db.acctOrEmpty d)).totalCapital.toNat := by
    by_cases m2 : k2 ∈ ks
    · exact ⟨ks, nd, m1, m2, hc, hs⟩
    · have zero : portfolioCreditAt p d db k2 = 0 := by
        unfold portfolioCreditAt accountCreditAt
        cases ha : db.accts k2 with
        | none => rfl
        | some a =>
          have no : ¬ (IsPflAcct p a ∧ (pflOf a).dex = d) :=
            fun live => m2 (hc k2 a ⟨ha, live⟩)
          simp [no]
      exact ⟨k2 :: ks, List.nodup_cons.mpr ⟨m2, nd⟩, List.mem_cons_of_mem _ m1, by simp,
        fun k a live => List.mem_cons_of_mem _ (hc k a live), by simp [sumListMap, zero, hs]⟩
  let f := portfolioCreditAt p d db
  let g := portfolioCreditAt p d post
  let mid := fun k => if k = k1 then g k1 else f k
  have first := sumListMap_update_nodup f keys k1 (g k1) nd m1
  have second := sumListMap_update_nodup mid keys k2 (g k2) nd m2
  have mid2 : mid k2 = f k2 := by simp [mid, ne.symm]
  have eq := sumListMap_congr g (fun k => if k = k2 then g k2 else mid k) keys fun k _ => by
    by_cases e2 : k = k2
    · simp [e2]
    · by_cases e1 : k = k1
      · simp [e1, ne, mid]
      · simp [e1, e2, mid, g, f, other k e1 e2]
  refine ⟨keys, nd, fun k a live => ?_, ?_⟩
  · rcases cover k a live with e1 | e2 | ⟨old, hl⟩
    · exact e1 ▸ m1
    · exact e2 ▸ m2
    · exact hc k old hl
  · change sumListMap g keys = _
    change sumListMap mid keys + f k1 = sumListMap f keys + g k1 at first
    rw [mid2] at second
    change sumListMap f keys = _ at hs
    change _ + f k1 + f k2 = _ + g k1 + g k2 at delta
    omega

/-- Count an aliased pair of portfolio keys only once. -/
noncomputable def pairCredit (p d : Pubkey) (db : AccountDb) (taker lp : Pubkey) : Nat :=
  portfolioCreditAt p d db taker + if taker = lp then 0 else portfolioCreditAt p d db lp

/-- The exact credit delta for one trade or an entire batch. -/
def CreditDelta (p d taker lp : Pubkey) (db post : AccountDb) : Prop :=
  pairCredit p d post taker lp + (dexOf (db.acctOrEmpty d)).totalCapital.toNat =
    pairCredit p d db taker lp + (dexOf (post.acctOrEmpty d)).totalCapital.toNat

theorem CreditDelta.trans {p d taker lp : Pubkey} {a b c : AccountDb}
    (ab : CreditDelta p d taker lp a b) (bc : CreditDelta p d taker lp b c) :
    CreditDelta p d taker lp a c := by
  unfold CreditDelta at *
  omega

/-- Transport a checked pair balance across an account frame, including equal keys. -/
theorem of_pair_delta {p d taker lp : Pubkey} {db post : AccountDb}
    (h : PortfolioSums p db d)
    (other : ∀ k, k ≠ taker → k ≠ lp → KeyPres p d db post k)
    (delta : CreditDelta p d taker lp db post) : PortfolioSums p post d := by
  classical
  unfold CreditDelta pairCredit at delta
  by_cases eq : taker = lp
  · subst lp
    simp only [ite_true, Nat.add_zero] at delta
    apply h.of_single_update (key := taker)
    · intro k a live
      by_cases he : k = taker
      · exact Or.inl he
      · exact Or.inr ((other k he he).2 a live)
    · exact fun k ne => (other k ne ne).1
    · omega
  · simp only [eq, ite_false] at delta
    apply of_two_update h eq
    · intro k a live
      by_cases ht : k = taker
      · exact Or.inl ht
      · by_cases hl : k = lp
        · exact Or.inr (Or.inl hl)
        · exact Or.inr (Or.inr ((other k ht hl).2 a live))
    · exact fun k ht hl => (other k ht hl).1
    · omega

/-- Structural preservation plus the numerical invariant needed for trade composition. -/
def PflCreditPres (d p : Ptr) (s t : SvmState) : Prop :=
  PflPres s t p ∧
    (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat +
        (Dex.read s d).totalCapital.toNat =
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat +
        (Dex.read t d).totalCapital.toNat

theorem PflCreditPres.trans {d p : Ptr} {s t u : SvmState}
    (st : PflCreditPres d p s t) (tu : PflCreditPres d p t u) : PflCreditPres d p s u := by
  refine ⟨st.1.trans tu.1, ?_⟩
  have a := st.2
  have b := tu.2
  omega

open Percolator.Core.Kernels Percolator.Core.Kernels.Specs

/-- Margin synchronization moves capital into or out of locked margin with no credit loss. -/
theorem syncLegMargins_credit {d m p i cur : Ptr} {s t : SvmState}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : syncLegMargins m p i cur s = .ok () t) :
    (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat =
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat := by
  obtain ⟨_, _, _, _, ctx, lock, _⟩ :=
    syncLegMargins_spec pf hi cur s t rfl rfl rfl rfl room run
  rw [ctx.rh]
  exact lock.1

/-- Settlement retains both the structural portfolio invariant and its exact credit equation. -/
theorem settleAndRefreshLeg_credit_pres {d m p i cur ret : Ptr} {s t : SvmState}
    (pf : PFrame d m p) (hi : i.toNat < 8)
    (active : (Leg.read s (legPtrAt p i)).active ≠ 0) (room : StackRoom s 56)
    (run : settleAndRefreshLeg d m p i cur false s = .ok ret t) : PflCreditPres d p s t :=
  ⟨(settleAndRefreshLeg_pres pf hi cur active room run).2.2.1,
    settleAndRefreshLeg_credit pf hi room run⟩

/-- Every key other than the two traded portfolios keeps its portfolio credit, for any DEX key. -/
theorem trade_keyPres {c metas signers ix pid n} {sPost : SvmState}
    {b : TxSlotBundle c metas signers ix pid n} {d l r : Fin n}
    (e : TradeCreditEvidence b sPost d l r) (dexKey : Pubkey) (key : Pubkey)
    (nl : key ≠ b.key l) (nr : key ≠ b.key r) :
    KeyPres pid dexKey c (commitTx c metas signers sPost) key := by
  have no_new (a : ChainAcct) (lookup : (commitTx c metas signers sPost).accts key = some a)
      (live : IsPflAcct pid a) : ∃ old, c.accts key = some old ∧ IsPflAcct pid old := by
    rcases e.backward key a lookup live with eq | eq | old
    · exact (nl eq).elim
    · exact (nr eq).elim
    · exact old
  cases ha : c.accts key with
  | none =>
    apply nonlive_key
    · intro a lookup
      exact nomatch ha.symm.trans lookup
    · intro a lookup live
      obtain ⟨old, lookup, _⟩ := no_new a lookup live
      exact nomatch ha.symm.trans lookup
  | some a =>
    by_cases live : IsPflAcct pid a
    · have clean : ¬ (key = b.key l ∨ key = b.key r ∨
          ∃ old, c.accts key = some old ∧ ¬ IsPflAcct pid old) := by
        rintro (eq | eq | ⟨old, lookup, no⟩)
        · exact nl eq
        · exact nr eq
        · obtain rfl := Option.some.inj (ha.symm.trans lookup)
          exact no live
      obtain ⟨post, lookup, owner, data, _⟩ := e.frame.present key a clean ha
      apply pair ha lookup
      · simp only [IsPflAcct, pflOf, owner, data]
      · simp only [portfolioCredit, pflOf, data]
    · apply nonlive_key
      · intro old lookup h
        obtain rfl := Option.some.inj (ha.symm.trans lookup)
        exact live h
      · intro post lookup h
        obtain ⟨old, lookup, oldLive⟩ := no_new post lookup h
        obtain rfl := Option.some.inj (ha.symm.trans lookup)
        exact live oldLive

/-- Commit the checked trade credit equation and its account frame. -/
theorem of_trade_evidence {c metas signers ix pid n} {sPost : SvmState}
    {b : TxSlotBundle c metas signers ix pid n} {d l r : Fin n}
    (e : TradeCreditEvidence b sPost d l r) (sums : PortfolioSums pid c (b.key d)) :
    PortfolioSums pid (commitTx c metas signers sPost) (b.key d) := by
  obtain ⟨da, hd, _, _, rd⟩ := e.dex.commit_read (svm_codec Dex) (by decide) e.dexHeader
  obtain ⟨la, hl, ol, sl, rl⟩ :=
    e.left.commit_read (svm_codec PortfolioHeader) (by decide) e.leftHeader
  obtain ⟨ra, hr, or_, sr, rr⟩ :=
    e.right.commit_read (svm_codec PortfolioHeader) (by decide) e.rightHeader
  change dexOf da = Dex.read sPost (b.dataPtr d.val) at rd
  change pflOf la = PortfolioHeader.read sPost (b.dataPtr l.val) at rl
  change pflOf ra = PortfolioHeader.read sPost (b.dataPtr r.val) at rr
  have pd := TxBuilderAuto.readStruct b e.dex.nd (svm_codec Dex) e.dex.fits
  have pl := TxBuilderAuto.readStruct b e.left.nd (svm_codec PortfolioHeader)
    (Nat.le_trans (show PortfolioHeader.size.toNat ≤ PflOff.size.toNat by decide) e.left.fits)
  have pr := TxBuilderAuto.readStruct b e.right.nd (svm_codec PortfolioHeader)
    (Nat.le_trans (show PortfolioHeader.size.toNat ≤ PflOff.size.toNat by decide) e.right.fits)
  change Dex.read b.sPre (b.dataPtr d.val) = dexOf (b.acct d) at pd
  change PortfolioHeader.read b.sPre (b.dataPtr l.val) = pflOf (b.acct l) at pl
  change PortfolioHeader.read b.sPre (b.dataPtr r.val) = pflOf (b.acct r) at pr
  have liveL : IsPflAcct pid (b.acct l) := e.left.is
  have liveR : IsPflAcct pid (b.acct r) := e.right.is
  have newL : IsPflAcct pid la := ⟨ol.trans e.left.is.1, sl.trans e.left.is.2.1,
    (congrArg PortfolioHeader.magic rl).trans
      (e.leftPres.1.trans ((congrArg PortfolioHeader.magic pl).trans e.left.is.2.2))⟩
  have newR : IsPflAcct pid ra := ⟨or_.trans e.right.is.1, sr.trans e.right.is.2.1,
    (congrArg PortfolioHeader.magic rr).trans
      (e.rightPres.1.trans ((congrArg PortfolioHeader.magic pr).trans e.right.is.2.2))⟩
  have dexL := (congrArg PortfolioHeader.dex pl).symm.trans e.leftDex
  have dexR := (congrArg PortfolioHeader.dex pr).symm.trans e.rightDex
  have postL := (congrArg PortfolioHeader.dex rl).trans (e.leftPres.2.1.trans e.leftDex)
  have postR := (congrArg PortfolioHeader.dex rr).trans (e.rightPres.2.1.trans e.rightDex)
  apply of_pair_delta sums
  · exact fun key nl nr => trade_keyPres e _ key nl nr
  · have different := b.key_ne e.different e.left.nd e.right.nd
    have credit := e.credit
    unfold TradeCreditFlow at credit
    rw [pd, pl, pr, ← rd, ← rl, ← rr] at credit
    unfold CreditDelta pairCredit
    rw [credit_lookup e.left.old, credit_lookup e.right.old, credit_lookup hl, credit_lookup hr]
    simp only [liveL, liveR, newL, newR, dexL, dexR, postL, postR, and_self, ite_true,
      different, ite_false, Chain.acctOrEmpty, e.dex.old, hd, portfolioCredit]
    omega

/-- Op 11 preserves the portfolio sum for its checked dex account. -/
theorem trade_preserves_portfolioSums (w : TypedWorld)
    {c : AccountDb} {first : TxAccMeta} {rest : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (bounds : AgaveTxBounds c (first :: rest) signers ix)
    (run : LiveOp.trade.handler ACC_MEM_LO
      (serializeTxWithCpi c (first :: rest) signers ix w.progId hCpi) = .ok () sPost)
    (sums : PortfolioSums w.progId c first.key) :
    PortfolioSums w.progId (commitTx c (first :: rest) signers sPost) first.key := by
  obtain ⟨len, _, _, _, _, _, _, evidence⟩ := handleTrade_credit_spec w bounds run
  exact of_trade_evidence evidence sums

/-- Op 23 composes the exact credit equation through the entire checked matcher batch. -/
theorem tradeWithMatcher_preserves_portfolioSums (w : TypedWorld)
    {c : AccountDb} {first : TxAccMeta} {rest : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (bounds : AgaveTxBounds c (first :: rest) signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (run : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c (first :: rest) signers ix w.progId hCpi) = .ok () sPost)
    (sums : PortfolioSums w.progId c first.key) :
    PortfolioSums w.progId (commitTx c (first :: rest) signers sPost) first.key := by
  obtain ⟨len, evidence⟩ := handleTradeWithMatcher_credit_spec bounds policy run
  exact of_trade_evidence evidence sums

/-- Both compiled trade instructions preserve portfolio sums. -/
theorem trade3_preserves_portfolioSums (w : TypedWorld)
    {op : LiveOp} {c : AccountDb} {first : TxAccMeta} {rest : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (trade : op = .trade ∨ op = .tradeWithMatcher)
    (bounds : AgaveTxBounds c (first :: rest) signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (run : op.handler ACC_MEM_LO
      (serializeTxWithCpi c (first :: rest) signers ix w.progId hCpi) = .ok () sPost)
    (sums : PortfolioSums w.progId c first.key) :
    PortfolioSums w.progId (commitTx c (first :: rest) signers sPost) first.key := by
  rcases trade with rfl | rfl
  · exact trade_preserves_portfolioSums w bounds run sums
  · exact tradeWithMatcher_preserves_portfolioSums w bounds policy run sums

end Percolator.Verify.TypedPortfolioSumsT3

#audit_namespace "Percolator.Verify.TypedPortfolioSumsT3."
