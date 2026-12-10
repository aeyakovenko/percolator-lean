import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedVaultSpecs
import LeanSVM.Verify.AccountFrameAuto
namespace Percolator.Verify.TypedVaultWire
open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open Percolator Percolator.TypedAccounts Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedVaultSpecs LeanSVM.Verify.AgaveAuto
section Commit
variable {w : TypedWorld} {o : LiveOp} {c : AccountDb}
  {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
theorem not_mkt {p : Pubkey} {a : ChainAcct} {sz : UInt64} (h : a.data.size = sz.toNat)
    (hne : sz.toNat ≠ Market.size.toNat := by decide) : ¬ IsMktAcct p a := fun hm => hne (h ▸ hm.2.1)
theorem not_pfl {p : Pubkey} {a : ChainAcct} {sz : UInt64} (h : a.data.size = sz.toNat)
    (hne : sz.toNat ≠ portfolioLayout.totalSize.toNat := by decide) : ¬ IsPflAcct p a := fun hp => hne (h ▸ hp.2.1)
theorem not_retired {p : Pubkey} {a : ChainAcct} {m : UInt32} (h : byteArrayReadU32 a.data 0 = m)
    (hne : m ≠ MAGIC_CLOSED := by decide) : ¬ IsRetiredAcct p a := fun hr => hne (h ▸ hr.2.2)
/-- One present data slot rewritten in place. -/
theorem spl_eq_of_data_eq {a a' : ChainAcct} (hO : a'.owner = a.owner) (hD : a'.data = a.data) :
    (a'.isInitSplTokenV1 ↔ a.isInitSplTokenV1) ∧ a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
      a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splAmount = a.splAmount := by
  simp only [ChainAcct.isInitSplTokenV1, ChainAcct.splState, ChainAcct.splMint, ChainAcct.splOwner,
    ChainAcct.splDelegateOpt, ChainAcct.splAmount, hO, hD, and_self]
/-- Everything `StepFacts` needs about one rewritten key (market / portfolio / frozen / retired clauses). -/
structure DirtyOK (w : TypedWorld) (c c' : AccountDb) (k : Pubkey) : Prop where
  mkt : ∀ a', c'.accts k = some a' → IsMktAcct w.progId a' → (mktOf a').dex = w.dexKey → MktGlobalInv (mktOf a')
  pfl : ∀ a', c'.accts k = some a' → IsPflAcct w.progId a' → (pflOf a').dex = w.dexKey → PflMmExact a'
  fmkt : ∀ a, c.accts k = some a → IsMktAcct w.progId a → (mktOf a).dex = w.dexKey → ∃ a', c'.accts k = some a' ∧
      ((IsMktAcct w.progId a' ∧ (mktOf a').dex = w.dexKey ∧ mktFrozenFields (mktOf a') = mktFrozenFields (mktOf a))
        ∨ IsRetiredAcct w.progId a')
  fret : ∀ a, c.accts k = some a → IsRetiredAcct w.progId a → ∃ a', c'.accts k = some a' ∧ IsRetiredAcct w.progId a'
/-- Specialize the invariant obligations to the accounts identified by their database lookups. -/
theorem DirtyOK.of_lookups {w : TypedWorld} {c postDb : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (old : c.accts k = some pre) (new : postDb.accts k = some post)
    (market : IsMktAcct w.progId post → (mktOf post).dex = w.dexKey → MktGlobalInv (mktOf post))
    (portfolio : IsPflAcct w.progId post → (pflOf post).dex = w.dexKey → PflMmExact post)
    (frozen : IsMktAcct w.progId pre → (mktOf pre).dex = w.dexKey →
      (IsMktAcct w.progId post ∧ (mktOf post).dex = w.dexKey ∧ mktFrozenFields (mktOf post) =
        mktFrozenFields (mktOf pre)) ∨ IsRetiredAcct w.progId post)
    (retired : IsRetiredAcct w.progId pre → IsRetiredAcct w.progId post) : DirtyOK w c postDb k where
  mkt _ h := Option.some.inj (new.symm.trans h) ▸ market
  pfl _ h := Option.some.inj (new.symm.trans h) ▸ portfolio
  fmkt _ h hm key := ⟨post, new, (Option.some.inj (old.symm.trans h) ▸ frozen) hm key⟩
  fret _ h hr := ⟨post, new, retired (Option.some.inj (old.symm.trans h) ▸ hr)⟩
/-- A dirty key whose pre/post accounts are neither market- nor portfolio-sized. -/
theorem DirtyOK.sized {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post)
    (hMktPre : pre.data.size ≠ Market.size.toNat) (hMktPost : post.data.size ≠ Market.size.toNat)
    (hPflPost : post.data.size ≠ portfolioLayout.totalSize.toNat)
    (hRet : IsRetiredAcct w.progId pre → IsRetiredAcct w.progId post) : DirtyOK w c c' k :=
  .of_lookups hPre hPost (fun hm => (hMktPost hm.2.1).elim) (fun hp => (hPflPost hp.2.1).elim)
    (fun hm => (hMktPre hm.2.1).elim) hRet
/-- **Core**: a handler rewriting only `DirtyKeys` (with `DirtyOK`) whose DEX + vault post-state matches `hDV`
    satisfies `StepFacts`. -/
theorem stepFacts_core (hInv : w.Inv c) (DirtyKeys : Pubkey → Prop)
    (hOth : ∀ k a, ¬ DirtyKeys k → c.accts k = some a →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (hOthN : ∀ k, ¬ DirtyKeys k → c.accts k = none →
      ∀ a', (commitTx c metas signers sPost).accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0)
    (hDirty : ∀ k, DirtyKeys k → DirtyOK w c (commitTx c metas signers sPost) k)
    (hDV : ∀ dA vA, c.accts w.dexKey = some dA → c.accts w.vaultKey = some vA → IsDexAcct w.progId dA →
      (dexOf dA).vaultPda = w.vaultKey → DexBucketsConserved (dexOf dA) → vA.isInitSplTokenV1 →
      vA.splMint = (dexOf dA).quoteMint → vA.splOwner = w.vaultKey → vA.splDelegateOpt = 0 →
      (dexOf dA).vaultBalance.toNat ≤ vA.splAmount.toNat → ∃ dA' vA',
      (commitTx c metas signers sPost).accts w.dexKey = some dA' ∧ IsDexAcct w.progId dA' ∧
      (dexOf dA').vaultPda = w.vaultKey ∧ DexBucketsConserved (dexOf dA') ∧
      (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧
      (commitTx c metas signers sPost).accts w.vaultKey = some vA' ∧ vA'.isInitSplTokenV1 ∧
      vA'.splMint = (dexOf dA').quoteMint ∧ vA'.splOwner = w.vaultKey ∧ vA'.splDelegateOpt = 0 ∧
      (dexOf dA').vaultBalance.toNat ≤ vA'.splAmount.toNat ∧
      vA.splAmount.toNat + (dexOf dA').vaultBalance.toNat ≤ vA'.splAmount.toNat + (dexOf dA).vaultBalance.toNat ∧
      (o.isOutflow = false → vA.splAmount.toNat ≤ vA'.splAmount.toNat)) :
    StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  obtain ⟨dA, vA, hD, hDl, hVk, hBk, hV, hVi, hMint, hOwn, hDel, hBack, hMk, hPf⟩ := id hInv
  obtain ⟨dA', vA', hD', hDxl, hVk', hBk', hQm', hV', hVi', hMint', hOwn', hDel', hBack', hLed, hMono⟩ :=
    hDV dA vA hD hV hDl hVk hBk hVi hMint hOwn hDel hBack
  have checked (k : Pubkey) : DirtyOK w c (commitTx c metas signers sPost) k := by
    by_cases hd : DirtyKeys k
    · exact hDirty k hd
    cases hk : c.accts k with
    | none =>
      exact ⟨fun a ha hm _ => ((not_mkt (sz := 0) (hOthN k hd hk a ha).2) hm).elim,
        fun a ha hp _ => ((not_pfl (sz := 0) (hOthN k hd hk a ha).2) hp).elim, by simp [hk], by simp [hk]⟩
    | some a =>
      obtain ⟨a', ha', owner, data⟩ := hOth k a hd hk
      have legs j : legOf a' j = legOf a j := congrArg (portfolioLayout.readSlotBytes · j) data
      refine .of_lookups hk ha' (by simpa only [IsMktAcct, mktOf, owner, data] using hMk k a hk)
        (by simpa only [IsPflAcct, PflMmExact, TypedChainComposition.legSum, pflOf, owner, data, legs] using
          hPf k a hk)
        (fun hm hd => .inl ⟨by simpa only [IsMktAcct, mktOf, owner, data] using hm,
          by simpa only [mktOf, data] using hd, by simp only [mktOf, data]⟩)
        (fun hr => by simpa only [IsRetiredAcct, owner, data] using hr)
  unfold StepFacts
  simp only [TypedWorld.splBal, TypedWorld.vaultBal, acctOrEmpty_eq_of_lookup hV', acctOrEmpty_eq_of_lookup hV,
    acctOrEmpty_eq_of_lookup hD', acctOrEmpty_eq_of_lookup hD]
  exact ⟨⟨dA', vA', hD', hDxl, hVk', hBk', hV', hVi', hMint', hOwn', hDel', hBack',
      fun k => (checked k).mkt, fun k => (checked k).pfl⟩,
    ⟨fun _ h _ => Option.some.inj (hD.symm.trans h) ▸ ⟨dA', hD', hDxl, hQm', hVk'.trans hVk.symm⟩,
      fun k => (checked k).fmkt, fun k => (checked k).fret⟩, hLed, hMono⟩
private theorem dirtyOK_token {c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post) (hsz : pre.data.size = 165)
    (hsz' : post.data.size = 165) (hO : post.owner = pre.owner)
    (hM : byteArrayReadU32 post.data 0 = byteArrayReadU32 pre.data 0) : DirtyOK w c c' k :=
  DirtyOK.sized hPre hPost (hsz ▸ by decide) (hsz' ▸ by decide) (hsz' ▸ by decide)
    fun hr => ⟨hO.trans hr.1, hsz' ▸ by decide, hM.trans hr.2.2⟩
section Transfer
variable {α : Type} {codec : TypedStructCodec α} {b : TxSlotBundle c metas signers ix w.progId 7}
  {stSz : UInt64} {stMagic : UInt32} {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α}
private theorem slot_eq_of_key {i : Fin 7} {key : Pubkey} {a : ChainAcct}
    (hit : b.key i = key) (old : c.accts key = some a) : b.acct i = a :=
  (congrArg c.acctOrEmpty hit).trans (acctOrEmpty_eq_of_lookup old)
private theorem different_sizes {i : Fin 7} {key : Pubkey} {a : ChainAcct}
    (old : c.accts key = some a) (left : (b.acct i).data.size = n) (right : a.data.size = m) (ne : n ≠ m) :
    b.key i ≠ key := fun hit => ne (left.symm.trans (slot_eq_of_key hit old ▸ right))
private theorem vault_credit (P : PostGen codec b src dst mint amount du au sPost)
    {v : ChainAcct} (lookup : c.accts w.vaultKey = some v) (init : v.isInitSplTokenV1)
    (cleanD : b.key 0 ≠ w.vaultKey) (cleanS : b.key 1 ≠ w.vaultKey) (cleanSrc : b.key src ≠ w.vaultKey) :
    ∃ v', (commitTx c metas signers sPost).accts w.vaultKey = some v' ∧ v'.isInitSplTokenV1 ∧
      v'.splMint = v.splMint ∧ v'.splOwner = v.splOwner ∧ v'.splDelegateOpt = v.splDelegateOpt ∧
      v'.splAmount.toNat = v.splAmount.toNat + if b.key dst = w.vaultKey then amount.toNat else 0 := by
  classical
  by_cases dest : b.key dst = w.vaultKey
  · obtain rfl : b.acct dst = v := slot_eq_of_key dest lookup
    obtain ⟨v', hv', owner, size, mint, auth, state, delegate, bound, balance, -⟩ := P.dstCommit
    exact ⟨v', dest ▸ hv', ⟨owner.trans P.dstOwner, size, state⟩, mint.trans P.dstMintPre.symm,
      auth, delegate, by rw [balance, UInt64.toNat_add, Nat.mod_eq_of_lt bound, ite_eq_left dest]⟩
  · obtain ⟨v', hv', owner, data⟩ := P.others _ _ cleanD.symm cleanS.symm cleanSrc.symm (Ne.symm dest) lookup
    obtain ⟨token, mint, auth, delegate, balance⟩ := spl_eq_of_data_eq owner data
    exact ⟨v', hv', token.mpr init, mint, auth, delegate, by rw [balance, ite_eq_right dest, Nat.add_zero]⟩
private inductive VaultMove {o : LiveOp} (b : TxSlotBundle c metas signers ix w.progId 7) (amount : UInt64)
    (du : Dex → Dex) : Fin 7 → Fin 7 → Fin 7 → Prop where
  | deposit (auth : Authorization b vaultSlots)
      (authority : (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1)
      (credit : ∀ d, (du d).vaultBalance = d.vaultBalance + amount) : VaultMove b amount du 3 5 4
  | withdraw {sl : TransferSlots} (auth : Authorization b sl) (outflow : o.isOutflow = true)
      (scope : w.VaultSeedScope o metas) (seed : b.key sl.vault ∉ signers → ∃ bump : UInt8,
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes w.progId) =
          pubkeyToBytes (b.key sl.vault))
      (funded : amount.toNat ≤ (dexOf (b.acct 0)).vaultBalance.toNat)
      (debit : ∀ d, (du d).vaultBalance = d.vaultBalance - amount) :
      VaultMove b amount du sl.vault sl.counterparty sl.mint
private theorem transferStep (hInv : w.Inv c)
    (sign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (pre : PreGen codec b stSz stMagic) (post : PostGen codec b src dst mint amount du au sPost)
    (move : VaultMove (o := o) b amount du src dst mint)
    (state : DirtyOK w c (commitTx c metas signers sPost) (b.key 1))
    (fields : ∀ d, (du d).magic = d.magic ∧ (du d).vaultPda = d.vaultPda ∧ (du d).quoteMint = d.quoteMint := by
      intro _
      exact ⟨rfl, rfl, rfl⟩)
    (size : stSz.toNat ≠ Dex.size.toNat ∧ stSz.toNat ≠ 165 := by decide) :
    StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  refine stepFacts_core hInv (fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key src ∨ k = b.key dst)
    (fun _ _ c => by
      simp only [not_or] at c
      exact post.others _ _ c.1 c.2.1 c.2.2.1 c.2.2.2)
    (fun _ c => by
      simp only [not_or] at c
      exact post.othersNone _ c.1 c.2.1 c.2.2.1 c.2.2.2) ?_ ?_
  · rintro k (rfl | rfl | rfl | rfl)
    · obtain ⟨_, hdc, -, hdsz, -⟩ := post.dexCommit
      have hdx : (b.acct 0).data.size ≠ Market.size.toNat := pre.dexSize ▸ by decide
      exact DirtyOK.sized pre.dexPresent hdc hdx (hdsz ▸ hdx) (hdsz ▸ pre.dexSize ▸ by decide)
        (absurd · (not_retired pre.dexMagic))
    · exact state
    · obtain ⟨_, hsc, hso, hssz, -, -, -, -, -, -, hsmg⟩ := post.srcCommit
      exact dirtyOK_token (token_slot_present post.srcSize) hsc post.srcSize hssz hso hsmg
    · obtain ⟨_, hsc, hso, hssz, -, -, -, -, -, -, hsmg⟩ := post.dstCommit
      exact dirtyOK_token (token_slot_present post.dstSize) hsc post.dstSize hssz hso hsmg
  intro d v hd hv isDex vault conserved token mintKey owner delegate backed
  have d0 := different_sizes hv pre.dexSize token.2.1 (by decide)
  have d1 := different_sizes hv pre.stSize token.2.1 size.2
  have depositor (auth : Authorization b vaultSlots)
      (authority : (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) (hit : b.key 3 = w.vaultKey) :
      False := by
    obtain rfl : b.acct 3 = v := slot_eq_of_key hit hv
    exact authority.elim (fun key => w.vaultKey_not_mem_signers sign (owner.symm.trans key ▸ auth.signer))
      (fun del => absurd (delegate.symm.trans del) (by decide))
  have source (hit : b.key src = w.vaultKey) : b.key 0 = w.dexKey := by
    cases move with
    | deposit auth authority _ => exact (depositor auth authority hit).elim
    | withdraw _ outflow scope seed _ _ =>
      obtain ⟨bump, pda⟩ := seed (hit ▸ w.vaultKey_not_mem_signers sign)
      exact (w.vaultPdaTargetSeedUnique _ bump (scope outflow (Nat.lt_of_lt_of_le (by decide) b.hLen) bump)
        (hit ▸ pda)).1
  by_cases tracked : b.key 0 = w.dexKey
  · obtain rfl : b.acct 0 = d := slot_eq_of_key tracked hd
    obtain ⟨magic, pda, quote⟩ := fields (dexOf (b.acct 0))
    obtain ⟨d', lookup, owner', size', read⟩ := post.dexCommit
    obtain ⟨_, lookup', _, _, buckets⟩ := post.conservationCommit conserved
    cases lookup'.symm.trans lookup
    have good : IsDexAcct w.progId d' := ⟨owner'.trans isDex.1, size'.trans isDex.2.1,
      (congrArg Dex.magic read).trans (magic.trans isDex.2.2)⟩
    have lookup' : (commitTx c metas signers sPost).accts w.dexKey = some d' := tracked ▸ lookup
    change DexBucketsConserved (dexOf d') at buckets
    change dexOf d' = du (dexOf (b.acct 0)) at read
    rw [read] at buckets
    refine ⟨d', ?_⟩
    simp only [lookup', good, buckets, read, pda, quote, vault, true_and]
    cases move with
    | deposit auth authority credit =>
      have dstKey : b.key 5 = w.vaultKey := auth.vault.trans ((congrArg Dex.vaultPda pre.dexRead.symm).trans vault)
      obtain ⟨v', hv', init, mint', owner', del', balance⟩ :=
        vault_credit post hv token d0 d1 (depositor auth authority)
      rw [ite_eq_left dstKey] at balance
      refine ⟨v', hv', init, mint'.trans mintKey, owner'.trans owner, del'.trans delegate, ?_⟩
      rw [credit]
      svm_u64_arith
    | withdraw auth outflow _ _ funded debit =>
      have srcKey := auth.vault.trans ((congrArg Dex.vaultPda pre.dexRead.symm).trans vault)
      obtain rfl : b.acct _ = v := slot_eq_of_key srcKey hv
      obtain ⟨v', hv', ho, sz, hm, hw, hs, del, bound, balance, -⟩ := post.srcCommit
      refine ⟨v', srcKey ▸ hv', ⟨ho.trans post.srcOwner, sz, hs⟩, hm.trans (post.srcMintPre.symm.trans mintKey),
        hw.trans owner, del delegate, ?_⟩
      simp only [debit, balance, outflow, Bool.true_eq_false, false_implies, and_true]
      rw [MathAuto.toNat_sub_eq funded, MathAuto.toNat_sub_eq bound]
      omega
  · obtain ⟨d', hdc, ho, bytes⟩ := post.others _ _ (Ne.symm tracked)
      (different_sizes hd pre.stSize isDex.2.1 size.1).symm (different_sizes hd post.srcSize isDex.2.1 (by decide)).symm
      (different_sizes hd post.dstSize isDex.2.1 (by decide)).symm hd
    have read : dexOf d' = dexOf d := congrArg Dex.readBytes bytes
    obtain ⟨v', hv', init, hm, hw, del, balance⟩ := vault_credit post hv token d0 d1 (tracked ∘ source)
    exact ⟨d', v', hdc, by simpa only [IsDexAcct, dexOf, ho, bytes] using isDex, read ▸ vault, read ▸ conserved,
      congrArg Dex.quoteMint read, hv', init, read ▸ hm.trans mintKey, hw.trans owner, del.trans delegate, by
        rw [read]
        omega⟩
end Transfer
/-- Dirty-key certificate for a market state slot rewritten with preserved DEX link, frozen fields, and magic. -/
theorem dirtyOK_market {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post)
    (hO : post.owner = pre.owner) (hsz : post.data.size = pre.data.size) (hIs : IsMktAcct w.progId pre)
    (hKeep : (mktOf post).dex = (mktOf pre).dex ∧ mktFrozenFields (mktOf post) = mktFrozenFields (mktOf pre) ∧
      (mktOf post).magic = (mktOf pre).magic ∧ (MktGlobalInv (mktOf pre) → MktGlobalInv (mktOf post)))
    (hGI : (mktOf pre).dex = w.dexKey → MktGlobalInv (mktOf pre)) : DirtyOK w c c' k :=
  .of_lookups hPre hPost (fun _ key => hKeep.2.2.2 (hGI (hKeep.1 ▸ key)))
    (absurd · (not_pfl (hsz.trans hIs.2.1)))
    (fun _ key => Or.inl ⟨⟨hO.trans hIs.1, hsz.trans hIs.2.1, hKeep.2.2.1.trans hIs.2.2⟩, hKeep.1.trans key,
      hKeep.2.1⟩)
    (absurd · (not_retired hIs.2.2))
/-- Market state slot rewritten by a typed record update `au` that keeps DEX link, frozen fields, magic and inv. -/
theorem dirtyOK_market_upd {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct} (hInv : w.Inv c)
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post) (hO : post.owner = pre.owner)
    (hsz : post.data.size = pre.data.size) (hOwn : pre.owner = w.progId) (hSize : pre.data.size = Market.size.toNat)
    (hMag : byteArrayReadU32 pre.data 0 = MAGIC_MARKET) {au : Market → Market}
    (hAu : ∀ m, (au m).dex = m.dex ∧ mktFrozenFields (au m) = mktFrozenFields m ∧ (au m).magic = m.magic ∧
      (MktGlobalInv m → MktGlobalInv (au m)))
    (har : Market.readBytes post.data = au (Market.readBytes pre.data)) : DirtyOK w c c' k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMk, _⟩ := id hInv
  have hIs : IsMktAcct w.progId pre := ⟨hOwn, hSize, hMag⟩
  have hm : mktOf post = au (mktOf pre) := har
  exact dirtyOK_market hPre hPost hO hsz hIs (hm ▸ hAu (mktOf pre)) (hMk k pre hPre hIs)
/-- Portfolio state slot rewritten by a typed header update `au` keeping DEX link, `totalLockedMm`, and all legs. -/
theorem dirtyOK_portfolio_upd {c' : AccountDb} {k : Pubkey} {pre post : ChainAcct} (hInv : w.Inv c)
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post) (hsz : post.data.size = pre.data.size)
    (hOwn : pre.owner = w.progId) (hSize : pre.data.size = portfolioLayout.totalSize.toNat)
    (hMag : byteArrayReadU32 pre.data 0 = MAGIC_PORTFOLIO) {au : PortfolioHeader → PortfolioHeader}
    (hAu : ∀ p, (au p).dex = p.dex ∧ (au p).totalLockedMm = p.totalLockedMm)
    (har : PortfolioHeader.readBytes post.data = au (PortfolioHeader.readBytes pre.data))
    (hLeg : ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes post.data j = portfolioLayout.readSlotBytes pre.data j) :
    DirtyOK w c c' k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hPf⟩ := id hInv
  have hpf : pflOf post = au (pflOf pre) := har
  obtain ⟨hDx, hLk⟩ := hAu (pflOf pre)
  refine .of_lookups hPre hPost (absurd · (not_mkt (hsz.trans hSize))) (fun _ hd => ?_)
    (absurd · (not_mkt hSize)) (absurd · (not_retired hMag))
  have hEx := hPf k pre hPre ⟨hOwn, hSize, hMag⟩ (hDx ▸ hpf ▸ hd)
  unfold PflMmExact TypedChainComposition.legSum at hEx ⊢
  rw [hpf, hLk, hEx]
  exact congrArg List.sum (List.map_congr_left fun j hj => by
    rw [show legOf post j = legOf pre j from hLeg j (List.mem_range.mp hj)])
end Commit
/-- All 7 compiled vault handlers preserve the invariant, frozen fields and ledger inequality. -/
theorem vaultOpsPres (w : TypedWorld) : VaultOpsPres w := by
  constructor
  all_goals intro c metas signers ix hCpi sPost hB hInv hPol hSig hRun hScope
  case' depositCollateral =>
    obtain ⟨b, Auth, -, -, source, Pre, ⟨Post, _⟩, ⟨a, lookup, legs⟩⟩ := handleDepositCollateral_complete hB hPol hRun
    let update (p : PortfolioHeader) := {p with capital := p.capital + byteArrayReadU64 ix 1}
    apply transferStep hInv hSig Pre Post (.deposit Auth source fun _ => rfl)
  case' withdrawCollateral =>
    obtain ⟨b, Auth, -, -, seed, funded, Pre, ⟨Post, _⟩, ⟨a, lookup, legs⟩, _⟩ :=
      handleWithdrawCollateral_complete hB hPol hRun
    let update (p : PortfolioHeader) := {p with capital := p.capital - byteArrayReadU64 ix 1}
    apply transferStep hInv hSig Pre Post (.withdraw Auth rfl hScope seed funded fun _ => rfl)
  case depositCollateral | withdrawCollateral =>
    obtain ⟨_, lookup', _, size, read⟩ := Post.stateCommit
    cases lookup.symm.trans lookup'
    exact dirtyOK_portfolio_upd hInv Pre.stPresent lookup size Pre.stOwner Pre.stSize Pre.stMagic
      (au := update) (fun _ => ⟨rfl, rfl⟩) read legs
  case' depositInsurance =>
    obtain ⟨b, Auth, -, -, -, hAuthF, Pre, Post, _⟩ := handleDepositInsurance_gen_noWrap hB hPol hRun
  case' depositBuffer =>
    obtain ⟨b, Auth, -, -, -, hAuthF, Pre, Post⟩ := handleDepositBuffer_gen hB hPol hRun
  case' depositInsurance | depositBuffer =>
    apply transferStep hInv hSig Pre Post (.deposit Auth hAuthF fun _ => rfl)
  case' claimReward =>
    obtain ⟨b, Auth, -, -, -, -, -, hPda, hLeV, Pre, ⟨Post, _⟩⟩ := handleClaimReward_complete hB hPol hRun
  case' withdrawInsurance =>
    obtain ⟨b, Auth, -, -, -, -, -, hPda, hLeV, Pre, Post⟩ := handleWithdrawInsurance_gen hB hPol hRun
  case' withdrawBuffer =>
    obtain ⟨b, Auth, -, -, -, -, -, hPda, hLeV, Pre, Post⟩ := handleWithdrawBuffer_gen hB hPol hRun
  case' claimReward | withdrawInsurance | withdrawBuffer =>
    apply transferStep hInv hSig Pre Post (.withdraw Auth rfl hScope hPda hLeV fun _ => rfl)
  all_goals
    obtain ⟨a, lookup, owner, size, read⟩ := Post.stateCommit
    have old : IsMktAcct w.progId (b.acct 1) := ⟨Pre.stOwner, Pre.stSize, Pre.stMagic⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, markets, _⟩ := id hInv
    refine dirtyOK_market Pre.stPresent lookup owner size old ?_ (markets _ _ Pre.stPresent old)
    rw [show mktOf a = _ from read]
    exact ⟨rfl, rfl, rfl, id⟩
#print axioms vaultOpsPres
end Percolator.Verify.TypedVaultWire
