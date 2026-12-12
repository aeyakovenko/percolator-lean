import Percolator.Verify.TypedMarketSumsT3
import LeanSVM.Verify.Hygiene
namespace Percolator.Verify.TypedMarketSumsT4
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ChainLegSum
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition TypedTradeWire3 TypedMarketSumsT1 TypedMarketSumsT3
open TypedChainSums TypedMarketSumsTransport TxCommitFrame CpiInvokeAuto Classical
theorem prepLink {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey)
    {mktArr reqBuf ctxBuf k afterMkts dk : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hCtxLo : ctxBuf.toNat + 56 ≤ reqBuf.toNat) (hReqMkt : reqBuf.toNat + 416 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = (fullBundle hB progId).sPre.mem x)
    (hCtx0 : s.readU64 (ctxBuf + 0) = dk) (hCtx1 : s.readU64 (ctxBuf + 8) = (fullBundle hB progId).progIdPtr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = mktArr) (hCtx4 : s.readU64 (ctxBuf + 32) = reqBuf)
    (hCtx5 : s.readU64 (ctxBuf + 40) = k) (hdk : ACC_MEM_LO.toNat ≤ dk.toNat ∧ dk.toNat + 32 ≤ 2 ^ 64)
    (hOk : prepMatcherOffersLoop ((fullBundle hB progId).slotPtr (6 + i.toNat)) ctxBuf i s = .ok afterMkts sEnd) :
    ∀ j : Nat, i.toNat ≤ j → j < k.toNat → (Market.read (fullBundle hB progId).sPre
      ((fullBundle hB progId).dataPtr (6 + j))).dex = readPubkey (fullBundle hB progId).sPre dk := by
  generalize hcur : (fullBundle hB progId).slotPtr (6 + i.toNat) = cur at hOk
  induction cur, i using prepMatcherOffersLoop.induct generalizing s with
  | case1 cur i hi8 ih =>
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    rw [prepMatcherOffersLoop, dite_eq_left hi8] at hOk
    subst hcur
    by_cases hik : i < k
    · have hHi : STACK_MEM_HI.toNat = 12884901888 := rfl
      have hLo : ACC_MEM_LO.toNat = 17179869184 := rfl
      have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hik
      have hjLt : 6 + i.toNat < metas.length := by omega
      obtain ⟨hI1, hMkt, hR, hOf⟩ := prep_arith hiNat hReqMkt hMktHi
      svm_symexec +split hOk using [@isNonDupAcc, @checkOwnedMagic, @checkMagic, step_checkDistinct]
      simp only [hCtx1, hCtx3, hCtx4] at hs₁ hs₂ hs₃ hs₄ hs₅ hs₆ hs₇ hs₈ hs₉ howned
      have hW : memEqOutside s₉.mem s.mem
          (fun x => inSpan (mktArr + i * 8) 8 x ∨ inSpan (reqBuf + 32 + i * 48) 48 x) := by
        svm_frame_close
      have hC (off : UInt64) (h : off.toNat + 8 ≤ 56) : s₉.readU64 (ctxBuf + off) = s.readU64 (ctxBuf + off) := by
        have : (ctxBuf + off).toNat = ctxBuf.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
        svm_frame_close
      have hAbv9 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s₉.mem x = (fullBundle hB progId).sPre.mem x := fun x hx =>
        (hW x fun h => by
          simp only [inSpan, UInt64.reduceToNat] at h
          omega).trans (hAbv x hx)
      have hNd := nonDup_of_marker_above hB progId hjLt hAbv hreq
      obtain ⟨hGe6, hNW6, -, -, -, -, -, -, -, -⟩ := (fullBundle hB progId).slot_info hNd
      have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      dsimp only at hGe6 hNW6
      have at_ (o : Nat) := u64_add_ofNat_toNat_noWrap (a := (fullBundle hB progId).slotPtr (6 + i.toNat)) (k := o)
      have e2 : (_ + ABI.accIsWritableOffset).toNat = _ := at_ 2 (by omega)
      have e80 : (_ + ABI.accDataLenOffset).toNat = _ := at_ 80 (by omega)
      have hNxt : nxt = (fullBundle hB progId).slotPtr (6 + (i + 1).toNat) := by
        have h1 := ((nextCursor_ok_iff _ _ _ _).mp hcursor).2
        have h2 := ((nextCursor_ok_iff _ _ _ _).mp ((fullBundle hB progId).nextCursor_at hjLt)).2
        rw [show 6 + (i + 1).toNat = 6 + i.toNat + 1 by omega, h2, h1]
        rw [show s₉.readU8 _ = _ from hAbv9 _ (by omega),
          readU64_eq_of_memEqRange (s2 := (fullBundle hB progId).sPre) (by omega) fun x ⟨hx, _⟩ => hAbv9 x (by omega)]
        rfl
      have recH := ih nxt hAbv9 ((hC 0 (by decide)).trans hCtx0) ((hC 8 (by decide)).trans hCtx1)
        ((hC 24 (by decide)).trans hCtx3) ((hC 32 (by decide)).trans hCtx4) ((hC 40 (by decide)).trans hCtx5)
        hNxt.symm hOk
      intro j hj1 hj2
      by_cases hji : j = i.toNat
      · subst hji
        rw [hCtx0] at hkey
        have hd : (AccountView.dataPtr ((fullBundle hB progId).slotPtr (6 + i.toNat))).toNat =
            ((fullBundle hB progId).slotPtr (6 + i.toNat)).toNat + 88 := dataPtr_toNat_of_lt (by omega)
        have hdo : (AccountView.dataPtr ((fullBundle hB progId).slotPtr (6 + i.toNat)) + Market.dexOff).toNat =
            ((fullBundle hB progId).slotPtr (6 + i.toNat)).toNat + 88 + 16 := by
          have := TypedTradeWire1.n_mdex
          rw [u64_add_toNat_noWrap (by omega), hd, this]
        have h1 := readPubkey_eq_of_memEqRange (s1 := s) (s2 := (fullBundle hB progId).sPre)
          (a := AccountView.dataPtr ((fullBundle hB progId).slotPtr (6 + i.toNat)) + Market.dexOff) (by omega)
          fun x ⟨hx, _⟩ => hAbv x (by omega)
        have h2 := readPubkey_eq_of_memEqRange (s1 := s) (s2 := (fullBundle hB progId).sPre) (a := dk)
          hdk.2 fun x ⟨hx, _⟩ => hAbv x (by omega)
        exact (h1.symm.trans hkey).trans h2
      · exact recH j (by omega) hj2
    · intro j hj1 hj2
      have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hik)
      omega
  | case2 cur i hi8 =>
    intro j hj1 hj2
    have hi8 := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hi8)
    change 8 ≤ i.toNat at hi8
    omega
/-- Total market credit of the legs' markets. -/
def mSum (ptr : Nat → Ptr) (k : Nat) (t : SvmState) : Nat :=
  sumListMap (fun j => mc (Market.read t (ptr j))) (List.range k)
theorem mSum_update {ptr : Nat → Ptr} {k i : Nat} (hi : i < k) {s t : SvmState}
    (same : ∀ j, j < k → j ≠ i → Market.read t (ptr j) = Market.read s (ptr j)) :
    mSum ptr k t + mc (Market.read s (ptr i)) = mSum ptr k s + mc (Market.read t (ptr i)) := by
  have upd := sumListMap_update_nodup (fun j => mc (Market.read s (ptr j))) (List.range k) i
    (mc (Market.read t (ptr i))) List.nodup_range (List.mem_range.mpr hi)
  have eq := sumListMap_congr (fun j => mc (Market.read t (ptr j)))
    (fun j => if j = i then mc (Market.read t (ptr i)) else mc (Market.read s (ptr j))) (List.range k) fun j hj => by
    by_cases e : j = i
    · simp only [e, ite_true]
    · simp only [e, ite_false, same j (List.mem_range.mp hj) e]
  unfold mSum
  omega
theorem qf_cond {d m pL pS : Ptr} (tl : Bool) (qf : QuadFrame d m pL pS) :
    QuadFrame d m (cond tl pL pS) (cond tl pS pL) := tl.casesOn qf.swap qf
theorem md_dispatch {d m pL pS args : Ptr} {s s' : SvmState} {mode : UInt8} (tl : Bool) (qf : QuadFrame d m pL pS)
    (lo : 3368 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (if mode == 4 then tradeNettedCore d m (cond tl pL pS) (cond tl pS pL) args
      else tradeCore d m (cond tl pL pS) (cond tl pS pL) args) s = .ok () s') : Md s s' d m := by
  rcases TypedTradeAndLiqSpecs.ifRun run with ⟨_, run⟩ | ⟨_, run⟩
  · exact (netted_top (qf_cond tl qf) lo hHi run).2
  · exact (core_top (qf_cond tl qf) lo hHi run).2
theorem settleDelta {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat)
    (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hSpLo : (8 - i.toNat) * 3368 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ argsBuf.toNat)
    (hCtx1 : s.readU64 (ctxBuf + 8) = mktArr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = k)
    (hCtx4 : s.readU64 (ctxBuf + 32) = argsBuf)
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX) (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (hMkt : ∀ j : Nat, (hj : j < k.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (hRd : ∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      s.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j))
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf i s = .ok () sEnd) :
    dexMarketCredit (Dex.read sEnd (b.dataPtr 0)) + mSum (fun j => b.dataPtr (6 + j)) k.toNat s =
      dexMarketCredit (Dex.read s (b.dataPtr 0)) + mSum (fun j => b.dataPtr (6 + j)) k.toNat sEnd := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  induction i using settleMatcherOffersLoop.induct generalizing s with
  | case1 i hi8 ih =>
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    rw [settleMatcherOffersLoop, dite_eq_left hi8] at hOk
    svm_peel_body hOk
    rcases TypedTradeAndLiqSpecs.ifRun hOk with ⟨hik, hOk⟩ | ⟨hik, hOk⟩
    · have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp (hCtx3 ▸ hik)
      have hI1 := LoopAuto.idx_succ_toNat hi8
      have hArgs32Lt : argsBuf.toNat + 32 ≤ STACK_MEM_HI.toNat := by omega
      have market := hMkt i.toNat hikNat
      svm_peel_body hOk
      rw [hCtx1, hCtx4, show i * 8 = UInt64.ofNat (i.toNat * 8) by simp, hRd i.toNat (Nat.le_refl _) hikNat] at hOk
      generalize s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18)) = mode at hOk
      obtain ⟨⟨price, qty⟩, s11, hVal, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨-, -, -, -, -, -, -, -, hs11⟩ := TypedTradeAndLiqSpecs.matcherLeg_valid hVal
      subst s11
      svm_symexec hOk 5
      have hPreMem16 : TypedTradeWire3.MemBelowBoundOr (argsBuf.toNat + 32) s s₅ (fun _ => False) := by
        change SymExec.MemBelowBoundOr _ _ _ _
        svm_frame_close
      have hSp16 := Nat.le_antisymm hstack.2 hstack.1
      have qfBase := owned_quad dex market left right (by simp +arith) (by simp) (by simp) (by simp +arith)
        (by simp +arith) (by simp)
      have hQuad16 := MemBelowBoundOr.quad_unchanged qfBase hArgs32Lt hPreMem16
      simp only [← Bool.cond_eq_ite (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0)] at hOk
      replace hOk := apply_ite (fun m : SolanaM Unit => m >>= _) (mode == 4) .. ▸ hOk
      obtain ⟨⟨⟩, corePost, run, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨q, _⟩ := tradeDispatch_spec _ qfBase ⟨by omega, by omega⟩ run
      have md := md_dispatch _ qfBase (by omega) (by omega) run
      have hSpNext : (8 - (i + 1).toNat) * 3368 ≤ s₅.stackSp.toNat - 3368 := by
        rw [hI1, Nat.sub_add_eq, Nat.sub_one_mul, hSp16]
        exact Nat.sub_le_sub_right hSpLo 3368
      have hTotMem : MemBelowBoundOr (argsBuf.toNat + 32) s corePost (b.inDirtyDataSlots [0, 6 + i.toNat, 1, 3]) :=
        (hPreMem16.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)).trans_same
          (MemBelowBoundOr.weaken (by omega) (dataSlots_wall dex market left right) q.frame.mem)
      have hStackRd (p : UInt64) (off : Nat) (hLo : argsBuf.toNat + 32 ≤ p.toNat)
          (hHi : p.toNat + off + 8 ≤ STACK_MEM_HI.toNat) :
          corePost.readU64 (p + UInt64.ofNat off) = s.readU64 (p + UInt64.ofNat off) := by
        have hpo := u64_add_ofNat_toNat_noWrap (a := p) (k := off) (by omega)
        refine HandlerAuto.MemBelowBoundOr.readU64_eq_of_disj hTotMem (by omega) (by omega) fun x hx h => ?_
        obtain ⟨j, -, nd, hj⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
        have := (b.slot_info nd).1
        simp only [inSpan, UInt64.reduceToNat] at hx
        unfold inSlotFull inSpanNat at hj
        omega
      have recH := ih (s := corePost) (by omega) (Nat.le_trans hSpNext q.frame.stack.1)
        (Nat.le_trans q.frame.stack.2 (by omega)) ((hStackRd ctxBuf 8 (by omega) (by omega)).trans hCtx1)
        ((hStackRd ctxBuf 24 (by omega) (by omega)).trans hCtx3)
        ((hStackRd ctxBuf 32 (by omega) (by omega)).trans hCtx4) dex left right hMkt
        (fun j hj1 hj2 => (hStackRd mktArr (j * 8) (by omega) (by omega)).trans (hRd j (by omega) hj2)) hOk
      have other (j : Nat) (hj : j < k.toNat) (ne : j ≠ i.toNat) :
          Market.read corePost (b.dataPtr (6 + j)) = Market.read s (b.dataPtr (6 + j)) := by
        have o := hMkt j hj
        have clean : ∀ x : Ptr, inSpanNat (b.dataPtr (6 + j)) Market.size.toNat x → corePost.mem x = s.mem x :=
          fun x hx => cleanSlotData b
            ((hTotMem.to_memStackOr hArgs32Lt).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
            o.nd (by simp +arith [ne]) o.fits hx
        have ov := owned_valid o
        exact Market.read_eq_of_mem_agree (s1 := s) (s2 := corePost) ov
          fun x hx => (clean x hx).symm
      have upd := mSum_update (ptr := fun j => b.dataPtr (6 + j)) (k := k.toNat) (i := i.toNat) hikNat
        (s := s) (t := corePost) other
      have key : dexMarketCredit (Dex.read corePost (b.dataPtr 0)) +
          mc (Market.read s (b.dataPtr (6 + i.toNat))) = dexMarketCredit (Dex.read s (b.dataPtr 0)) +
          mc (Market.read corePost (b.dataPtr (6 + i.toNat))) := by
        have h := md.1
        unfold MktDelta at h
        rw [hQuad16.1, hQuad16.2.1] at h
        exact h
      omega
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
      omega
  | case2 i hi8 =>
    rw [settleMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    omega
theorem sumListMap_perm {α : Type} (f : α → Nat) {A B : List α} (h : A.Perm B) :
    sumListMap f A = sumListMap f B := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sumListMap, ih]
  | swap x y l =>
    simp only [sumListMap]
    omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- A credit function that vanishes off `A` and off `B` has the same sum over two duplicate-free lists. -/
theorem sumListMap_eq_of_zero_off {α : Type} (f : α → Nat) {A B : List α} (hA : A.Nodup) (hB : B.Nodup)
    (zA : ∀ k, k ∉ A → f k = 0) (zB : ∀ k, k ∉ B → f k = 0) : sumListMap f A = sumListMap f B := by
  classical
  have split (L O : List α) (z : ∀ k, k ∈ L → k ∉ O → f k = 0) :
      sumListMap f L = sumListMap f (L.filter fun x => decide (x ∈ O)) := by
    rw [← sumListMap_perm f (List.filter_append_perm (fun x => decide (x ∈ O)) L), sumListMap_append]
    have rest : sumListMap f (L.filter fun x => !decide (x ∈ O)) = 0 :=
      (sumListMap_eq_zero_iff _ _).mpr fun k hk => by
        obtain ⟨hl, ho⟩ := List.mem_filter.mp hk
        exact z k hl (by simpa using ho)
    omega
  rw [split A B fun k _ no => zB k no, split B A fun k _ no => zA k no]
  refine sumListMap_perm f ((List.perm_ext_iff_of_nodup (hA.sublist (List.filter_sublist))
    (hB.sublist (List.filter_sublist))).mpr fun k => ?_)
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem marketCreditAt_zero_off {p d : Pubkey} {db : AccountDb} {keys : List Pubkey}
    (cover : ∀ k a, MarketAt p d db k a → k ∈ keys) {k : Pubkey} (no : k ∉ keys) :
    marketCreditAt p d db k = 0 := by
  unfold marketCreditAt accountCreditAt
  cases ha : db.accts k with
  | none => rfl
  | some a =>
    have live : ¬ (IsMktAcct p a ∧ (mktOf a).dex = d) := fun h => no (cover k a ⟨ha, h⟩)
    simp [live]

/-- Several changed market credits against one exact DEX bucket delta. -/
theorem marketSums_of_multi_update {p d : Pubkey} {db post : AccountDb} (h : MarketSums p db d)
    (ks : List Pubkey) (nd : ks.Nodup)
    (cover : ∀ k a, MarketAt p d post k a → k ∈ ks ∨ ∃ old, MarketAt p d db k old)
    (other : ∀ k, k ∉ ks → marketCreditAt p d post k = marketCreditAt p d db k)
    (delta : dexMarketCredit (dexOf (post.acctOrEmpty d)) + sumListMap (marketCreditAt p d db) ks =
      dexMarketCredit (dexOf (db.acctOrEmpty d)) + sumListMap (marketCreditAt p d post) ks) :
    MarketSums p post d := by
  classical
  obtain ⟨keys, knd, kcover, ksum⟩ := h
  let rest := keys.filter fun x => decide (x ∉ ks)
  have memK (k : Pubkey) : k ∈ ks ++ rest ↔ k ∈ ks ∨ k ∈ keys := by
    simp only [rest, List.mem_append, List.mem_filter, decide_eq_true_eq]
    by_cases hk : k ∈ ks
    · simp [hk]
    · simp [hk]
  have rnd : (ks ++ rest).Nodup := by
    refine List.nodup_append.mpr ⟨nd, knd.sublist List.filter_sublist, fun a ha b hb eq => ?_⟩
    have := (List.mem_filter.mp hb).2
    simp only [decide_eq_true_eq] at this
    exact this (eq ▸ ha)
  refine ⟨ks ++ rest, rnd, fun k a live => (memK k).mpr ?_, ?_⟩
  · exact (cover k a live).imp id fun ⟨old, hl⟩ => kcover k old hl
  · have dbSum : sumListMap (marketCreditAt p d db) (ks ++ rest) = dexMarketCredit (dexOf (db.acctOrEmpty d)) := by
      rw [← ksum]
      exact sumListMap_eq_of_zero_off _ rnd knd
        (fun k no => marketCreditAt_zero_off kcover fun mem => no ((memK k).mpr (Or.inr mem)))
        (fun k no => marketCreditAt_zero_off kcover no)
    have restEq : sumListMap (marketCreditAt p d post) rest = sumListMap (marketCreditAt p d db) rest :=
      sumListMap_congr _ _ _ fun k hk => other k (by simpa using (List.mem_filter.mp hk).2)
    rw [sumListMap_append] at dbSum ⊢
    omega
theorem sumListMap_map' {α β : Type} (f : β → Nat) (g : α → β) (L : List α) :
    sumListMap f (L.map g) = sumListMap (fun x => f (g x)) L := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map, sumListMap, ih]
theorem credit_cases {p d dk : Pubkey} {db : AccountDb} {x : Pubkey} {a : ChainAcct} (h : db.accts x = some a)
    (live : IsMktAcct p a) (e : (mktOf a).dex = dk) :
    marketCreditAt p d db x = if d = dk then mc (mktOf a) else 0 := by
  rw [credit_lookup h]
  by_cases hd : d = dk
  · subst hd
    simp only [live, e, and_self, ite_true]
    rfl
  · have ne : ¬ (mktOf a).dex = d := fun h => hd (h.symm.trans e)
    simp only [ne, hd, and_false, ite_false]
section Commit
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {sPost : SvmState}
/-- A written market stays a live market whose body is the memory read. -/
theorem mkt_post {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n) (i : Fin n)
    (mkt : Owned b i Market.size MAGIC_MARKET) (hdr : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88)
    (mp : MktPres (Market.read b.sPre (b.dataPtr i.val)) (Market.read sPost (b.dataPtr i.val))) :
    ∃ a, (commitTx c metas signers sPost).accts (b.key i) = some a ∧ IsMktAcct w.progId a ∧
      mktOf a = Market.read sPost (b.dataPtr i.val) := by
  obtain ⟨a, lookup, own, size, read⟩ := mkt.commit_read (svm_codec Market) (Nat.le_refl _) hdr
  have pm := TxBuilderAuto.readStruct b mkt.nd (svm_codec Market) mkt.fits
  change Market.read b.sPre (b.dataPtr i.val) = mktOf (b.acct i) at pm
  refine ⟨a, lookup, ⟨own.trans mkt.is.1, size.trans mkt.is.2.1, ?_⟩, read⟩
  have read' : mktOf a = Market.read sPost (b.dataPtr i.val) := read
  change (mktOf a).magic = _
  rw [read', mp.1, pm]
  exact mkt.is.2.2
/-- Op 23 commit: one DEX, two portfolios, `k` markets and one foreign context slot. -/
theorem commit_multi {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n) (k : Nat) (hk : 6 + k ≤ n)
    (i0 i1 i3 i5 : Fin n) (v0 : i0.val = 0) (v1 : i1.val = 1) (v3 : i3.val = 3) (v5 : i5.val = 5)
    (dex : Owned b i0 Dex.size MAGIC_DEX) (left : Owned b i1 PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b i3 PflOff.size MAGIC_PORTFOLIO)
    (mkt : ∀ j (hj : j < k), Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (inv : w.Inv c) (sums : MarketSums w.progId c w.dexKey)
    (mem : MemStackOr b.sPre sPost (fun x => b.inDirtySlots [i5.val] x ∨
      b.inDirtyDataSlots (i0.val :: i1.val :: i3.val :: (List.range k).map (6 + ·)) x))
    (own5 : ∃ oa, c.accts (b.key i5) = some oa ∧ oa.owner ≠ w.progId)
    (magic5 : ∀ a', (commitTx c metas signers sPost).accts (b.key i5) = some a' →
      a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET)
    (link : ∀ j, j < k → (Market.read b.sPre (b.dataPtr (6 + j))).dex = b.key i0)
    (mp : ∀ j, j < k → MktPres (Market.read b.sPre (b.dataPtr (6 + j)))
      (Market.read sPost (b.dataPtr (6 + j))))
    (delta : dexMarketCredit (Dex.read sPost (b.dataPtr i0.val)) + mSum (fun j => b.dataPtr (6 + j)) k b.sPre =
      dexMarketCredit (Dex.read b.sPre (b.dataPtr i0.val)) + mSum (fun j => b.dataPtr (6 + j)) k sPost) :
    MarketSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  classical
  let kf : Nat → Pubkey := fun j => if h : 6 + j < n then b.key ⟨6 + j, h⟩ else w.dexKey
  have hkf (j : Nat) (hj : j < k) : kf j = b.key ⟨6 + j, by omega⟩ := by
    simp only [kf, show 6 + j < n by omega, dite_true]
  have nd : ((List.range k).map kf).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {x y} hx hy ne e => by
      have hx := List.mem_range.mp hx
      have hy := List.mem_range.mp hy
      rw [hkf x hx, hkf y hy] at e
      exact b.key_ne (fun h => ne (by simpa using congrArg Fin.val h)) (mkt x hx).nd (mkt y hy).nd e)
      List.nodup_range)
  have hdr {i : Fin n} {sz : UInt64} {magic : UInt32} (o : Owned b i sz magic) (ne : i.val ≠ i5.val) :
      AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88 :=
    hdr_unchanged_of_memStackOr_dirtyDataSlots b mem o.nd (by simpa using ne)
  let D : Pubkey → Prop := fun x => x = b.key i5 ∨ x = b.key i0 ∨ x = b.key i1 ∨ x = b.key i3 ∨
    x ∈ (List.range k).map kf
  have fr := avoid_frame b.hB mem (SlotsAvoid.union
    (SlotsAvoid.of_dirtySlots (b := b) (dirty := D) (slots := [i5.val]) fun i hi =>
      Or.inl (congrArg b.key (Fin.ext (List.mem_singleton.mp hi))))
    (SlotsAvoid.of_dirtyDataSlots (b := b) (dirty := D)
      (slots := i0.val :: i1.val :: i3.val :: (List.range k).map (6 + ·)) fun i hi => by
      simp only [List.mem_cons, List.mem_map, List.mem_range] at hi
      rcases hi with e | e | e | ⟨j, hj, e⟩
      · exact Or.inr (Or.inl (congrArg b.key (Fin.ext e)))
      · exact Or.inr (Or.inr (Or.inl (congrArg b.key (Fin.ext e))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg b.key (Fin.ext e)))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, ?_⟩))))
        rw [hkf j hj]
        exact congrArg b.key (Fin.ext e)))
  have rd := (readback_of_header (b := b) ⟨dex.nd, dex.wr⟩ (hdr dex (by omega))).1
  have rl := (readback_of_header (b := b) ⟨left.nd, left.wr⟩ (hdr left (by omega))).1
  have rr := (readback_of_header (b := b) ⟨right.nd, right.wr⟩ (hdr right (by omega))).1
  have kp (x : Pubkey) (hx : x ∉ (List.range k).map kf) :
      KeyPres w.progId w.dexKey c (commitTx c metas signers sPost) x := by
    by_cases e0 : x = b.key i0
    · subst x
      exact sized dex.old rd.lookup dex.is.2.1 (rd.data_size_eq.trans dex.is.2.1) (by decide)
    by_cases e1 : x = b.key i1
    · subst x
      exact sized left.old rl.lookup left.is.2.1 (rl.data_size_eq.trans left.is.2.1) (by decide)
    by_cases e3 : x = b.key i3
    · subst x
      exact sized right.old rr.lookup right.is.2.1 (rr.data_size_eq.trans right.is.2.1) (by decide)
    by_cases e5 : x = b.key i5
    · subst x
      obtain ⟨oa, ho, hne⟩ := own5
      refine nonlive_key (fun a ha live => hne ?_) (fun a ha live => ?_)
      · cases Option.some.inj (ho.symm.trans ha)
        exact live.1
      · rcases magic5 a ha with small | magic
        · have size := live.2.1
          change a.data.size = Market.size.toNat at size
          have := (by decide : 4 ≤ Market.size.toNat)
          omega
        · exact (by decide : MAGIC_MRET ≠ MAGIC_MARKET) (magic.symm.trans live.2.2)
    exact framed fr fun h => h.elim e5 fun h => h.elim e0 fun h => h.elim e1 fun h => h.elim e3 hx
  refine marketSums_of_multi_update sums _ nd (fun x a live => ?_) (fun x hx => (kp x hx).1) ?_
  · by_cases hx : x ∈ (List.range k).map kf
    · exact Or.inl hx
    · exact Or.inr ((kp x hx).2 a live)
  rw [sumListMap_map', sumListMap_map']
  have pre (j : Nat) (hj : j < k) : marketCreditAt w.progId w.dexKey c (kf j) =
      if w.dexKey = b.key i0 then mc (Market.read b.sPre (b.dataPtr (6 + j))) else 0 := by
    have pm := TxBuilderAuto.readStruct b (mkt j hj).nd (svm_codec Market) (mkt j hj).fits
    change Market.read b.sPre (b.dataPtr (6 + j)) = mktOf (b.acct ⟨6 + j, by omega⟩) at pm
    rw [hkf j hj, credit_cases (mkt j hj).old ⟨(mkt j hj).is.1, (mkt j hj).is.2.1, (mkt j hj).is.2.2⟩
      (pm ▸ link j hj), pm]
  have post (j : Nat) (hj : j < k) : marketCreditAt w.progId w.dexKey (commitTx c metas signers sPost) (kf j) =
      if w.dexKey = b.key i0 then mc (Market.read sPost (b.dataPtr (6 + j))) else 0 := by
    obtain ⟨a, lookup, live, read⟩ := mkt_post b ⟨6 + j, by omega⟩ (mkt j hj)
      (hdr (mkt j hj) (by
        simp only [v5]
        omega)) (mp j hj)
    have dexEq : (mktOf a).dex = b.key i0 := by
      rw [read, (mp j hj).2.1]
      exact link j hj
    rw [hkf j hj, credit_cases lookup live dexEq, read]
  rw [sumListMap_congr _ _ _ fun j hj => pre j (List.mem_range.mp hj),
    sumListMap_congr _ (fun j => if w.dexKey = b.key i0 then mc (Market.read sPost (b.dataPtr (6 + j))) else 0) _
      fun j hj => post j (List.mem_range.mp hj)]
  by_cases eq : w.dexKey = b.key i0
  · have readD : dexOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i0)) =
        Dex.read sPost (b.dataPtr i0.val) := rd.readStruct (svm_codec Dex)
      (by simpa only [dex.is.2.1] using Nat.le_refl Dex.size.toNat)
    have pd := TxBuilderAuto.readStruct b dex.nd (svm_codec Dex) dex.fits
    change Dex.read b.sPre (b.dataPtr i0.val) = dexOf (b.acct i0) at pd
    rw [eq, readD, show c.acctOrEmpty (b.key i0) = b.acct i0 from AgaveAuto.acctOrEmpty_eq_of_lookup dex.old, ← pd]
    simp only [← eq, ite_true]
    exact delta
  · have nD : ¬ D w.dexKey := by
      rintro (e | e | e | e | e)
      · obtain ⟨oa, ho, hne⟩ := own5
        obtain ⟨da, _, hda, live, _⟩ := inv
        cases Option.some.inj (ho.symm.trans (e ▸ hda))
        exact hne live.1
      · exact eq e
      · exact TypedChainSums.Transport.key_ne_dex b i1 inv left.old (left.is.2.1 ▸ by decide) e
      · exact TypedChainSums.Transport.key_ne_dex b i3 inv right.old (right.is.2.1 ▸ by decide) e
      · obtain ⟨j, hj, e⟩ := List.mem_map.mp e
        have hj := List.mem_range.mp hj
        rw [hkf j hj] at e
        exact TypedChainSums.Transport.key_ne_dex b ⟨6 + j, by omega⟩ inv (mkt j hj).old
          ((mkt j hj).is.2.1 ▸ by decide) e.symm
    obtain ⟨da, _, hda, _⟩ := inv
    obtain ⟨da', hp, _, bytes⟩ := fr.present _ _ nD hda
    simp only [eq, ite_false, Chain.acctOrEmpty, hp, hda, dexOf, bytes]
@[local svm_symexec_rule]
theorem step_kernelClock {α : Type} {k : UInt64 → SolanaM α} {r : α} {s s' : SvmState}
    (room : StackRoom s 41) (h : (Percolator.Core.Kernels.getClockSlot >>= k) s = .ok r s') :
    ∃ mid, mid.cpiHandler = s.cpiHandler ∧ mid.callerProgramId = s.callerProgramId ∧
      SymExec.SymFrame (fun _ => False) s mid ∧ StackStep s mid 40 ∧ k s.slot mid = .ok r s' := by
  obtain ⟨slot, mid, clock, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, stack, mem, slotEq⟩ := getClockSlot_stepB room clock
  have run := (kernelClock_iff ..).mp clock
  exact ⟨mid, SvmMetaPres.getClockSlot.cpiHandler run, SvmMetaPres.getClockSlot.callerProgramId run,
    ⟨mem, stack.2, slotEq⟩, stack, rest⟩
theorem op23_setup' {α : Type} {s t : SvmState} {r : α} {k8 : UInt8} {lp a0 a1 a2 seq : Ptr}
    {f : Ptr → Ptr → Ptr → SolanaM α} (hSp : s.stackSp = STACK_MEM_HI)
    (h : (do
      let curSlot ← Core.Kernels.getClockSlot
      let mktArr ← stackAlloc 64
      let reqBuf ← stackAlloc 416
      let ctxBuf ← stackAlloc 56
      storeU8 reqBuf 0 2
      storeU8 reqBuf 1 k8
      storeU64 reqBuf 8 (← PortfolioHeader.get_capital lp)
      storeU64 reqBuf 16 curSlot
      storeU64 reqBuf 24 seq
      storeU64 ctxBuf 0 a0
      storeU64 ctxBuf 8 a1
      storeU64 ctxBuf 16 a2
      storeU64 ctxBuf 24 mktArr
      storeU64 ctxBuf 32 reqBuf
      storeU64 ctxBuf 40 k8.toUInt64
      storeU64 ctxBuf 48 curSlot
      f mktArr reqBuf ctxBuf) s = .ok r t) :
    ∃ mktArr reqBuf ctxBuf u, f mktArr reqBuf ctxBuf u = .ok r t ∧
      u.stackSp = ctxBuf ∧ u.cpiHandler = s.cpiHandler ∧
      STACK_MEM_HI.toNat - 576 ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 56 ≤ reqBuf.toNat ∧
      reqBuf.toNat + 416 ≤ mktArr.toNat ∧ mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat ∧
      MemBelowBoundOr STACK_MEM_HI.toNat s u (fun _ => False) ∧ u.readU8 (reqBuf + 0) = 2 ∧
      u.readU64 (ctxBuf + 0) = a0 ∧ u.readU64 (ctxBuf + 8) = a1 ∧ u.readU64 (ctxBuf + 24) = mktArr ∧
      u.readU64 (ctxBuf + 32) = reqBuf ∧ u.readU64 (ctxBuf + 40) = k8.toUInt64 := by
  have hRoom : StackRoom s 576 := by
    rw [StackRoom, hSp]
    decide
  svm_symexec h
  have hsp : s₁₆.stackSp = ctxBuf ∧ s₁₆.cpiHandler = s₁.cpiHandler := by
    subst_vars
    exact ⟨rfl, rfl⟩
  refine ⟨mktArr, reqBuf, ctxBuf, s₁₆, h, hsp.1, hsp.2.trans hgetClockSlot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · rw [← hSp]
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  all_goals try svm_frame_close
  all_goals
    have e2 : s₂.stackSp.toNat = mktArr.toNat := congrArg (fun t => t.stackSp.toNat) hs₂
    have e3 : s₃.stackSp.toNat = reqBuf.toNat := congrArg (fun t => t.stackSp.toNat) hs₃
    have h1 := hSp ▸ hF₁.spLe
    have h2 := hstack.1
    rw [hsp.1, hSp] at h2
    omega
/-- Op 23 (`tradeWithMatcher`) preserves the market-credit sum: every settled leg is `MktDelta`-exact,
the `k ≤ 8` legs' markets are distinct trailing slots, and the CPI context slot is never a market. -/
theorem tradeWithMatcher_preserves_marketSums (w : TypedWorld) {hCpi : VerifyCpiHandler} (inv : w.Inv c)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (sums : MarketSums w.progId c w.dexKey)
    (run : LiveOp.tradeWithMatcher.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) =
      .ok () sPost) :
    MarketSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  have hRun : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) =
    .ok () sPost := run
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix w.progId hCpi) ACC_MEM_LO
      (fullBundle hB w.progId).specs (UInt64.ofNat ix.size) := (fullBundle hB w.progId).validInputWithCpi hCpi
  have hSpLen : (fullBundle hB w.progId).specs.length = metas.length := txAccSpecs_length c metas signers
  unfold handleTradeWithMatcher at hRun
  svm_symexec hRun
  cases valid.parseIxOnly_valid.symm.trans hparse
  unfold TradeWithMatcherPrefixAccs.unpack unpack6 at hRun
  rw [bind_assoc] at hRun
  svm_peel_prefix hRun with valid
  dsimp only at hRun hreq_1 hreq_2
  svm_symexec hRun 32 using [pubkeyIsZero]
  cases (valid.nextCursor_at (by omega)).symm.trans hcursor
  generalize (serializeTxWithCpi c metas signers ix w.progId hCpi).readU8
    (afterAccsPtr ACC_MEM_LO (fullBundle hB w.progId).specs + 8 + 1) = k8 at hreq_1 hreq_2 hreq_6 hRun
  simp only [serializeTxWithCpi_readU8, serializeTxWithCpi_readU32, serializeTxWithCpi_readU64,
    serializeTxWithCpi_readPubkey, serializeTxWithCpi_accOwner, serializeTxWithCpi_mem] at *
  have hk1Nat : 1 ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hreq_1.1
  have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have hB1 := hB.1
  have hNLe := UInt64.le_iff_toNat_le.mp hreq_2
  simp only [hSpLen, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at hNLe
  have hMLen : 6 + k8.toUInt64.toNat ≤ metas.length := by omega
  let programSlot : Fin metas.length := ⟨4, by omega⟩
  let contextSlot : Fin metas.length := ⟨5, by omega⟩
  let b := fullBundle hB w.progId
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB w.progId i.isLt (s := b.sPre) fun _ _ => rfl
  have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    .of_checks (canonical ⟨0, by omega⟩ h_nd_0) (by decide) hrequireWritable howned howned_1 howned_2
  have taker : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨1, by omega⟩ h_nd_1) (by decide) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
  have lp : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨3, by omega⟩ h_nd_3) (by decide) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
  have hNd4 := canonical programSlot h_nd_4
  have hNd5 := canonical contextSlot h_nd_5
  have hProg4Ne : b.key programSlot ≠ w.progId := fun hEq =>
    hkeyNe_1 ((b.lift_read_keyPtr hNd4).trans (hEq.trans b.lift_progId.symm))
  obtain ⟨h5Ge, h5NW, hI5⟩ := b.slot_info hNd5
  have hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ (b.acct contextSlot).data.size := by
    have fit : _ ≤ (UInt64.ofNat (b.acct contextSlot).data.size).toNat :=
      UInt64.le_iff_toNat_le.mp (hI5.2.2.2.2.1 ▸ hreq_6)
    u64_arith
  obtain ⟨mcAcct, hMcSome⟩ : ∃ a, c.accts (b.key contextSlot) = some a :=
    Option.ne_none_iff_exists'.mp fun h => by simp [TxSlotBundle.acct, Chain.acctOrEmpty, h] at hMcSz
  dsimp only [contextSlot] at h5Ge h5NW hMcSz
  have hMcOwnEq : mcAcct.owner = b.key programSlot := by
    rw [← show b.acct contextSlot = mcAcct from AgaveAuto.acctOrEmpty_eq_of_lookup hMcSome, ← hI5.2.2.1,
      ← b.lift_read_keyPtr hNd4]
    exact hkey_4
  rw [hSpLen] at hRun
  -- Middle: clock, request/context buffers, `prepMatcherOffersLoop_spec`, `matcherCall_spec`.
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨mktArr, reqBuf, ctxBuf, sBefore, hBody, hBefSp, hBefHdl, hCtxLo, hCtxReq, hReqMkt, hMktHi,
    hBefMem, hReq, hBefC0, hBefC1, hBefC3, hBefC4, hBefC5⟩ := op23_setup' (h := hRun) rfl
  obtain ⟨afterMkts, sPrepCpi, hPrep, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨hPrepSp, hPrepHdl, hPrepOut, rfl, hPrepMkts⟩ :=
    prepMatcherOffersLoop_spec hB w.progId (i := 0) (k := k8.toUInt64) (Nat.zero_le _) hk8Nat hMLen
      hCtxReq hReqMkt hMktHi (fun x hx => hBefMem x (not_or_intro (by omega) id)) hBefC1 hBefC3 hBefC4 hBefC5 hPrep
  have hPSp := congrArg UInt64.toNat (hPrepSp.trans hBefSp)
  have hPrepMem : MemStackOr b.sPre sPrepCpi (b.inDirtySlots []) :=
    fun x hx => (hPrepOut x (.inr (.inl (Nat.le_trans hMktHi (Nat.le_of_not_lt fun h => hx (Or.inl h)))))).trans
      (hBefMem x fun h => hx (h.imp_right False.elim))
  have hPrepReq : sPrepCpi.mem reqBuf = 2 :=
    (hPrepOut _ (Or.inl (by omega))).trans (by simpa only [SvmState.readU8, UInt64.add_zero] using hReq)
  obtain ⟨afterCpi, hTail, hCpiWit, hCpiSp', hAfterMem, hAfterStack, hNotSpl⟩ : ∃ sAfter,
      (_ : SolanaM Unit) sAfter = .ok () sPost ∧
      ((∃ extra : AccountView, cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) extra (b.slotPtr 3) reqBuf
          (((32 + k8.toUInt64 * 48) <<< 8) ||| 3) sPrepCpi = .ok () sAfter) ∨
        cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) 0 0 reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 1) sPrepCpi =
          .ok () sAfter) ∧
      sAfter.stackSp = sPrepCpi.stackSp - 256 ∧ MemStackOr b.sPre sAfter (b.inDirtySlots [5]) ∧
      (∀ p len, CallerStackWindow sPrepCpi p len → AccMemUnchanged sPrepCpi sAfter p len) ∧
      b.key programSlot ≠ splTokenProgId := by
    rcases TypedTradeAndLiqSpecs.ifRun hBody with ⟨hExtra, hBody⟩ | ⟨_, hBody⟩
    · svm_symexec hBody using [@isNonDupAcc]
      obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      have h6k := UInt64.le_iff_toNat_le.mp hExtra
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at h6k
      refine ⟨sAfter, hJp, Or.inl ⟨_, hBr⟩, ?_⟩
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_three] at hBr
      have hNdExtra := nonDup_of_marker_above hB w.progId (j := 6 + k8.toUInt64.toNat) (by omega)
        (fun x hx => hPrepMem x (by
          rintro (hStk | ⟨j, hjM, _, _⟩)
          · omega
          · cases hjM)) (by assumption)
      exact matcherCall_spec programSlot contextSlot ⟨6 + k8.toUInt64.toNat, by omega⟩ ⟨3, by omega⟩
        (Or.inr ⟨rfl, ⟨hNdExtra, rfl⟩, lp.nd, rfl⟩) hNd4 hNd5 hPol (hPrepHdl.trans hBefHdl) (by omega) (by omega)
        (by omega) hPrepReq (packedLen_pos hk8Nat (by decide)) hPrepMem hBr
    · obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      refine ⟨sAfter, hJp, Or.inr hBr, ?_⟩
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_single] at hBr
      exact matcherCall_spec programSlot contextSlot contextSlot contextSlot (Or.inl rfl) hNd4 hNd5 hPol
        (hPrepHdl.trans hBefHdl) (by omega) (by omega) (by omega) hPrepReq (packedLen_pos hk8Nat (by decide))
        hPrepMem hBr
  -- Tail: header validation, fresh context/args setup, settlement loop, frame lifting to `sPre`.
  have hAfterSpN : afterCpi.stackSp.toNat + 256 = ctxBuf.toNat := by
    have : (256 : UInt64).toNat = 256 := rfl
    rw [hCpiSp', hPrepSp, hBefSp, u64_sub_toNat_noWrap (by omega)]
    omega
  obtain ⟨hMag, hStat, hSeq, argsBuf, settlePre, hTail, hSettleSp, hArgsCtx, hSettleStack, hSettleC1, hSettleC3,
    hSettleC4⟩ := op23_tail ⟨by omega, by omega⟩ hAfterSpN (by omega) hTail
  have hSettleMemPre : MemStackOr b.sPre settlePre (b.inDirtySlots [5]) :=
    AgaveAuto.CpiFrame.append hAfterMem (hSettleStack.to_memStackOr (by omega))
  have hSettleMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
      settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j) := fun j hj => by
    have hmb := u64_add_ofNat_toNat_noWrap (a := mktArr) (k := j * 8) (by omega)
    refine (readU64_eq_of_mem_agree (by omega) fun x hx => ?_).trans (hPrepMkts j (Nat.zero_le _) hj).2.1
    unfold inSpanNat at hx
    exact (hSettleStack x (not_or_intro (by omega) id)).trans
      (hAfterStack mktArr 64 ⟨by omega, hMktHi⟩ x (show inSpanNat mktArr 64 x from ⟨by omega, by omega⟩)).symm
  have h5DP : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  obtain ⟨hDOut, hP1Out, hP3Out, hMktsOut, hLoopMem, _, hImTrace⟩ :=
    settleMatcherOffersLoop_spec_full b (i := 0) (k := k8.toUInt64) (s := settlePre)
      (Nat.zero_le _) hk8Nat hMLen
      (by omega) (by omega) hMktHi
      (show (8 - 0) * 3368 ≤ _ by omega) (by omega)
      hSettleC1 hSettleC3 hSettleC4
      dex taker lp
      (fun j hj =>
        have ⟨_, _, market⟩ := hPrepMkts j (Nat.zero_le _) hj
        market) (fun j _ => hSettleMktArr j)
      hTail
  have hLoopStack := MemBelowBoundOr.to_memStackOr (by omega) hLoopMem
  have hMcEnd (x : Ptr) (hx : inSpanNat (b.dataPtr 5) (16 + k8.toUInt64.toNat * 16) x) :
      sPost.mem x = afterCpi.mem x :=
    (cleanSlotData _ (hLoopStack.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) hNd5
      (by simp +arith [contextSlot]) hMcSz hx).trans
        (hSettleStack x (not_or_intro (Nat.not_lt.mpr (Nat.le_trans (by omega) hx.1)) id))
  have same {j : Fin metas.length} {size : UInt64} {magic : UInt32} (o : Owned b j size magic) (hne : j.val ≠ 5) :
      AccMemUnchanged b.sPre settlePre (b.dataPtr j.val) size :=
    fun _ hx => (cleanSlotData _ hSettleMemPre o.nd (by simpa using hne) o.fits hx).symm
  have dv := owned_valid dex
  have hDPreEq := Dex.read_eq_of_mem_agree dv (same dex (show 0 ≠ 5 by decide))
  have hSlot5Magic : ∀ a', (commitTx c metas signers sPost).accts (b.key contextSlot) = some a' →
      a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET := by
    refine fun a' hCommit5 => (Nat.lt_or_ge _ 4).imp id fun hGe4 => ?_
    have byte (off : Nat) (lt : off < 4) := commitTx_slot_readU8 c metas signers sPost (j := 5) (by omega) rfl
      (b.hNonDup contextSlot hNd5) (hI5.2.2.2.2.2.2.1.mp hrequireWritable_3) hCommit5 off (by omega)
    have four : (4 : UInt64).toNat = 4 := rfl
    have valid : SpanValid (b.dataPtr 5) 4 := ⟨by omega, by omega⟩
    refine (rb_u32_of_mem (s := afterCpi) (off := 0) (sz := 4) (fun off lt => ?_) valid (by decide)).trans hMag
    have at_ := u64_add_ofNat_toNat_noWrap (a := b.dataPtr 5) (k := off) (by omega)
    exact (byte off lt).trans (hMcEnd (b.dataPtr 5 + UInt64.ofNat off) ⟨by omega, by omega⟩)
  have hdk : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr 0)).toNat ∧
      (AccountView.keyPtr (b.slotPtr 0)).toNat + 32 ≤ 2 ^ 64 := by
    obtain ⟨hGe0, hNW0, -⟩ := b.slot_info (i := ⟨0, by omega⟩) dex.nd
    have hGe : ACC_MEM_LO.toNat ≤ (b.slotPtr 0).toNat := hGe0
    have hNW : (b.slotPtr 0).toNat + 88 + (b.acct ⟨0, by omega⟩).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hNW0
    have hOff : ABI.accKeyOffset.toNat = 8 := rfl
    have e : (AccountView.keyPtr (b.slotPtr 0)).toNat = (b.slotPtr 0).toNat + 8 := by
      unfold AccountView.keyPtr
      rw [u64_add_toNat_noWrap (by omega), hOff]
    omega
  have k0 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = b.key ⟨0, by omega⟩ :=
    b.lift_read_keyPtr (i := ⟨0, by omega⟩) dex.nd
  have link := prepLink hB w.progId (i := 0) hk8Nat hMLen hCtxReq hReqMkt hMktHi
    (fun x hx => hBefMem x (not_or_intro (by omega) id)) hBefC0 hBefC1 hBefC3 hBefC4 hBefC5 hdk hPrep
  have mkts (j : Nat) (hj : j < k8.toUInt64.toNat) : Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET :=
    (hPrepMkts j (Nat.zero_le _) hj).2.2
  have loop := settleDelta b (i := 0) (k := k8.toUInt64) (s := settlePre) (Nat.zero_le _) hk8Nat hMLen
    (by omega) (by omega) hMktHi (show (8 - 0) * 3368 ≤ _ by omega) (by omega) hSettleC1 hSettleC3 hSettleC4
    dex taker lp mkts (fun j _ => hSettleMktArr j) hTail
  have sameM (j : Nat) (hj : j < k8.toUInt64.toNat) :
      Market.read settlePre (b.dataPtr (6 + j)) = Market.read b.sPre (b.dataPtr (6 + j)) := by
    have ov := owned_valid (mkts j hj)
    have sm := same (mkts j hj) (show 6 + j ≠ 5 by omega)
    exact Market.read_eq_of_mem_agree ov sm
  have sums_eq : mSum (fun j => b.dataPtr (6 + j)) k8.toUInt64.toNat settlePre =
      mSum (fun j => b.dataPtr (6 + j)) k8.toUInt64.toNat b.sPre :=
    sumListMap_congr _ _ _ fun j hj => by rw [sameM j (List.mem_range.mp hj)]
  rw [sums_eq, hDPreEq] at loop
  exact commit_multi (sPost := sPost) b k8.toUInt64.toNat (by omega) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩
    contextSlot rfl rfl rfl rfl dex taker lp mkts inv sums (hSettleMemPre.trans_union hLoopStack)
    ⟨mcAcct, hMcSome, hMcOwnEq ▸ hProg4Ne⟩ hSlot5Magic (fun j hj => (link j (Nat.zero_le _) hj).trans k0)
    (fun j hj => (sameM j hj) ▸ hMktsOut j hj) loop
end Commit
end Percolator.Verify.TypedMarketSumsT4
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketSumsT4."
