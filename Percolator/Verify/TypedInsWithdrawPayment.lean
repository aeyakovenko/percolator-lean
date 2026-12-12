import Percolator.Verify.TypedInsWithdrawExists
/-! Payment closure for `InsuranceModule.handleWithdrawK` (#82): in committed CPI mode the SPL-owned vault/dest
    balances and the Core-owned market cash bucket read back from the callee proposal, and the read-only
    pool PDA (`w = 0`) is untouched by the CPI. -/
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep TxBuilderAuto LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedInsCpiForward Percolator.Verify.TypedInsWithdrawExists
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)

namespace Percolator.Verify.TypedInsWithdrawPayment

/-- Committed mode copies every byte of a writable account's original data window, whatever its owner. -/
theorem committed_addr_writable {mem prop : Ptr → UInt8} {inv : CpiInvocation} {info : CpiAccountInfo} {x : Ptr}
    (hMem : info ∈ inv.infos) (hWrt : cpiMetaAllowsWrite mem inv info = true)
    (nw : info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hLenMax : info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) (hIn : x - info.dataPtr < info.dataLen) :
    cpiAddrWritable mem prop inv x .committed = true := by
  unfold cpiAddrWritable
  refine List.any_eq_true.mpr ⟨info, hMem, ?_⟩
  have hCapGe : info.dataLen ≤ cpiCappedDataLen info.dataLen (memReadU64 prop (info.infoPtr + 16)) := by
    unfold cpiCappedDataLen
    split
    · rename_i hgt
      split
      · exact UInt64.le_of_lt hgt
      · refine UInt64.le_iff_toNat_le.mpr ?_
        rw [u64_add_toNat_noWrap nw]
        omega
    · exact UInt64.le_refl _
  have hLe : info.dataLen ≤ cpiWritebackDataLen info.dataLen (memReadU64 prop (info.infoPtr + 16)) := by
    unfold cpiWritebackDataLen
    split
    · exact hCapGe
    · exact hLenMax
  unfold cpiAccountWritable cpiWriteWindowOf
  have hc : (CpiWritebackMode.committed == CpiWritebackMode.committed) = true := rfl
  simp [hWrt, CpiWriteWindow.contains, hc, UInt64.lt_of_lt_of_le hIn hLe]

/-- Committed post-call `UInt64` on a resolved writable view (any owner) equals the callee's proposal. -/
theorem committed_view_u64 {s u t : SvmState} {call : CpiCallArgs} {program b : AccountView} {ix : LeanSVM.ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} {reserve i : Nat} {w sg : UInt8} {infoPtr off : Ptr}
    (spec : CpiForwardSpec s u t call program ix entries views reserve)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (wb : AccWindow b) (windows : ∀ v ∈ views, AccWindow v)
    (idx : (expectedCpiMetasList entries)[i]? = some (expectedCpiMeta b w sg))
    (found : resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s call.infosPtr views) (accKey s b) =
      some (expectedCpiInfo s infoPtr b))
    (wnz : w ≠ 0) (com : cpiModeOf u (call.inv u) = .committed)
    (span : b.dataPtr.toNat + (s.readU64 (b + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat <
      2 ^ 64) (lenMax : s.readU64 (b + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (fit : off.toNat + 8 ≤ (s.readU64 (b + ABI.accDataLenOffset)).toNat) :
    t.readU64 (b.dataPtr + off) = memReadU64 (proposal call u) (b.dataPtr + off) := by
  have idxDec : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[i]? =
      some (expectedCpiMeta b w sg) := by rw [spec.wire.metas, idx]
  obtain ⟨info, hFound, rights⟩ := resolveMeta spec.ok.privileges idxDec
  have lk := spec.wire.lookup_window hi wb windows idx
  rw [found, hFound] at lk
  obtain rfl := Option.some.inj lk
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have pOff : (b.dataPtr + off).toNat = b.dataPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  rw [memReadU64_eq_readU64 { SvmState.empty with mem := proposal call u }]
  refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
  rw [spec.ok.writeback x]
  have hAdd : cpiAddrWritable u.mem (proposal call u) (call.inv u) x (cpiModeOf u (call.inv u)) = true := by
    rw [com]
    have hl : (expectedCpiInfo s infoPtr b).dataLen = s.readU64 (b + ABI.accDataLenOffset) := rfl
    have hd : (expectedCpiInfo s infoPtr b).dataPtr = b.dataPtr := rfl
    have nw : (expectedCpiInfo s infoPtr b).dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
      rw [hl]
      omega
    have lm : (expectedCpiInfo s infoPtr b).dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
      rw [hl]
      exact lenMax
    refine committed_addr_writable rights.member (rights.writeAllowed (bne_iff_ne.mpr wnz)) nw lm ?_
    unfold inSpan at hx
    have hLe : b.dataPtr ≤ x := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [hd, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le x b.dataPtr hLe, hl]
    omega
  simp only [hAdd, ite_true]

theorem infoMember {s : SvmState} {info : CpiAccountInfo} (p : Ptr) (views : List AccountView)
    (bound : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat) (member : info ∈ expectedCpiInfosList s p views) :
    ∃ a ∈ views, info = expectedCpiInfo s info.infoPtr a ∧ info.infoPtr.toNat + 24 ≤ STACK_MEM_HI.toNat := by
  induction views generalizing p with
  | nil => contradiction
  | cons a rest ih =>
    simp only [List.length_cons, Nat.mul_succ] at bound
    have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h56 : (56 : UInt64).toNat = 56 := rfl
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨a, List.mem_cons_self, rfl, by
        dsimp only [expectedCpiInfo]
        omega⟩
    · have addr : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by omega)
      obtain ⟨b, hb, fields⟩ := ih (p + 56) (by omega) tail
      exact ⟨b, List.mem_cons_of_mem _ hb, fields⟩

/-- `CpiInvokeSpec.preserve_account_span` where a view may also be excluded because its CPI meta is read-only. -/
theorem preserve_span_meta {s u t : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView} {k : Nat} {p len : Ptr}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (frame : AccountFrameAuto.StepFrame (writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (live : s.stackSp.toNat ≤ p.toNat)
    (pHi : STACK_MEM_HI.toNat ≤ p.toNat) (mems : ∀ a ∈ views, inAccMem a 88)
    (disj : ∀ a ∈ views, (∀ ip, cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo s ip a) = false) ∨
      SplTokenSpecs.accCallerWritable s a = false ∨
      (a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat <
          2 ^ 64 ∧ (p.toNat + len.toNat ≤ a.toNat ∨
        a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤
          p.toNat))) :
    AccMemUnchanged s t p len := by
  apply wire.preserve frame live
  intro info hmem x hx
  obtain ⟨a, ha, hEq, hip⟩ := infoMember call.infosPtr views wire.infosEnd hmem
  rw [hEq]
  have hxHi : STACK_MEM_HI.toNat ≤ x.toNat := by
    unfold inSpan at hx
    omega
  have wa := AccWindow.of_inAccMem (mems a ha)
  rcases disj a ha with mro | ro | ⟨bLim, side⟩
  · unfold cpiAccountWritable cpiWriteWindowOf
    simp [mro]
  · refine cpiAccountWritable_false_of_disjoint hip hxHi wa (cpiModeOf u (call.inv u)) (Or.inl ?_)
    have hCpiPriv := SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := s) (sPrep := u)
      (acc := a) (info := expectedCpiInfo s info.infoPtr a) rfl rfl wa.1
      (by omega) fun y hy => wire.above y (Nat.le_trans hi hy)
    change (cpiCallerPrivileges u.callerSlotPrivileges u.mem (expectedCpiInfo s info.infoPtr a)).2 = false
    rw [wire.privileges, hCpiPriv, ro]
  · refine cpiAccountWritable_false_of_disjoint hip hxHi wa (cpiModeOf u (call.inv u)) (Or.inr ?_)
    rcases side with hBelow | hAbove
    · unfold inSpan at hx
      exact AccWindow.disjoint_below (mems a ha) (Nat.lt_of_lt_of_le (by omega) hBelow) bLim _
    · unfold inSpan at hx
      exact AccWindow.disjoint_above (mems a ha) bLim (Nat.le_trans hAbove (by omega)) _

/-- The pool PDA is passed read-only (`w = 0`): no decoded CPI meta grants write access to its account. -/
theorem pool_meta_ro {s u : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : LeanSVM.ByteSlice}
    {dex mkt pool destTok mint vault tokProg : AccountView}
    (wire : CpiInvokeSpec s u call program ix (withdrawEntries dex mkt pool destTok mint vault tokProg)
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ v ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow v)
    (nodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey s)).Nodup) (ip : Ptr) :
    cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo s ip pool) = false := by
  have key : ∀ a, AccWindow a → accKey u a = accKey s a := fun a ⟨lo, nw⟩ => by
    have addr : a.keyPtr.toNat = a.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) fun x hx =>
      wire.above x (Nat.le_trans hi (Nat.le_trans lo (Nat.le_trans (Nat.le_add_right _ 8) (addr ▸ hx.1))))
  have ne : ∀ a, AccWindow a → accKey s pool ≠ accKey s a → memEq32 u.mem pool.keyPtr a.keyPtr = false :=
    fun a wa h => by
      cases hh : memEq32 u.mem pool.keyPtr a.keyPtr
      · rfl
      · exact absurd (by
          rw [← key pool (windows pool (by simp)), ← key a wa]
          exact (memEq32_iff_memReadPubkey ..).mp hh) h
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at nodup
  obtain ⟨⟨-, d2, -⟩, ⟨m2, -⟩, ⟨p1, p2, p3, p4⟩, -⟩ := nodup
  unfold cpiMetaAllowsWrite
  split
  · rfl
  · rw [wire.metas]
    simp only [withdrawEntries, expectedCpiMetasList, expectedCpiMeta, List.any_cons, List.any_nil, expectedCpiInfo,
      ne dex (windows _ (by simp)) (Ne.symm d2), ne mkt (windows _ (by simp)) (Ne.symm m2),
      ne destTok (windows _ (by simp)) p1, ne mint (windows _ (by simp)) p2, ne vault (windows _ (by simp)) p3,
      ne tokProg (windows _ (by simp)) p4]
    simp

/-- Every view of a key-distinct slot list resolves to its own `expectedCpiInfo`. -/
theorem resolve_mem {s : SvmState} (views : List AccountView) (p : Ptr) (nodup : (views.map (accKey s)).Nodup)
    {a : AccountView} (ha : a ∈ views) :
    ∃ q, resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s p views) (accKey s a) =
      some (expectedCpiInfo s q a) := by
  induction views generalizing p with
  | nil => cases ha
  | cons b rest ih =>
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp ha with rfl | tl
    · refine ⟨p, ?_⟩
      have hb : @BEq.beq Pubkey instBEqOfDecidableEq (cpiInfoKey s.mem (expectedCpiInfo s p a)) (accKey s a) =
          true := @beq_self_eq_true Pubkey instBEqOfDecidableEq _ _
      unfold resolveKey expectedCpiInfosList List.find?
      rw [hb]
    · obtain ⟨q, hq⟩ := ih (p + 56) nodup.2 tl
      refine ⟨q, ?_⟩
      have hb : @BEq.beq Pubkey instBEqOfDecidableEq (cpiInfoKey s.mem (expectedCpiInfo s p b)) (accKey s a) =
          false := @beq_false_of_ne Pubkey instBEqOfDecidableEq _ _ _
        (fun h => nodup.1 (List.mem_map.mpr ⟨a, tl, h.symm⟩))
      unfold resolveKey at hq ⊢
      unfold expectedCpiInfosList List.find?
      rw [hb]
      exact hq

/-- The marshalled withdraw layout at caller state `P`. -/
abbrev WL (P : SvmState) (dex mkt pool destTok mint vault tokProg : AccountView) : CpiBufLayout :=
  withdrawLayout P.stackSp dex mkt pool destTok mint vault tokProg

/-- Core's withdraw payment contract on the callee proposal, for the exact marshalled invocation: the vault is
    debited, the destination credited and the market cash bucket (`insurance`/`buffer`) debited by `payout`. -/
def PayContract (kind : UInt8) (P : SvmState) (percProg dex mkt pool destTok mint vault tokProg : AccountView)
    (payout : UInt64) : Prop :=
  ∀ u prop, CpiInvokeSpec P u (WL P dex mkt pool destTok mint vault tokProg).call percProg
      ⟨P.stackSp - 736 + 544, 9⟩ (WL P dex mkt pool destTok mint vault tokProg).entries
      (WL P dex mkt pool destTok mint vault tokProg).views →
    memReadBytes u.mem ((WL P dex mkt pool destTok mint vault tokProg).call.inv u).dataPtr 9 =
      [poolWithdrawOp kind] ++ u64ToLeBytes payout →
    P.cpiHandler u.mem ((WL P dex mkt pool destTok mint vault tokProg).call.inv u) = (0, prop) →
    memReadU64 prop (AccountView.dataPtr vault + SPL_TOKEN_AMOUNT_OFF) =
        memReadU64 u.mem (AccountView.dataPtr vault + SPL_TOKEN_AMOUNT_OFF) - payout ∧
      memReadU64 prop (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) =
        memReadU64 u.mem (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) + payout ∧
      memReadU64 prop (AccountView.dataPtr mkt + poolCashOff kind) =
        memReadU64 u.mem (AccountView.dataPtr mkt + poolCashOff kind) - payout

/-- Account geometry at the caller state that the committed writeback readback needs. -/
structure PayFacts (kind : UInt8) (P : SvmState) (dex mkt pool destTok mint vault tokProg : AccountView) : Prop where
  lens : ∀ b ∈ [vault, destTok, mkt], b.dataPtr.toNat + (P.readU64 (b + ABI.accDataLenOffset)).toNat +
    MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧ P.readU64 (b + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN
  vFit : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (P.readU64 (vault + ABI.accDataLenOffset)).toNat
  dFit : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (P.readU64 (destTok + ABI.accDataLenOffset)).toNat
  mFit : (poolCashOff kind).toNat + 8 ≤ (P.readU64 (mkt + ABI.accDataLenOffset)).toNat
  poolOut : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg], SplTokenSpecs.accCallerWritable P a = false ∨
    (a.dataPtr.toNat + (P.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      ((pool.dataPtr + InsPoolOff.totalShares).toNat + 8 ≤ a.toNat ∨
        a.dataPtr.toNat + (P.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤
          (pool.dataPtr + InsPoolOff.totalShares).toNat))

/-- Committed-mode readback of the forwarded Core withdraw CPI: SPL vault/dest balances and the market cash
    bucket follow the contract, and the read-only pool `totalShares` is untouched. -/
theorem payment_readback {kind : UInt8} {P u t : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {payout : UInt64}
    (spec : CpiForwardSpec P u t (WL P dex mkt pool destTok mint vault tokProg).call percProg
      ⟨P.stackSp - 736 + 544, 9⟩ (WL P dex mkt pool destTok mint vault tokProg).entries
      (WL P dex mkt pool destTok mint vault tokProg).views 736)
    (bytes : memReadBytes u.mem ((WL P dex mkt pool destTok mint vault tokProg).call.inv u).dataPtr 9 =
      [poolWithdrawOp kind] ++ u64ToLeBytes payout)
    (hi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88)
    (nodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey P)).Nodup)
    (F : PayFacts kind P dex mkt pool destTok mint vault tokProg)
    (C : PayContract kind P percProg dex mkt pool destTok mint vault tokProg payout)
    (hp : inAccMem (pool.dataPtr + InsPoolOff.totalShares) 8)
    (com : cpiModeOf u ((WL P dex mkt pool destTok mint vault tokProg).call.inv u) = .committed) :
    t.readU64 (vault.dataPtr + SPL_TOKEN_AMOUNT_OFF) = P.readU64 (vault.dataPtr + SPL_TOKEN_AMOUNT_OFF) - payout ∧
    t.readU64 (destTok.dataPtr + SPL_TOKEN_AMOUNT_OFF) = P.readU64 (destTok.dataPtr + SPL_TOKEN_AMOUNT_OFF) + payout ∧
    t.readU64 (mkt.dataPtr + poolCashOff kind) = P.readU64 (mkt.dataPtr + poolCashOff kind) - payout ∧
    t.readU64 (pool.dataPtr + InsPoolOff.totalShares) = P.readU64 (pool.dataPtr + InsPoolOff.totalShares) := by
  have windows : ∀ v ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow v := fun v hv =>
    AccWindow.of_inAccMem88 (mems v hv)
  have hc : P.cpiHandler u.mem ((WL P dex mkt pool destTok mint vault tokProg).call.inv u) =
      (0, proposal (WL P dex mkt pool destTok mint vault tokProg).call u) := by
    rw [← spec.wire.handler]
    exact spec.ok.success
  obtain ⟨c1, c2, c3⟩ := C u _ spec.wire bytes hc
  have rdU : ∀ x, inAccMem x 8 → memReadU64 u.mem x = P.readU64 x := fun x hx => by
    rw [memReadU64_eq_readU64 u]
    have hx2 := hx.2
    refine readU64_eq_of_memEqRange (by omega) fun y hy => spec.wire.above y ?_
    unfold inSpan at hy
    have := hx.1
    omega
  have mem7 : ∀ b ∈ [vault, destTok, mkt], b ∈ [dex, mkt, pool, destTok, mint, vault, tokProg] := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · simp
    · rcases List.mem_cons.mp hb with rfl | hb
      · simp
      · rw [List.mem_singleton.mp hb]
        simp
  have inAcc : ∀ (b : AccountView) (off : UInt64), b ∈ [vault, destTok, mkt] →
      off.toNat + 8 ≤ (P.readU64 (b + ABI.accDataLenOffset)).toNat → inAccMem (b.dataPtr + off) 8 :=
    fun b off hb fit => by
      have mb := mems b (mem7 b hb)
      have := (F.lens b hb).1
      have ge := inAccMem_dataPtr_ge mb
      have := u64_add_toNat_noWrap (a := b.dataPtr) (b := off) (by omega)
      exact ⟨by omega, by omega⟩
  have cv : ∀ (b : AccountView) (off : UInt64) (i : Nat) (w sg : UInt8), b ∈ [vault, destTok, mkt] →
      ((expectedCpiMetasList (WL P dex mkt pool destTok mint vault tokProg).entries)[i]? =
        some (expectedCpiMeta b w sg)) → w ≠ 0 →
      off.toNat + 8 ≤ (P.readU64 (b + ABI.accDataLenOffset)).toNat →
      t.readU64 (b.dataPtr + off) = memReadU64 (proposal (WL P dex mkt pool destTok mint vault tokProg).call u)
        (b.dataPtr + off) := fun b off i w sg hb idx wnz fit => by
    obtain ⟨q, found⟩ := resolve_mem [dex, mkt, pool, destTok, mint, vault, tokProg]
      (WL P dex mkt pool destTok mint vault tokProg).call.infosPtr nodup (a := b) (mem7 b hb)
    exact committed_view_u64 spec hi (windows b (mem7 b hb)) windows idx found wnz com
      (F.lens b hb).1 (F.lens b hb).2 fit
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cv vault _ 5 1 0 (by simp) rfl (by decide) F.vFit, c1, rdU _ (inAcc vault _ (by simp) F.vFit)]
  · rw [cv destTok _ 3 1 0 (by simp) rfl (by decide) F.dFit, c2, rdU _ (inAcc destTok _ (by simp) F.dFit)]
  · rw [cv mkt _ 1 1 0 (by simp) rfl (by decide) F.mFit, c3, rdU _ (inAcc mkt _ (by simp) F.mFit)]
  · have hl := hp.1
    have lt := STACK_MEM_HI.toNat_lt
    have un := preserve_span_meta spec.wire spec.frame hi (p := pool.dataPtr + InsPoolOff.totalShares) (len := 8)
      (Nat.le_trans hi hl) hl mems (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact Or.inr (F.poolOut _ (by simp))
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact Or.inr (F.poolOut _ (by simp))
          · rcases List.mem_cons.mp ha with rfl | ha
            · exact Or.inl fun ip => pool_meta_ro spec.wire hi windows nodup ip
            · rcases List.mem_cons.mp ha with rfl | ha
              · exact Or.inr (F.poolOut _ (by simp))
              · rcases List.mem_cons.mp ha with rfl | ha
                · exact Or.inr (F.poolOut _ (by simp))
                · rcases List.mem_cons.mp ha with rfl | ha
                  · exact Or.inr (F.poolOut _ (by simp))
                  · rw [List.mem_singleton.mp ha]
                    exact Or.inr (F.poolOut _ (by simp)))
    have hp2 := hp.2
    exact (readU64_eq_of_memEqRange (by omega) un).symm

/-- Payment-side premises at the effect state `tE`: geometry, Core's payment contract for the exact payout, and
    the balance / cash / program-key words lying outside the receipt-and-pool write footprint. -/
structure PayExtra (kind : UInt8) (tE : SvmState) (percProg dex mkt pool destTok mint vault tokProg : AccountView)
    (rData pData : Ptr) (payNat : Nat) : Prop where
  facts : PayFacts kind (payPre tE dex mkt pool destTok mint vault tokProg) dex mkt pool destTok mint vault tokProg
  contract : ∀ payout : UInt64, payout.toNat = payNat →
    PayContract kind (payPre tE dex mkt pool destTok mint vault tokProg) percProg dex mkt pool destTok mint vault
      tokProg payout
  vBal : Clear (Wfoot rData pData) (vault.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8
  dBal : Clear (Wfoot rData pData) (destTok.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8
  cash : Clear (Wfoot rData pData) (mkt.dataPtr + poolCashOff kind) 8
  prog : Clear (Wfoot rData pData) percProg.keyPtr 32

/-- Final-state conclusion of `handleWithdrawK_payment_exists`. -/
def WdPayConcl (kind : UInt8) (s : SvmState) (input : Ptr) (pool receipt mkt destTok vault : AccountView)
    (ix : LeanSVM.ByteSlice) (ins : UInt64) : Prop :=
  ∃ sPost, handleWithdrawK kind input s = .ok () sPost ∧
    sPost.readU64 (pool.dataPtr + InsPoolOff.totalShares) =
      s.readU64 (pool.dataPtr + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
    sPost.readU64 (receipt.dataPtr + InsRecOff.shares) =
      s.readU64 (receipt.dataPtr + InsRecOff.shares) - s.readU64 (ix.ptr + 1) ∧
    (0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins → ∃ payout : UInt64,
      payout.toNat = wdPayNat s ix pool.dataPtr receipt.dataPtr ins ∧
      splBalance sPost destTok = splBalance s destTok + payout ∧
      splBalance sPost vault = splBalance s vault - payout ∧
      sPost.readU64 (mkt.dataPtr + poolCashOff kind) = s.readU64 (mkt.dataPtr + poolCashOff kind) - payout)

/-- Committed-mode economic closure of `handleWithdrawK`, observed at the final state `sPost`: pool shares and
    the receipt are burned, and, when the payout is positive, the vault is debited, the destination credited and
    the market cash bucket debited by exactly the payout. `link` selects committed CPI mode for Core. -/
theorem handleWithdrawK_payment_exists {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView} {progId : Ptr}
    {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : WdHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (X : ∀ tE, WdKept (Wfoot receipt.dataPtr pool.dataPtr) 96 s tE →
      0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins →
      PayExtra kind tE percProg dex mkt pool destTok mint vault tokProg receipt.dataPtr pool.dataPtr
        (wdPayNat s ix pool.dataPtr receipt.dataPtr ins))
    (link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true) :
    WdPayConcl kind s input pool receipt mkt destTok vault ix ins := by
  unfold WdPayConcl
  obtain ⟨tE, sPost, hrun, K, hSh, hTot, -, hz, hpos⟩ := handleWithdrawK_exists (poolWithdrawOp kind) rfl H
  have hp : inAccMem (pool.dataPtr + InsPoolOff.totalShares) 8 := inAcc_sub H.poolMem _ 8 (by decide)
  have hr : inAccMem (receipt.dataPtr + InsRecOff.shares) 8 := inAcc_sub H.receiptMem _ 8 (by decide)
  refine ⟨sPost, hrun, ?_⟩
  by_cases pos : 0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins
  · obtain ⟨payout, u, t, hpay, hmem, spec, bytes, lk, frame⟩ := hpos pos
    have E := X tE K pos
    have pp := H.pay tE K pos
    have r56 : StackRoom tE 56 := pp.room.mono (by omega)
    obtain ⟨-, memP⟩ := payPre_frame tE dex mkt pool destTok mint vault tokProg r56
    have hn : (tE.stackSp - 56).toNat = tE.stackSp.toNat - 56 := u64_sub_toNat_noWrap (a := tE.stackSp) (b := 56) (by
      have := pp.room.1
      have h56 : (56 : UInt64).toNat = 56 := rfl
      omega)
    have hi : (payPre tE dex mkt pool destTok mint vault tokProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      change (tE.stackSp - 56).toNat ≤ _
      have := pp.room.2
      omega
    have key : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
        accKey (payPre tE dex mkt pool destTok mint vault tokProg) a = accKey tE a := fun a ha =>
      rdPk memP (Clear.sub (⟨pp.static.mems a ha, fun _ _ h => h⟩ : Clear (fun _ => False) a 88)
        ABI.accKeyOffset 32 (by decide))
    have nodupP : ([dex, mkt, pool, destTok, mint, vault, tokProg].map
        (accKey (payPre tE dex mkt pool destTok mint vault tokProg))).Nodup := by
      rw [List.map_congr_left key]
      exact pp.static.nodup
    have com : cpiModeOf u ((WL (payPre tE dex mkt pool destTok mint vault tokProg) dex mkt pool destTok mint vault
        tokProg).call.inv u) = .committed := by
      unfold cpiModeOf
      have kb : memReadBytes u.mem ((WL (payPre tE dex mkt pool destTok mint vault tokProg) dex mkt pool destTok
          mint vault tokProg).call.inv u).progKeyPtr 32 = pubkeyToBytes (accKey s percProg) := by
        rw [spec.wire.programPtr]
        refine (memReadBytes_32_eq_pubkeyToBytes ..).trans (congrArg pubkeyToBytes ?_)
        have pk2 := E.prog.1.2
        have e1 : readPubkey u percProg.keyPtr = readPubkey (payPre tE dex mkt pool destTok mint vault tokProg)
            percProg.keyPtr := readPubkey_eq_of_memEqRange (by omega) fun x hx =>
          spec.wire.above x (by
            have := E.prog.1.1
            unfold inSpan at hx
            omega)
        exact e1.trans ((rdPk memP (⟨E.prog.1, fun _ _ h => h⟩ : Clear (fun _ => False) _ 32)).trans
          (rdPk K.2.1 E.prog))
      rw [lk, K.1.linked, kb, link]
      rfl
    obtain ⟨r1, r2, r3, r4⟩ := payment_readback spec bytes hi pp.static.mems nodupP E.facts
      (E.contract payout hpay) hp com
    have sp : ∀ x, x.toNat + 8 ≤ 2 ^ 64 → sPost.readU64 x = t.readU64 x := fun x hx =>
      readU64_eq_of_memEqRange hx fun y _ => by rw [hmem]
    have toS : ∀ x, Clear (Wfoot receipt.dataPtr pool.dataPtr) x 8 →
        (payPre tE dex mkt pool destTok mint vault tokProg).readU64 x = s.readU64 x := fun x c =>
      (rd64 memP ⟨c.1, fun _ _ h => h⟩).trans (rd64 K.2.1 c)
    refine ⟨(sp _ (Nat.le_of_lt hp.2)).trans (r4.trans ((rd64 memP ⟨hp, fun _ _ h => h⟩).trans hTot)),
      (frame _ (by decide)).trans hSh, fun _ => ⟨payout, hpay, ?_, ?_, ?_⟩⟩
    · unfold splBalance
      rw [sp _ (Nat.le_of_lt E.dBal.1.2), r2, toS _ E.dBal]
    · unfold splBalance
      rw [sp _ (Nat.le_of_lt E.vBal.1.2), r1, toS _ E.vBal]
    · rw [sp _ (Nat.le_of_lt E.cash.1.2), r3, toS _ E.cash]
  · have hm := hz (Nat.eq_zero_of_not_pos pos)
    have sp : ∀ x, x.toNat + 8 ≤ 2 ^ 64 → sPost.readU64 x = tE.readU64 x := fun x hx =>
      readU64_eq_of_memEqRange hx fun y _ => by rw [hm]
    exact ⟨(sp _ (Nat.le_of_lt hp.2)).trans hTot, (sp _ (Nat.le_of_lt hr.2)).trans hSh, fun h => absurd h pos⟩

/-- `Parsed10` from a serialized transaction input with at least ten accounts and a 9-byte instruction. -/
theorem parsed10_of_valid {s : SvmState} {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) (len : 10 ≤ accs.length) (ixOk : 9 ≤ ixLen.toNat) :
    Parsed10 s input (UInt64.ofNat accs.length) (accPtr input accs 0) (accPtr input accs 1) (accPtr input accs 2)
      (accPtr input accs 3) (accPtr input accs 4) (accPtr input accs 5) (accPtr input accs 6)
      (accPtr input accs 7) (accPtr input accs 8) (accPtr input accs 9) (afterAccsPtr input accs + 8 + ixLen)
      ⟨afterAccsPtr input accs + 8, ixLen⟩ := by
  obtain ⟨hp, hc⟩ := fwd_parse10_valid hv len
  have n10 : UInt64.ofNat accs.length ≥ 10 := UInt64.le_iff_toNat_le.mpr (by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64]
    exact len)
  have i9 : ixLen ≥ 9 := UInt64.le_iff_toNat_le.mpr ixOk
  exact ⟨hp, by simp [n10, i9], hc 0 (by omega), hc 1 (by omega), hc 2 (by omega), hc 3 (by omega),
    hc 4 (by omega), hc 5 (by omega), hc 6 (by omega), hc 7 (by omega), hc 8 (by omega)⟩

section Kinds

variable {s : SvmState} {input : Ptr} {n : UInt64}
  {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView} {progId : Ptr}
  {ix : LeanSVM.ByteSlice} {ins : UInt64}

/-- `kind = 0`: Insurance pool, Core `WithdrawInsurance`, observed at `sPost`. -/
theorem handleWithdrawInsurance_payment_exists
    (H : WdHyps 0 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (X : ∀ tE, WdKept (Wfoot receipt.dataPtr pool.dataPtr) 96 s tE →
      0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins →
      PayExtra 0 tE percProg dex mkt pool destTok mint vault tokProg receipt.dataPtr pool.dataPtr
        (wdPayNat s ix pool.dataPtr receipt.dataPtr ins))
    (link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true) :
    WdPayConcl 0 s input pool receipt mkt destTok vault ix ins :=
  handleWithdrawK_payment_exists H X link

/-- `kind = 1`: Buffer pool, Core `WithdrawBuffer`, observed at `sPost`. -/
theorem handleWithdrawBuffer_payment_exists
    (H : WdHyps 1 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (X : ∀ tE, WdKept (Wfoot receipt.dataPtr pool.dataPtr) 96 s tE →
      0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins →
      PayExtra 1 tE percProg dex mkt pool destTok mint vault tokProg receipt.dataPtr pool.dataPtr
        (wdPayNat s ix pool.dataPtr receipt.dataPtr ins))
    (link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true) :
    WdPayConcl 1 s input pool receipt mkt destTok vault ix ins :=
  handleWithdrawK_payment_exists H X link

end Kinds

end Percolator.Verify.TypedInsWithdrawPayment

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsWithdrawPayment."
