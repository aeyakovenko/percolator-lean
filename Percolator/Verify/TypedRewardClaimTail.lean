import Percolator.Verify.TypedRewardClaimExists

/-!
Constructive compiled `claimTail` and `handleClaimQuote` existence: from the guard-passing state, the tail
(receipt wipe, rent sweep, accounting stores, PDA-signed SPL transfer, log) succeeds, and the end-to-end
handler succeeds, closes the receipt and pays the model's floor payout.

Assumptions of `handleClaimQuote_exists` / `reward_claim_quote_liveness_and_solvency`: a valid nine-account
serialized entry state, every handler guard (`ClaimGuards`), `StackRoom s 457`, the bidder/receipt lamport sum
below `2^64`, the payout arithmetic bounds, and the PDA / SPL transfer contract (`PosIn`: baseline, caller id,
authority PDA derivation, token inputs; `handleClaimQuote_exists` requires `PosIn` only when the floor payout is
positive, while `reward_claim_quote_liveness_and_solvency` takes the SPL/baseline/PDA hypotheses uniformly). What
the liveness theorem proves: compiled execution succeeds, the receipt is unconditionally closed (`MAGIC_CLOSED`, so
`handleClaimQuote_closed_no_post` blocks a second claim) and its rent moves to the bidder for zero and
positive payouts alike, a zero payout leaves both SPL balances unchanged and updates `claimedBids`
(sweeping any final-receipt rounding dust from `pendingClaims` to `rolloverQuote` when `claimedBids`
reaches `totalBids`), a positive payout debits the vault, credits the destination, and moves the counters,
and the compiled post-state matches the model successor (`claimed`, `vault`) for this receipt's floor
payout (while moving final-claim rounding dust from `pendingClaims` into `rolloverQuote`). -/
namespace Percolator.Verify.TypedRewardClaimTail

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.Verify.TxForward
  LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule Percolator.Verify.TypedReduceOnlyForward
open Percolator.Verify.TypedReduceOnlyForwardStep Percolator.Verify.TypedRewardClaimExists
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.ConstructiveAuto

theorem _root_.Percolator.Verify.TypedRewardClaimExists.TailMeta.refl (s : SvmState) :
    TailMeta s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem _root_.Percolator.Verify.TypedRewardClaimExists.TailMeta.trans {s t u : SvmState}
    (a : TailMeta s t) (b : TailMeta t u) : TailMeta s u :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1,
    b.2.2.2.2.1.trans a.2.2.2.2.1, b.2.2.2.2.2.trans a.2.2.2.2.2⟩

theorem tailMeta_w64 (s : SvmState) (a v : UInt64) : TailMeta s (s.writeU64 a v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tailMeta_w32 (s : SvmState) (a : UInt64) (v : UInt32) : TailMeta s (s.writeU32 a v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `zeroWords` is total and preserves the CPI-relevant metadata and the stack pointer. -/
theorem zeroWords_total (base : Ptr) : ∀ (n : Nat) (off nw : UInt64) (s : SvmState), nw.toNat = n →
    ∃ t, CPI.zeroWords base off nw s = .ok () t ∧ TailMeta s t ∧ t.stackSp = s.stackSp := by
  intro n
  induction n with
  | zero =>
    intro off nw s hn
    have h0 : nw = 0 := UInt64.toNat_inj.mp (hn.trans rfl)
    subst h0
    refine ⟨s, ?_, TailMeta.refl s, rfl⟩
    rw [CPI.zeroWords.eq_def]
    simp only [beq_self_eq_true, ↓reduceDIte, Pure.pure, SolanaM.pure]
  | succ k ih =>
    intro off nw s hn
    have hne : (nw == 0) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      rw [heq] at hn
      exact Nat.noConfusion hn
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hSub : (nw - 1).toNat = k := by
      rw [u64_sub_toNat_noWrap (by omega), h1, hn]
      omega
    obtain ⟨t, run, mt, sp⟩ := ih (off + 8) (nw - 1) (s.writeU64 (base + off) 0) hSub
    refine ⟨t, ?_, (tailMeta_w64 s _ _).trans mt, sp⟩
    rw [CPI.zeroWords.eq_def]
    simp only [hne, Bool.false_eq_true, ↓reduceDIte, storeU64, rawStoreU64, Bind.bind, SolanaM.bind]
    exact run

/-- Account-window reads of `t` agree with `s` on the five SPL CPI accounts. -/
theorem acct_reads {s t : SvmState} {tp qv qm dt au : AccountView}
    (aT : AccMemUnchanged t s tp 88) (aV : AccMemUnchanged t s qv 253) (aM : AccMemUnchanged t s qm 170)
    (aD : AccMemUnchanged t s dt 253) (aA : AccMemUnchanged t s au 88)
    (iT : inAccMem tp 88) (iV : inAccMem qv 253) (iM : inAccMem qm 170) (iD : inAccMem dt 253)
    (iA : inAccMem au 88) :
    accKey t tp = accKey s tp ∧ accKey t qv = accKey s qv ∧ accKey t qm = accKey s qm ∧
    accKey t dt = accKey s dt ∧ accKey t au = accKey s au ∧
    accOwner t qv = accOwner s qv ∧ accOwner t qm = accOwner s qm ∧ accOwner t dt = accOwner s dt ∧
    t.readU64 (qv + ABI.accDataLenOffset) = s.readU64 (qv + ABI.accDataLenOffset) ∧
    t.readU64 (qm + ABI.accDataLenOffset) = s.readU64 (qm + ABI.accDataLenOffset) ∧
    t.readU64 (dt + ABI.accDataLenOffset) = s.readU64 (dt + ABI.accDataLenOffset) ∧
    t.mem (qv + ABI.accIsWritableOffset) = s.mem (qv + ABI.accIsWritableOffset) ∧
    t.mem (dt + ABI.accIsWritableOffset) = s.mem (dt + ABI.accIsWritableOffset) ∧
    t.mem (qm.dataPtr + 45) = s.mem (qm.dataPtr + 45) ∧ t.mem (qm.dataPtr + 44) = s.mem (qm.dataPtr + 44) ∧
    t.mem (qv.dataPtr + 108) = s.mem (qv.dataPtr + 108) ∧ t.mem (dt.dataPtr + 108) = s.mem (dt.dataPtr + 108) ∧
    readPubkey t qv.dataPtr = readPubkey s qv.dataPtr ∧ readPubkey t dt.dataPtr = readPubkey s dt.dataPtr ∧
    readPubkey t (qv.dataPtr + 32) = readPubkey s (qv.dataPtr + 32) ∧
    readPubkey t (qv.dataPtr + 76) = readPubkey s (qv.dataPtr + 76) ∧
    t.readU32 (qv.dataPtr + 109) = s.readU32 (qv.dataPtr + 109) ∧
    t.readU32 (dt.dataPtr + 109) = s.readU32 (dt.dataPtr + 109) ∧
    t.readU32 (qv.dataPtr + 72) = s.readU32 (qv.dataPtr + 72) ∧
    splBalance t qv = splBalance s qv ∧ splBalance t dt = splBalance s dt := by
  have rg {a sz : UInt64} (o w : UInt64) (A : AccMemUnchanged t s a sz) (iv : inAccMem a sz.toNat)
      (fit : o.toNat + w.toNat ≤ sz.toNat) :
      (a + o).toNat + w.toNat ≤ 2 ^ 64 ∧ memEqRange s.mem t.mem (a + o) w :=
    have h := (iv.spanValid (Nat.le_refl _)).field_noWrap fit
    ⟨h.2.1, memEqRange_symm (fun x hx => A x ((iv.spanValid (Nat.le_refl _)).inSpan_sub fit hx))⟩
  unfold accKey accOwner splBalance AccountView.keyPtr AccountView.ownerPtr AccountView.dataPtr
  simp only [SPL_TOKEN_AMOUNT_OFF.eq_1, u64_add_assoc]
  and_intros
  all_goals first
    | exact (rg _ 32 (by assumption) (by assumption) (by decide)).elim fun h e =>
        (readPubkey_eq_of_memEqRange h e).symm
    | exact (rg _ 8 (by assumption) (by assumption) (by decide)).elim fun h e =>
        (readU64_eq_of_memEqRange h e).symm
    | exact (rg _ 4 (by assumption) (by assumption) (by decide)).elim fun h e =>
        (readU32_eq_of_memEqRange h e).symm
    | exact ((rg _ 1 (by assumption) (by assumption) (by decide)).2 _
        ⟨Nat.le_refl _, Nat.lt_add_one _⟩).symm

/-- Transport the SPL transfer contract across a state that kept the five account windows and the
CPI metadata, with no baseline snapshot and no linked callee. -/
theorem transfer_transport {s t : SvmState} {tp qv qm dt au : AccountView} {amt : UInt64} {dec : UInt8}
    (I : TransferInputsGeneral s tp qv qm dt au amt dec) (M : TailMeta s t)
    (hBase : s.cpiBaselineMem = none) (hLinked : s.linkedCalleeProgs = [])
    (aT : AccMemUnchanged t s tp 88) (aV : AccMemUnchanged t s qv 253) (aM : AccMemUnchanged t s qm 170)
    (aD : AccMemUnchanged t s dt 253) (aA : AccMemUnchanged t s au 88) :
    TransferInputsGeneral t tp qv qm dt au amt dec := by
  obtain ⟨kT, kV, kM, kD, kA, oV, oM, oD, zV, zM, zD, wV, wD, mI, mD, vS, dS, vM, dM, vA, vP, vN, dN,
    vDel, bV, bD⟩ := acct_reads aT aV aM aD aA I.tokenSpan I.sourceSpan I.mintSpan I.destSpan
    I.authoritySpan
  have wr (a : AccountView) (h : t.mem (a + ABI.accIsWritableOffset) = s.mem (a + ABI.accIsWritableOffset))
      (hs : SplTokenSpecs.accCallerWritable s a = true) : SplTokenSpecs.accCallerWritable t a = true := by
    unfold SplTokenSpecs.accCallerWritable at hs ⊢
    rw [M.2.2.2.1, h]
    exact hs
  have ca (a : AccountView) (h : CallerAccount s a) : CallerAccount t a := by
    unfold CallerAccount at h ⊢
    rw [M.2.2.2.1]
    exact h
  have hB : t.cpiBaselineMem = none := M.2.2.2.2.1.trans hBase
  exact
    { handler := M.1.trans I.handler
      budget := M.2.2.1.symm ▸ I.budget
      tokenSpan := I.tokenSpan, sourceSpan := I.sourceSpan, mintSpan := I.mintSpan
      destSpan := I.destSpan, authoritySpan := I.authoritySpan
      tokenKey := kT.trans I.tokenKey
      sourceOwner := oV.trans I.sourceOwner, mintOwner := oM.trans I.mintOwner
      destOwner := oD.trans I.destOwner
      sourceSize := zV.trans I.sourceSize, mintSize := zM.trans I.mintSize, destSize := zD.trans I.destSize
      sourceWritable := wr _ wV I.sourceWritable, destWritable := wr _ wD I.destWritable
      mintInitialized := mI.trans I.mintInitialized, mintDecimals := mD.trans I.mintDecimals
      sourceInitialized := vS.trans I.sourceInitialized, destInitialized := dS.trans I.destInitialized
      sourceMint := vM.trans (I.sourceMint.trans kM.symm), destMint := dM.trans (I.destMint.trans kM.symm)
      sourceNonNative := vN.trans I.sourceNonNative, destNonNative := dN.trans I.destNonNative
      sourceAuthority := vA.trans (I.sourceAuthority.trans kA.symm)
      noMatchingDelegate := by
        rw [vDel, vP, kA]
        exact I.noMatchingDelegate
      distinct := by
        rw [kV, kD]
        exact I.distinct
      mintDistinct := by
        rw [kM, kD]
        exact I.mintDistinct
      srcMintDistinct := by
        rw [kV, kM]
        exact I.srcMintDistinct
      authCanonical := by
        rw [kA, kV, kD, kM]
        exact I.authCanonical
      balanceDisjoint := I.balanceDisjoint, srcDstDisjoint := I.srcDstDisjoint
      srcMintDisjoint := I.srcMintDisjoint, dstMintDisjoint := I.dstMintDisjoint
      debit := bV.symm ▸ I.debit
      credit := bD.symm ▸ I.credit
      baseline := fun h => absurd h (by simp [hB])
      directMode := by simp [M.2.2.2.2.2.trans hLinked]
      callerSlots := fun a ha => ca a (I.callerSlots a ha) }


/-- Byte span `[a, a + n)` as a `Nat` predicate. -/
def Sp (a : Ptr) (n : Nat) (x : Ptr) : Prop := a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n

/-- Two account windows of sizes `m`, `n` do not overlap. -/
def Apart (a b : UInt64) (m n : Nat) : Prop := a.toNat + m ≤ b.toNat ∨ b.toNat + n ≤ a.toNat

/-- `z` is `t` with metadata kept, stack pointer kept, memory changed only inside `W`. -/
def TInv (t : SvmState) (W : Ptr → Prop) (z : SvmState) : Prop :=
  TailMeta t z ∧ z.stackSp = t.stackSp ∧ ∀ x, ¬ W x → z.mem x = t.mem x

theorem TInv.refl (t : SvmState) (W : Ptr → Prop) : TInv t W t :=
  ⟨TailMeta.refl t, rfl, fun _ _ => rfl⟩

theorem TInv.mono {t z : SvmState} {W V : Ptr → Prop} (h : TInv t W z) (sub : ∀ x, W x → V x) :
    TInv t V z := ⟨h.1, h.2.1, fun x hx => h.2.2 x fun hw => hx (sub x hw)⟩

theorem TInv.logs {t z : SvmState} {W : Ptr → Prop} (h : TInv t W z) (l : List String) :
    TInv t W { z with logs := l } := ⟨h.1, h.2.1, h.2.2⟩

theorem TInv.w64 {t z : SvmState} {W : Ptr → Prop} (h : TInv t W z) (a v : UInt64)
    (nw : a.toNat + 8 < 2 ^ 64) (hw : ∀ x, Sp a 8 x → W x) : TInv t W (z.writeU64 a v) := by
  refine ⟨h.1.trans (tailMeta_w64 z a v), h.2.1, fun x hx => ?_⟩
  exact (CPI.mem_writeU64_outside_nat z a x v nw (by
    by_cases hs : Sp a 8 x
    · exact absurd (hw x hs) hx
    · unfold Sp at hs
      omega)).trans (h.2.2 x hx)

theorem TInv.w32 {t z : SvmState} {W : Ptr → Prop} (h : TInv t W z) (a : UInt64) (v : UInt32)
    (nw : a.toNat + 4 ≤ 2 ^ 64) (hw : ∀ x, Sp a 4 x → W x) : TInv t W (z.writeU32 a v) := by
  refine ⟨h.1.trans (tailMeta_w32 z a v), h.2.1, fun x hx => ?_⟩
  have h4 : (4 : UInt64).toNat = 4 := rfl
  exact (mem_writeU32_outside z a x v nw (by
    intro hs
    have := hs.2
    exact hx (hw x ⟨hs.1, by omega⟩))).trans (h.2.2 x hx)

theorem TInv.rd64 {t z : SvmState} {W : Ptr → Prop} (h : TInv t W z) (a : UInt64)
    (nw : a.toNat + 8 ≤ 2 ^ 64) (hd : ∀ x, Sp a 8 x → ¬ W x) : z.readU64 a = t.readU64 a :=
  readU64_eq_of_mem_agree nw fun x hx => h.2.2 x (hd x hx)

theorem pda_transport {t z : SvmState} {W : Ptr → Prop} (I : TInv t W z) (cfg au : AccountView)
    (rK : readPubkey z cfg.keyPtr = readPubkey t cfg.keyPtr) (kA : accKey z au = accKey t au) (bump : UInt8)
    (h : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey t cfg.keyPtr) bump) t.callerProgramId =
      pubkeyToBytes (accKey t au)) :
    pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey z cfg.keyPtr) bump) z.callerProgramId =
      pubkeyToBytes (accKey z au) := by
  rw [rK, I.1.2.1, kA]
  exact h

/-- Bits of the closing prefix: receipt wipe, stamp, lamport sweep. -/
def Wclose (rc bd : AccountView) (x : Ptr) : Prop :=
  Sp rc.dataPtr 120 x ∨ Sp (bd + ABI.accLamportsOffset) 8 x ∨ Sp (rc + ABI.accLamportsOffset) 8 x

theorem seq_w32 {p o : UInt64} {v : UInt32} {f : Unit → SolanaM Unit} {s : SvmState} {P : SvmState → Prop}
    (k : ∃ u, f () (s.writeU32 (p + o) v) = .ok () u ∧ P u) :
    ∃ u, (storeU32 p o v >>= f) s = .ok () u ∧ P u :=
  seq (Q := fun _ t => t = s.writeU32 (p + o) v) ⟨(), _, rfl, rfl⟩ fun _ _ h => h ▸ k

theorem seq_w64 {p o : UInt64} {v : UInt64} {f : Unit → SolanaM Unit} {s : SvmState} {P : SvmState → Prop}
    (k : ∃ u, f () (s.writeU64 (p + o) v) = .ok () u ∧ P u) :
    ∃ u, (storeU64 p o v >>= f) s = .ok () u ∧ P u :=
  seq (Q := fun _ t => t = s.writeU64 (p + o) v) ⟨(), _, rfl, rfl⟩ fun _ _ h => h ▸ k

theorem seq_setl {a : AccountView} {v : UInt64} {f : Unit → SolanaM Unit} {s : SvmState}
    {P : SvmState → Prop}
    (k : ∃ u, f () (s.writeU64 (a + ABI.accLamportsOffset) v) = .ok () u ∧ P u) :
    ∃ u, (a.setLamports v >>= f) s = .ok () u ∧ P u :=
  seq (Q := fun _ t => t = s.writeU64 (a + ABI.accLamportsOffset) v) ⟨(), _, rfl, rfl⟩ fun _ _ h => h ▸ k

theorem seq_lam {a : AccountView} {f : UInt64 → SolanaM Unit} {s : SvmState} {P : SvmState → Prop}
    (k : ∃ u, f (s.readU64 (a + ABI.accLamportsOffset)) s = .ok () u ∧ P u) :
    ∃ u, (a.lamports >>= f) s = .ok () u ∧ P u :=
  seq_ld rfl k

theorem dp_add (a : AccountView) (o : UInt64) (h : a.toNat + 88 + o.toNat < 2 ^ 64) :
    (a.dataPtr + o).toNat = a.toNat + 88 + o.toNat := by
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have e : a.dataPtr.toNat = a.toNat + 88 := by
    unfold AccountView.dataPtr
    rw [u64_add_toNat_noWrap (by omega), h88]
  rw [u64_add_toNat_noWrap (by omega), e]

theorem dp_nat (a : AccountView) (h : a.toNat + 88 < 2 ^ 64) : a.dataPtr.toNat = a.toNat + 88 := by
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  unfold AccountView.dataPtr
  rw [u64_add_toNat_noWrap (by omega), h88]

theorem acc_lam (a : AccountView) (h : a.toNat + 80 < 2 ^ 64) :
    (a + ABI.accLamportsOffset).toNat = a.toNat + 72 := by
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  rw [u64_add_toNat_noWrap (by omega), h72]

/-- Account layout: the nine claim accounts are serialized in order and do not overlap. -/
structure Geo (cfg ep rc bd au qv dt qm tp : AccountView) : Prop where
  o0 : cfg.toNat + 488 ≤ ep.toNat
  o1 : ep.toNat + 200 ≤ rc.toNat
  o2 : rc.toNat + 208 ≤ bd.toNat
  o3 : bd.toNat + 80 ≤ au.toNat
  o4 : au.toNat + 88 ≤ qv.toNat
  o5 : qv.toNat + 253 ≤ dt.toNat
  o6 : dt.toNat + 253 ≤ qm.toNat
  o7 : qm.toNat + 170 ≤ tp.toNat
  hi : STACK_MEM_HI.toNat ≤ cfg.toNat
  nw : tp.toNat + 88 < 2 ^ 64

/-- Accounting and dust-sweep arithmetic inputs for `claimTail`, uniform across zero and positive payouts. -/
structure SweepIn (t : SvmState) (cfg ep : AccountView) (totBids bidAmt payout : UInt64) : Prop where
  bids : (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat ≤ totBids.toNat
  claim : (t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat ≤
    (t.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat
  pend : payout.toNat +
    (if 0 < totBids.toNat ∧ (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat =
        totBids.toNat
      then (t.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
        ((t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat)
      else 0) ≤ (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat
  roll : 0 < totBids.toNat →
    (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat = totBids.toNat →
    (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      ((t.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
        ((t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat)) < 2 ^ 64

/-- Inputs of the paying branch, at the state entering the tail. -/
structure PosIn (t : SvmState) (cfg ep au qv dt qm tp : AccountView) (payout : UInt64) : Prop where
  base : t.cpiBaselineMem = none
  linked : t.linkedCalleeProgs = []
  callerLen : t.callerProgramId.length = 32
  claim : (t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat ≤
    (t.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat
  pend : payout.toNat ≤ (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat
  spl : TransferInputsGeneral t tp qv qm dt au payout (t.readU8 (cfg.dataPtr + RewOff.quoteDecimals))
  pda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey t cfg.keyPtr)
    (t.readU8 (cfg.dataPtr + RewOff.pdaBump))) t.callerProgramId = pubkeyToBytes (accKey t au)
  off : ConcreteIsOffCurvePda (accKey t au)

theorem seq_sub {a b : UInt64} {err : UInt64} {f : UInt64 → SolanaM Unit} {s : SvmState}
    {P : SvmState → Prop} (h : b.toNat ≤ a.toNat) (k : ∃ u, f (a - b) s = .ok () u ∧ P u) :
    ∃ u, (checkedSub64 a b err >>= f) s = .ok () u ∧ P u :=
  seq (Q := fun r t => r = a - b ∧ t = s)
    ⟨a - b, s, (checkedSub64_ok_iff a b err (a - b) s s).mpr ⟨h, rfl, u64_sub_toNat_noWrap h, rfl⟩, rfl, rfl⟩
    fun _ _ q => q.1 ▸ q.2 ▸ k

theorem TInv.rd8 {t z : SvmState} {W : Ptr → Prop} (h : TInv t W z) (a : UInt64)
    (hd : ∀ x, Sp a 1 x → ¬ W x) : z.readU8 a = t.readU8 a :=
  h.2.2 a (hd a ⟨Nat.le_refl _, by omega⟩)

theorem TInv.rdPk {t z : SvmState} {W : Ptr → Prop} (h : TInv t W z) (a : UInt64)
    (nw : a.toNat + 32 ≤ 2 ^ 64) (hd : ∀ x, Sp a 32 x → ¬ W x) : readPubkey z a = readPubkey t a :=
  readPubkey_eq_of_mem_agree nw fun x hx => h.2.2 x (hd x hx)

/-- Post-conditions of a successful tail, for every payout: the receipt is permanently closed, its rent
moves to the bidder, `claimedBids` advances by `bidAmt`, the 3-bucket sum `pendingClaims + rolloverQuote`
conserves `payout` exactly, final receipt closure sweeps any rounding dust from `pendingClaims` into
`rolloverQuote` and sets `claimedQuote = quotePaid`, and SPL balances debit/credit `payout`. -/
def TailPost (cfg ep rc bd qv dt : AccountView) (t u : SvmState)
    (totBids bidAmt payout : UInt64) : Prop :=
  let isFinal := 0 < totBids.toNat ∧
    (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat = totBids.toNat
  let dustNat := if isFinal then (t.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
    ((t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat) else 0
  u.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED ∧
  u.readU64 (rc + ABI.accLamportsOffset) = 0 ∧
  u.readU64 (bd + ABI.accLamportsOffset) =
    t.readU64 (bd + ABI.accLamportsOffset) + t.readU64 (rc + ABI.accLamportsOffset) ∧
  u.readU64 (ep.dataPtr + EpochOff.claimedBids) =
    t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt ∧
  (u.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
    (t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat + dustNat ∧
  (u.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
    (u.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + payout.toNat =
    (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
      (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat ∧
  (u.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
    (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat - (payout.toNat + dustNat) ∧
  (u.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
    (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + dustNat ∧
  (isFinal → u.readU64 (ep.dataPtr + EpochOff.claimedQuote) =
    t.readU64 (ep.dataPtr + EpochOff.quotePaid)) ∧
  (0 < payout.toNat → splBalance u qv = splBalance t qv - payout ∧
    splBalance u dt = splBalance t dt + payout) ∧
  (payout = 0 → splBalance u qv = splBalance t qv ∧ splBalance u dt = splBalance t dt) ∧
  readPubkey u bd.keyPtr = readPubkey t bd.keyPtr

/-- Appending log lines does not disturb any tail post-condition. -/
theorem TailPost.logs {cfg ep rc bd qv dt : AccountView} {t z : SvmState} {tb ba p : UInt64}
    (l : List String) (h : TailPost cfg ep rc bd qv dt t z tb ba p) :
    TailPost cfg ep rc bd qv dt t { z with logs := l } tb ba p := h

/-- The closing prefix leaves the receipt closed, empties its lamports, and credits the bidder. -/
theorem close_facts (z : SvmState) (rc bd : AccountView) (X : UInt64) (o2 : rc.toNat + 208 ≤ bd.toNat)
    (nw : bd.toNat + 88 < 2 ^ 64) :
    (((z.writeU32 (rc.dataPtr + BidOff.magic) MAGIC_CLOSED).writeU64 (bd + ABI.accLamportsOffset) X).writeU64
      (rc + ABI.accLamportsOffset) 0).readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED ∧
    (((z.writeU32 (rc.dataPtr + BidOff.magic) MAGIC_CLOSED).writeU64 (bd + ABI.accLamportsOffset) X).writeU64
      (rc + ABI.accLamportsOffset) 0).readU64 (rc + ABI.accLamportsOffset) = 0 ∧
    (((z.writeU32 (rc.dataPtr + BidOff.magic) MAGIC_CLOSED).writeU64 (bd + ABI.accLamportsOffset) X).writeU64
      (rc + ABI.accLamportsOffset) 0).readU64 (bd + ABI.accLamportsOffset) = X := by
  have lR := acc_lam rc (by omega)
  have lB := acc_lam bd (by omega)
  have dpR := dp_nat rc (by omega)
  have mg : BidOff.magic.toNat = 0 := rfl
  have dpm := dp_add rc BidOff.magic (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  refine ⟨?_, readU64_writeU64_same' _ _ _, ?_⟩
  · rw [readU32_eq_of_mem_agree (s2 := (z.writeU32 (rc.dataPtr + BidOff.magic) MAGIC_CLOSED).writeU64
      (bd + ABI.accLamportsOffset) X) (by omega) fun x hx => CPI.mem_writeU64_outside_nat _ _ _ _ (by omega)
        (by
          unfold inSpanNat at hx
          omega),
      readU32_eq_of_mem_agree (s2 := z.writeU32 (rc.dataPtr + BidOff.magic) MAGIC_CLOSED) (by omega)
        fun x hx => CPI.mem_writeU64_outside_nat _ _ _ _ (by omega)
          (by
            unfold inSpanNat at hx
            omega)]
    exact readU32_writeU32_same _ _ _
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (by
        unfold spansDisjoint
        omega)]
    exact readU64_writeU64_same' _ _ _

theorem TInv.rd32 {t z : SvmState} {W : Ptr → Prop} (h : TInv t W z) (a : UInt64)
    (nw : a.toNat + 4 ≤ 2 ^ 64) (hd : ∀ x, Sp a 4 x → ¬ W x) : z.readU32 a = t.readU32 a := by
  have h4 : (4 : UInt64).toNat = 4 := rfl
  refine readU32_eq_of_mem_agree nw fun x hx => h.2.2 x (hd x ?_)
  unfold inSpanNat at hx
  exact ⟨hx.1, by omega⟩

theorem TInv.trans {s t u : SvmState} {W : Ptr → Prop} (a : TInv s W t) (b : TInv t W u) :
    TInv s W u :=
  ⟨a.1.trans b.1, b.2.1.trans a.2.1, fun x hx => (b.2.2 x hx).trans (a.2.2 x hx)⟩

/-- All memory regions possibly modified by `claimTail` before the SPL CPI. -/
def Wepoch (cfg ep rc bd : AccountView) (x : Ptr) : Prop :=
  Wclose rc bd x ∨ Sp (ep.dataPtr + EpochOff.claimedBids) 8 x ∨
    Sp (ep.dataPtr + EpochOff.claimedQuote) 8 x ∨ Sp (cfg.dataPtr + RewOff.pendingClaims) 8 x ∨
    Sp (cfg.dataPtr + RewOff.rolloverQuote) 8 x

private theorem claimTail_acct_ok (cfg ep : AccountView) (payout : UInt64) (z : SvmState)
    (K : Unit → SolanaM Unit) (P : SvmState → Prop)
    (o0 : cfg.toNat + 488 ≤ ep.toNat) (_hi : STACK_MEM_HI.toNat ≤ cfg.toNat)
    (nw : ep.toNat + 200 < 2 ^ 64)
    (hCl : (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat ≤
      (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat)
    (hPd : payout.toNat ≤ (z.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat)
    (hK : ∀ z', TInv z (fun x => Sp (ep.dataPtr + EpochOff.claimedQuote) 8 x ∨
        Sp (cfg.dataPtr + RewOff.pendingClaims) 8 x) z' →
      (z'.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
        (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat →
      (z'.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
        (z.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat - payout.toNat →
      ∃ u, K () z' = .ok () u ∧ P u) :
    ∃ u, (if payout > 0 then do
        let newClaimed ← checkedAdd64 (← loadU64 ep.dataPtr EpochOff.claimedQuote) payout
        let quotePaid ← loadU64 ep.dataPtr EpochOff.quotePaid
        SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
        storeU64 ep.dataPtr EpochOff.claimedQuote newClaimed
        let newPend ← checkedSub64 (← loadU64 cfg.dataPtr RewOff.pendingClaims) payout
          Err.arithmeticOverflow
        let __r ← storeU64 cfg.dataPtr RewOff.pendingClaims newPend
        K __r
      else K ()) z = .ok () u ∧ P u := by
  have cE : EpochOff.claimedQuote.toNat = 96 := rfl
  have cP : EpochOff.quotePaid.toNat = 72 := rfl
  have cC : RewOff.pendingClaims.toNat = 376 := rfl
  have hE := dp_add ep EpochOff.claimedQuote (by omega)
  have hP := dp_add ep EpochOff.quotePaid (by omega)
  have hC := dp_add cfg RewOff.pendingClaims (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  by_cases hc : payout > 0
  · rw [ite_eq_left hc]
    have pl := (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat_lt
    have nwCl : (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat < 2 ^ 64 :=
      by omega
    refine seq_ld rfl ?_
    refine seq_add nwCl ?_
    refine seq_ld rfl ?_
    refine seq_req (by
      have h1 := u64_add_toNat_noWrap nwCl
      simp only [decide_eq_true_eq]
      exact UInt64.le_iff_toNat_le.mpr (by omega)) ?_
    refine seq_w64 ?_
    have I1 : TInv z (fun x => Sp (ep.dataPtr + EpochOff.claimedQuote) 8 x) _ :=
      (TInv.refl z _).w64 (ep.dataPtr + EpochOff.claimedQuote)
        (z.readU64 (ep.dataPtr + EpochOff.claimedQuote) + payout) (by omega) fun _ hx => hx
    have rC := I1.rd64 (cfg.dataPtr + RewOff.pendingClaims) (by omega) fun x hx => by
      simp only [Sp] at hx ⊢
      omega
    refine seq_ld rfl ?_
    rw [rC]
    refine seq_sub hPd ?_
    refine seq_w64 ?_
    have I2 := (I1.mono fun _ h => Or.inl h).w64 (cfg.dataPtr + RewOff.pendingClaims)
      (z.readU64 (cfg.dataPtr + RewOff.pendingClaims) - payout) (by omega) fun _ hx => Or.inr hx
    refine hK _ I2 ?_ ?_
    · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
        unfold spansDisjoint
        omega), readU64_writeU64_same' _ _ _, u64_add_toNat_noWrap nwCl]
    · rw [readU64_writeU64_same' _ _ _, u64_sub_toNat_noWrap hPd]
  · have hz : ¬ ((payout : UInt64) > 0) := hc
    have z0 : (0 : UInt64).toNat = 0 := rfl
    have p0 : payout.toNat = 0 := by
      have : ¬ 0 < payout.toNat := fun h => hc (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    rw [ite_eq_right hz]
    exact hK z (TInv.refl z _) (by omega) (by omega)

private theorem claimTail_sweep_ok (cfg ep : AccountView) (totBids newClaimedBids : UInt64)
    (z : SvmState) (K : Unit → SolanaM Unit) (P : SvmState → Prop)
    (o0 : cfg.toNat + 488 ≤ ep.toNat) (_hi : STACK_MEM_HI.toNat ≤ cfg.toNat)
    (nw : ep.toNat + 200 < 2 ^ 64)
    (hLe : (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat ≤
      (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat)
    (hPd : 0 < totBids.toNat → newClaimedBids = totBids →
      (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
        (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat ≤
        (z.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat)
    (hRl : 0 < totBids.toNat → newClaimedBids = totBids →
      (z.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        ((z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
          (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat) < 2 ^ 64)
    (hK : let isFinal := 0 < totBids.toNat ∧ newClaimedBids = totBids
      let dustNat := if isFinal then (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
        (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat else 0
      ∀ z', TInv z (fun x => Sp (ep.dataPtr + EpochOff.claimedQuote) 8 x ∨
          Sp (cfg.dataPtr + RewOff.pendingClaims) 8 x ∨
          Sp (cfg.dataPtr + RewOff.rolloverQuote) 8 x) z' →
        (z'.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
          (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + dustNat →
        (z'.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
          (z.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat - dustNat →
        (z'.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
          (z.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + dustNat →
        ∃ u, K () z' = .ok () u ∧ P u) :
    ∃ u, (if totBids > 0 && newClaimedBids == totBids then do
        let curClaimedQ ← loadU64 ep.dataPtr EpochOff.claimedQuote
        let quotePaid ← loadU64 ep.dataPtr EpochOff.quotePaid
        let dust ← checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
        if dust > 0 then do
          let newPend ← checkedSub64 (← loadU64 cfg.dataPtr RewOff.pendingClaims) dust
            Err.arithmeticOverflow
          let newRoll ← checkedAdd64 (← loadU64 cfg.dataPtr RewOff.rolloverQuote) dust
          storeU64 cfg.dataPtr RewOff.pendingClaims newPend
          storeU64 cfg.dataPtr RewOff.rolloverQuote newRoll
          let __r ← storeU64 ep.dataPtr EpochOff.claimedQuote quotePaid
          K __r
        else K ()
      else K ()) z = .ok () u ∧ P u := by
  let isFinal := 0 < totBids.toNat ∧ newClaimedBids = totBids
  let dustNat := if isFinal then (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
    (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat else 0
  have cE : EpochOff.claimedQuote.toNat = 96 := rfl
  have cP : EpochOff.quotePaid.toNat = 72 := rfl
  have cC : RewOff.pendingClaims.toNat = 376 := rfl
  have cR : RewOff.rolloverQuote.toNat = 368 := rfl
  have hE := dp_add ep EpochOff.claimedQuote (by omega)
  have hP := dp_add ep EpochOff.quotePaid (by omega)
  have hC := dp_add cfg RewOff.pendingClaims (by omega)
  have hR := dp_add cfg RewOff.rolloverQuote (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have z0 : (0 : UInt64).toNat = 0 := rfl
  by_cases hf : (totBids > 0 && newClaimedBids == totBids) = true
  · obtain ⟨hb, he⟩ := Bool.and_eq_true_iff.mp hf
    have htb : 0 < totBids.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hb)
    have hcb : newClaimedBids = totBids := beq_iff_eq.mp he
    have hfProp : isFinal := ⟨htb, hcb⟩
    have hdust : dustNat = (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
        (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat := ite_eq_left hfProp
    rw [ite_eq_left hf]
    refine seq_ld rfl ?_
    refine seq_ld rfl ?_
    refine seq_sub hLe ?_
    let dust := z.readU64 (ep.dataPtr + EpochOff.quotePaid) -
      z.readU64 (ep.dataPtr + EpochOff.claimedQuote)
    have hdVal : dust.toNat = dustNat := by
      rw [hdust]
      exact u64_sub_toNat_noWrap hLe
    have hPdD : dust.toNat ≤ (z.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat := by
      rw [hdVal, hdust]
      exact hPd htb hcb
    have hRlD : (z.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + dust.toNat < 2 ^ 64 := by
      rw [hdVal, hdust]
      exact hRl htb hcb
    by_cases hdp : dust > 0
    · rw [ite_eq_left hdp]
      refine seq_ld rfl ?_
      refine seq_sub hPdD ?_
      refine seq_ld rfl ?_
      refine seq_add hRlD ?_
      refine seq_w64 ?_
      have I1 : TInv z (fun x => Sp (cfg.dataPtr + RewOff.pendingClaims) 8 x) _ :=
        (TInv.refl z _).w64 (cfg.dataPtr + RewOff.pendingClaims)
          (z.readU64 (cfg.dataPtr + RewOff.pendingClaims) - dust) (by omega) fun _ hx => hx
      refine seq_w64 ?_
      have I2 : TInv z (fun x => Sp (cfg.dataPtr + RewOff.pendingClaims) 8 x ∨
          Sp (cfg.dataPtr + RewOff.rolloverQuote) 8 x) _ :=
        (I1.mono fun _ h => Or.inl h).w64 (cfg.dataPtr + RewOff.rolloverQuote)
          (z.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + dust) (by omega) fun _ hx => Or.inr hx
      refine seq_w64 ?_
      have I3 := (I2.mono (fun x h => Or.inr h : ∀ x, Sp (cfg.dataPtr + RewOff.pendingClaims) 8 x ∨
          Sp (cfg.dataPtr + RewOff.rolloverQuote) 8 x →
          Sp (ep.dataPtr + EpochOff.claimedQuote) 8 x ∨ Sp (cfg.dataPtr + RewOff.pendingClaims) 8 x ∨
          Sp (cfg.dataPtr + RewOff.rolloverQuote) 8 x)).w64 (ep.dataPtr + EpochOff.claimedQuote)
        (z.readU64 (ep.dataPtr + EpochOff.quotePaid)) (by omega) fun _ hx => Or.inl hx
      refine hK _ I3 ?_ ?_ ?_
      · rw [readU64_writeU64_same' _ _ _, ite_eq_left hfProp]
        omega
      · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
          unfold spansDisjoint
          omega), readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
          unfold spansDisjoint
          omega), readU64_writeU64_same' _ _ _, u64_sub_toNat_noWrap hPdD, hdVal, hdust, ite_eq_left hfProp]
      · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
          unfold spansDisjoint
          omega), readU64_writeU64_same' _ _ _, u64_add_toNat_noWrap hRlD, hdVal, hdust, ite_eq_left hfProp]
    · have dz : dust.toNat = 0 := by
        have : ¬ 0 < dust.toNat := fun h => hdp (UInt64.lt_iff_toNat_lt.mpr h)
        omega
      have hZero : (if 0 < totBids.toNat ∧ newClaimedBids = totBids then
          (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
            (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat else 0) = 0 := by
        rw [ite_eq_left hfProp, ← hdust, ← hdVal, dz]
      rw [ite_eq_right hdp]
      refine hK z (TInv.refl z _) ?_ ?_ ?_
      · rw [hZero]
        omega
      · rw [hZero]
        omega
      · rw [hZero]
        omega
  · have hnf : ¬ (0 < totBids.toNat ∧ newClaimedBids = totBids) := by
      rintro ⟨htb, hcb⟩
      exact hf (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (UInt64.lt_iff_toNat_lt.mpr htb), beq_iff_eq.mpr hcb⟩)
    have hZero : (if 0 < totBids.toNat ∧ newClaimedBids = totBids then
        (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
          (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat else 0) = 0 :=
      ite_eq_right hnf
    rw [ite_eq_right hf]
    refine hK z (TInv.refl z _) ?_ ?_ ?_
    · rw [hZero]
      omega
    · rw [hZero]
      omega
    · rw [hZero]
      omega

private theorem nat_3bucket_conserve (pend roll pay dust : Nat) (h : pay + dust ≤ pend) :
    pend - (pay + dust) + (roll + dust) + pay = pend + roll := by omega

private theorem nat_final_claimed (cl pay paid : Nat) (h : cl + pay ≤ paid) :
    cl + pay + (paid - (cl + pay)) = paid := by omega

private theorem geo_claim_bounds {cfg ep rc bd au qv dt qm tp : AccountView}
    (G : Geo cfg ep rc bd au qv dt qm tp) :
    ((rc.dataPtr + BidOff.magic).toNat + 4 ≤ 2 ^ 64 ∧ STACK_MEM_HI.toNat ≤ (rc.dataPtr + BidOff.magic).toNat ∧
      (rc.dataPtr + BidOff.magic).toNat + 4 ≤ qv.toNat) ∧
    ((rc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 ∧ STACK_MEM_HI.toNat ≤ (rc + ABI.accLamportsOffset).toNat ∧
      (rc + ABI.accLamportsOffset).toNat + 8 ≤ qv.toNat) ∧
    ((bd + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 ∧ STACK_MEM_HI.toNat ≤ (bd + ABI.accLamportsOffset).toNat ∧
      (bd + ABI.accLamportsOffset).toNat + 8 ≤ qv.toNat) ∧
    ((ep.dataPtr + EpochOff.claimedBids).toNat + 8 ≤ 2 ^ 64 ∧
      STACK_MEM_HI.toNat ≤ (ep.dataPtr + EpochOff.claimedBids).toNat ∧
      (ep.dataPtr + EpochOff.claimedBids).toNat + 8 ≤ qv.toNat) ∧
    ((ep.dataPtr + EpochOff.claimedQuote).toNat + 8 ≤ 2 ^ 64 ∧
      STACK_MEM_HI.toNat ≤ (ep.dataPtr + EpochOff.claimedQuote).toNat ∧
      (ep.dataPtr + EpochOff.claimedQuote).toNat + 8 ≤ qv.toNat) ∧
    ((cfg.dataPtr + RewOff.pendingClaims).toNat + 8 ≤ 2 ^ 64 ∧
      STACK_MEM_HI.toNat ≤ (cfg.dataPtr + RewOff.pendingClaims).toNat ∧
      (cfg.dataPtr + RewOff.pendingClaims).toNat + 8 ≤ qv.toNat) ∧
    ((cfg.dataPtr + RewOff.rolloverQuote).toNat + 8 ≤ 2 ^ 64 ∧
      STACK_MEM_HI.toNat ≤ (cfg.dataPtr + RewOff.rolloverQuote).toNat ∧
      (cfg.dataPtr + RewOff.rolloverQuote).toNat + 8 ≤ qv.toNat) ∧
    (bd.keyPtr.toNat + 32 ≤ 2 ^ 64 ∧ STACK_MEM_HI.toNat ≤ bd.keyPtr.toNat ∧
      bd.keyPtr.toNat + 32 ≤ qv.toNat) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hi, nw⟩ := G
  have lR := acc_lam rc (by omega)
  have lB := acc_lam bd (by omega)
  have mg : BidOff.magic.toNat = 0 := rfl
  have cB : EpochOff.claimedBids.toNat = 104 := rfl
  have cE : EpochOff.claimedQuote.toNat = 96 := rfl
  have cC : RewOff.pendingClaims.toNat = 376 := rfl
  have cR : RewOff.rolloverQuote.toNat = 368 := rfl
  have dpm := dp_add rc BidOff.magic (by omega)
  have hCB := dp_add ep EpochOff.claimedBids (by omega)
  have hE := dp_add ep EpochOff.claimedQuote (by omega)
  have hC := dp_add cfg RewOff.pendingClaims (by omega)
  have hR := dp_add cfg RewOff.rolloverQuote (by omega)
  have hKb : bd.keyPtr.toNat = bd.toNat + 8 := by
    have : ABI.accKeyOffset.toNat = 8 := rfl
    unfold AccountView.keyPtr
    rw [u64_add_toNat_noWrap (by omega), this]
  omega

theorem claimTail_succeeds (cfg ep rc bd au qv dt qm tp : AccountView)
    (epId totBids bidAmt payout : UInt64) (t : SvmState) (G : Geo cfg ep rc bd au qv dt qm tp)
    (hLam : (t.readU64 (bd + ABI.accLamportsOffset)).toNat +
      (t.readU64 (rc + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (sw : SweepIn t cfg ep totBids bidAmt payout)
    (room : 0 < payout.toNat → StackRoom t 449) (hp : 0 < payout.toNat → PosIn t cfg ep au qv dt qm tp payout) :
    ∃ u, claimTail cfg ep rc bd au qv dt qm tp epId totBids bidAmt payout t = .ok () u ∧
      TailPost cfg ep rc bd qv dt t u totBids bidAmt payout := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hi, nw⟩ := G
  have lR := acc_lam rc (by omega)
  have lB := acc_lam bd (by omega)
  have z0 : (0 : UInt64).toNat = 0 := rfl
  have hw : (BidOff.size >>> 3).toNat * 8 = 120 := rfl
  have dpR := dp_nat rc (by omega)
  have mg : BidOff.magic.toNat = 0 := rfl
  have dpm := dp_add rc BidOff.magic (by omega)
  have cB : EpochOff.claimedBids.toNat = 104 := rfl
  have cE : EpochOff.claimedQuote.toNat = 96 := rfl
  have cP : EpochOff.quotePaid.toNat = 72 := rfl
  have cC : RewOff.pendingClaims.toNat = 376 := rfl
  have cR : RewOff.rolloverQuote.toNat = 368 := rfl
  have hCB := dp_add ep EpochOff.claimedBids (by omega)
  have hE := dp_add ep EpochOff.claimedQuote (by omega)
  have hP := dp_add ep EpochOff.quotePaid (by omega)
  have hC := dp_add cfg RewOff.pendingClaims (by omega)
  have hR := dp_add cfg RewOff.rolloverQuote (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have sa : (64 : UInt64).toNat = 64 := rfl
  have hq := dp_add qv 64 (by omega)
  have hd := dp_add dt 64 (by omega)
  have hKb : bd.keyPtr.toNat = bd.toNat + 8 := by
    have : ABI.accKeyOffset.toNat = 8 := rfl
    unfold AccountView.keyPtr
    rw [u64_add_toNat_noWrap (by omega), this]
  unfold claimTail
  refine good_have _ _ _ _ ?_
  intro jp hjp
  subst hjp
  obtain ⟨z, run, mt, sp⟩ := zeroWords_total rc.dataPtr (BidOff.size >>> 3).toNat 0 (BidOff.size >>> 3) t rfl
  obtain ⟨-, -, frame⟩ := CPI.zeroWords_exact rc.dataPtr 0 (BidOff.size >>> 3) t z (by omega) run
  have I0 : TInv t (Sp rc.dataPtr 120) z := ⟨mt, sp, fun x hx => frame x (by
    unfold Sp at hx
    omega)⟩
  refine seq_u ⟨z, run, I0⟩ fun zc I0 => seq_w32 ?_
  have I1 := I0.w32 (rc.dataPtr + BidOff.magic) MAGIC_CLOSED (by omega) (fun x hx => by
    unfold Sp at hx ⊢
    omega)
  have eR := I1.rd64 (rc + ABI.accLamportsOffset) (by omega) (fun x hx => by
    unfold Sp at hx ⊢
    omega)
  refine seq_lam ?_
  rw [eR]
  have eB := I1.rd64 (bd + ABI.accLamportsOffset) (by omega) (fun x hx => by
    unfold Sp at hx ⊢
    omega)
  refine seq_lam ?_
  rw [eB]
  refine seq_add hLam ?_
  refine seq_setl ?_
  have I2 := (I1.mono (fun x hx => Or.inl hx : ∀ x, Sp rc.dataPtr 120 x → Wclose rc bd x)).w64
    (bd + ABI.accLamportsOffset) (t.readU64 (bd + ABI.accLamportsOffset) +
      t.readU64 (rc + ABI.accLamportsOffset)) (by omega) (fun x hx => Or.inr (Or.inl hx))
  refine seq_setl ?_
  have I3 : TInv t (Wclose rc bd) _ :=
    I2.w64 (rc + ABI.accLamportsOffset) 0 (by omega) (fun x hx => Or.inr (Or.inr hx))
  have eCB := I3.rd64 (ep.dataPtr + EpochOff.claimedBids) (by omega) (fun x hx => by
    simp only [Wclose, Sp] at hx ⊢
    omega)
  refine seq_ld rfl ?_
  rw [eCB]
  have tbLt := totBids.toNat_lt
  have hBidsNW : (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt sw.bids tbLt
  refine seq_add hBidsNW ?_
  refine seq_req (by
    have h1 := u64_add_toNat_noWrap hBidsNW
    have hb := sw.bids
    simp only [decide_eq_true_eq]
    exact UInt64.le_iff_toNat_le.mpr (by omega)) ?_
  refine seq_w64 ?_
  let zCB :=
    (((zc.writeU32 (rc.dataPtr + BidOff.magic) MAGIC_CLOSED).writeU64 (bd + ABI.accLamportsOffset)
      (t.readU64 (bd + ABI.accLamportsOffset) + t.readU64 (rc + ABI.accLamportsOffset))).writeU64
      (rc + ABI.accLamportsOffset) 0).writeU64 (ep.dataPtr + EpochOff.claimedBids)
      (t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt)
  have I_CB : TInv t (fun x => Wclose rc bd x ∨ Sp (ep.dataPtr + EpochOff.claimedBids) 8 x) zCB :=
    (I3.mono fun _ h => Or.inl h).w64 (ep.dataPtr + EpochOff.claimedBids)
      (t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt) (by omega) fun _ hx => Or.inr hx
  have agCB {a : UInt64} (hm : a.toNat + 8 ≤ ep.toNat + 88 + 104 ∨ rc.toNat ≤ a.toNat)
      (nwA : a.toNat + 8 ≤ 2 ^ 64)
      (hc : ∀ x, Sp a 8 x → ¬ Wclose rc bd x) : zCB.readU64 a = t.readU64 a :=
    I_CB.rd64 a nwA fun x hx => by
      rintro (hw | hcb)
      · exact hc x hx hw
      · unfold Sp at hx hcb
        omega
  have zCB_cl : zCB.readU64 (ep.dataPtr + EpochOff.claimedQuote) =
      t.readU64 (ep.dataPtr + EpochOff.claimedQuote) :=
    agCB (Or.inl (by omega)) (by omega) fun x hx hw => by
      simp only [Wclose, Sp] at hx hw
      omega
  have zCB_qp : zCB.readU64 (ep.dataPtr + EpochOff.quotePaid) =
      t.readU64 (ep.dataPtr + EpochOff.quotePaid) :=
    agCB (Or.inl (by omega)) (by omega) fun x hx hw => by
      simp only [Wclose, Sp] at hx hw
      omega
  have zCB_pd : zCB.readU64 (cfg.dataPtr + RewOff.pendingClaims) =
      t.readU64 (cfg.dataPtr + RewOff.pendingClaims) :=
    agCB (Or.inl (by omega)) (by omega) fun x hx hw => by
      simp only [Wclose, Sp] at hx hw
      omega
  have zCB_rl : zCB.readU64 (cfg.dataPtr + RewOff.rolloverQuote) =
      t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) :=
    agCB (Or.inl (by omega)) (by omega) fun x hx hw => by
      simp only [Wclose, Sp] at hx hw
      omega
  have hPdBase : payout.toNat ≤ (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat :=
    Nat.le_trans (Nat.le_add_right _ _) sw.pend
  refine claimTail_acct_ok cfg ep payout zCB _ _ o0 hi (by omega)
    (by
      rw [zCB_cl, zCB_qp]
      exact sw.claim)
    (by
      rw [zCB_pd]
      exact hPdBase)
    fun zA IA clA pdA => ?_
  have IA_full : TInv t (Wepoch cfg ep rc bd) zA :=
    (I_CB.mono fun _ h => h.elim (fun w => Or.inl w) (fun c => Or.inr (Or.inl c))).trans
      (IA.mono fun _ h => h.elim (fun c => Or.inr (Or.inr (Or.inl c)))
        (fun p => Or.inr (Or.inr (Or.inr (Or.inl p)))))
  have zA_qp : zA.readU64 (ep.dataPtr + EpochOff.quotePaid) =
      t.readU64 (ep.dataPtr + EpochOff.quotePaid) := by
    rw [← zCB_qp]
    exact IA.rd64 _ (by omega) fun x hx => by
      simp only [Sp] at hx ⊢
      omega
  have zA_rl : zA.readU64 (cfg.dataPtr + RewOff.rolloverQuote) =
      t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) := by
    rw [← zCB_rl]
    exact IA.rd64 _ (by omega) fun x hx => by
      simp only [Sp] at hx ⊢
      omega
  have hFinEq : (t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt = totBids) ↔
      ((t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat = totBids.toNat) := by
    constructor
    · intro h
      have := congrArg UInt64.toNat h
      rwa [u64_add_toNat_noWrap hBidsNW] at this
    · intro h
      apply UInt64.toNat_inj.mp
      rwa [u64_add_toNat_noWrap hBidsNW]
  have hPdSweep : 0 < totBids.toNat →
      t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt = totBids →
      (zA.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
        (zA.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat ≤
        (zA.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat := by
    intro htb hcb
    have hcb' := hFinEq.mp hcb
    have hf : 0 < totBids.toNat ∧
        (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat = totBids.toNat :=
      ⟨htb, hcb'⟩
    have hpd' := sw.pend
    rw [ite_eq_left hf] at hpd'
    rw [zA_qp, clA, pdA, zCB_cl, zCB_pd]
    omega
  have hRlSweep : 0 < totBids.toNat →
      t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt = totBids →
      (zA.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        ((zA.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
          (zA.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat) < 2 ^ 64 := by
    intro htb hcb
    have hcb' := hFinEq.mp hcb
    rw [zA_rl, zA_qp, clA, zCB_cl]
    exact sw.roll htb hcb'
  refine claimTail_sweep_ok cfg ep totBids
    (t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt) zA _ _ o0 hi (by omega)
    (by
      rw [zA_qp, clA, zCB_cl]
      exact sw.claim)
    hPdSweep hRlSweep fun zS IS clS pdS rlS => ?_
  have IS_full : TInv t (Wepoch cfg ep rc bd) zS :=
    IA_full.trans (IS.mono fun _ h => h.elim (fun c => Or.inr (Or.inr (Or.inl c)))
      (fun h' => h'.elim (fun p => Or.inr (Or.inr (Or.inr (Or.inl p))))
        (fun r => Or.inr (Or.inr (Or.inr (Or.inr r))))))
  -- Close facts at zCB survive IA and IS
  obtain ⟨m3, r3, b3⟩ := close_facts zc rc bd (t.readU64 (bd + ABI.accLamportsOffset) +
    t.readU64 (rc + ABI.accLamportsOffset)) o2 (by omega)
  have zCB_magic : zCB.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED := by
    rw [← m3]
    exact readU32_eq_of_mem_agree (by omega) fun x hx =>
      CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by
        unfold inSpanNat at hx
        omega)
  have zCB_rcLam : zCB.readU64 (rc + ABI.accLamportsOffset) = 0 := by
    rw [← r3]
    exact readU64_eq_of_mem_agree (by omega) fun x hx =>
      CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by
        unfold inSpanNat at hx
        omega)
  have zCB_bdLam : zCB.readU64 (bd + ABI.accLamportsOffset) =
      t.readU64 (bd + ABI.accLamportsOffset) + t.readU64 (rc + ABI.accLamportsOffset) := by
    rw [← b3]
    exact readU64_eq_of_mem_agree (by omega) fun x hx =>
      CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by
        unfold inSpanNat at hx
        omega)
  have zCB_bids : zCB.readU64 (ep.dataPtr + EpochOff.claimedBids) =
      t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt :=
    readU64_writeU64_same' _ _ _
  have IA_IS : TInv zCB (fun x => Sp (ep.dataPtr + EpochOff.claimedQuote) 8 x ∨
      Sp (cfg.dataPtr + RewOff.pendingClaims) 8 x ∨
      Sp (cfg.dataPtr + RewOff.rolloverQuote) 8 x) zS :=
    (IA.mono fun _ h => h.elim Or.inl (fun p => Or.inr (Or.inl p))).trans IS
  have zS_magic : zS.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED := by
    rw [← zCB_magic]
    exact IA_IS.rd32 _ (by omega) fun x hx => by
      simp only [Sp] at hx ⊢
      omega
  have zS_rcLam : zS.readU64 (rc + ABI.accLamportsOffset) = 0 := by
    rw [← zCB_rcLam]
    exact IA_IS.rd64 _ (by omega) fun x hx => by
      simp only [Sp] at hx ⊢
      omega
  have zS_bdLam : zS.readU64 (bd + ABI.accLamportsOffset) =
      t.readU64 (bd + ABI.accLamportsOffset) + t.readU64 (rc + ABI.accLamportsOffset) := by
    rw [← zCB_bdLam]
    exact IA_IS.rd64 _ (by omega) fun x hx => by
      simp only [Sp] at hx ⊢
      omega
  have zS_bids : zS.readU64 (ep.dataPtr + EpochOff.claimedBids) =
      t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt := by
    rw [← zCB_bids]
    exact IA_IS.rd64 _ (by omega) fun x hx => by
      simp only [Sp] at hx ⊢
      omega
  have zS_clNat : (zS.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
      (t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat +
        (if 0 < totBids.toNat ∧
            (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat = totBids.toNat
          then (t.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
            ((t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat)
          else 0) := by
    rw [clS, zA_qp, clA, zCB_cl]
    simp only [hFinEq]
  have zS_pdNat : (zS.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
      (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat -
        (payout.toNat + (if 0 < totBids.toNat ∧
            (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat = totBids.toNat
          then (t.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
            ((t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat)
          else 0)) := by
    rw [pdS, zA_qp, clA, pdA, zCB_cl, zCB_pd]
    simp only [hFinEq]
    omega
  have zS_rlNat : (zS.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
      (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        (if 0 < totBids.toNat ∧
            (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat = totBids.toNat
          then (t.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
            ((t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat)
          else 0) := by
    rw [rlS, zA_rl, zA_qp, clA, zCB_cl]
    simp only [hFinEq]
  have zS_bkp : readPubkey zS bd.keyPtr = readPubkey t bd.keyPtr :=
    IS_full.rdPk bd.keyPtr (by omega) fun x hx => by
      simp only [Wepoch, Wclose, Sp] at hx ⊢
      omega
  have cA : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
  have dq := dp_add qv SPL_TOKEN_AMOUNT_OFF (by omega)
  have dd := dp_add dt SPL_TOKEN_AMOUNT_OFF (by omega)
  have zS_qv : splBalance zS qv = splBalance t qv := by
    unfold splBalance
    exact IS_full.rd64 _ (by omega) fun x hx => by
      simp only [Wepoch, Wclose, Sp] at hx ⊢
      omega
  have zS_dt : splBalance zS dt = splBalance t dt := by
    unfold splBalance
    exact IS_full.rd64 _ (by omega) fun x hx => by
      simp only [Wepoch, Wclose, Sp] at hx ⊢
      omega
  by_cases hc : payout > 0
  · rw [ite_eq_left hc]
    have hpos : 0 < payout.toNat := UInt64.lt_iff_toNat_lt.mp hc
    have R := hp hpos
    have cQ : RewOff.quoteDecimals.toNat = 6 := rfl
    have cB : RewOff.pdaBump.toNat = 4 := rfl
    have hQ := dp_add cfg RewOff.quoteDecimals (by omega)
    have hB := dp_add cfg RewOff.pdaBump (by omega)
    have hK : cfg.keyPtr.toNat = cfg.toNat + 8 := by
      have : ABI.accKeyOffset.toNat = 8 := rfl
      unfold AccountView.keyPtr
      rw [u64_add_toNat_noWrap (by omega), this]
    have rQ := IS_full.rd8 (cfg.dataPtr + RewOff.quoteDecimals) fun x hx => by
      simp only [Wepoch, Wclose, Sp] at hx ⊢
      omega
    refine seq_ld rfl ?_
    rw [rQ]
    have rBp := IS_full.rd8 (cfg.dataPtr + RewOff.pdaBump) fun x hx => by
      simp only [Wepoch, Wclose, Sp] at hx ⊢
      omega
    refine seq_ld rfl ?_
    rw [rBp]
    have above : ∀ x : UInt64, au.toNat ≤ x.toNat → ¬ Wepoch cfg ep rc bd x := by
      intro x hx
      simp only [Wepoch, Wclose, Sp]
      omega
    have memS {a sz : UInt64} (h : au.toNat ≤ a.toNat) : memEqRange zS.mem t.mem a sz :=
      fun x hx => IS_full.2.2 x (above x (Nat.le_trans h hx.1))
    obtain ⟨kT, kV, kM, kD, kA, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, bV, bD⟩ :=
      acct_reads (memS (a := tp) (by omega)) (memS (a := qv) (by omega)) (memS (a := qm) (by omega))
        (memS (a := dt) (by omega)) (memS (a := au) (by omega)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have spl := transfer_transport R.spl IS_full.1 R.base R.linked (memS (by omega))
      (memS (by omega)) (memS (by omega)) (memS (by omega)) (memS (by omega))
    have rK := IS_full.rdPk cfg.keyPtr (by omega) fun x hx => by
      simp only [Wepoch, Wclose, Sp] at hx ⊢
      omega
    obtain ⟨t1, run1, post⟩ := tokenTransferCheckedSigned_exec_ok_general (seed := cfg.keyPtr) spl
      ⟨IS_full.2.1 ▸ (room hpos).1, IS_full.2.1 ▸ (room hpos).2⟩ ⟨by omega, by omega⟩
      (IS_full.1.2.1 ▸ R.callerLen) (pda_transport IS_full cfg au rK kA _ R.pda) (kA ▸ R.off)
    refine seq_u ⟨t1, run1, post⟩ fun t2 post => seq_ld rfl ⟨_, rfl, ?_⟩
    have out64 (a : UInt64) (nwA : a.toNat + 8 ≤ 2 ^ 64) (hhi : STACK_MEM_HI.toNat ≤ a.toNat)
        (hlo : a.toNat + 8 ≤ qv.toNat) : t2.readU64 a = zS.readU64 a :=
      DoStep.readU64_eq_of_mem_eq_outside nwA post.memory fun x hx h => by
        simp only [stackOrRegion, transferBalanceWrites, inSpan, h8] at hx h
        omega
    have out32 (a : UInt64) (nwA : a.toNat + 4 ≤ 2 ^ 64) (hhi : STACK_MEM_HI.toNat ≤ a.toNat)
        (hlo : a.toNat + 4 ≤ qv.toNat) : t2.readU32 a = zS.readU32 a :=
      DoStep.readU32_eq_of_mem_eq_outside nwA post.memory fun x hx h => by
        simp only [stackOrRegion, transferBalanceWrites, inSpan, h4] at hx h
        omega
    have outPk (a : UInt64) (nwA : a.toNat + 32 ≤ 2 ^ 64) (hhi : STACK_MEM_HI.toNat ≤ a.toNat)
        (hlo : a.toNat + 32 ≤ qv.toNat) : readPubkey t2 a = readPubkey zS a :=
      DoStep.readPubkey_eq_of_mem_eq_outside nwA post.memory fun x hx h => by
        simp only [stackOrRegion, transferBalanceWrites, inSpan, h8, h32] at hx h
        omega
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := geo_claim_bounds ⟨o0, o1, o2, o3, o4, o5, o6, o7, hi, nw⟩
    have eMagic := out32 (rc.dataPtr + BidOff.magic) b0.1 b0.2.1 b0.2.2
    have eRc := out64 (rc + ABI.accLamportsOffset) b1.1 b1.2.1 b1.2.2
    have eBd := out64 (bd + ABI.accLamportsOffset) b2.1 b2.2.1 b2.2.2
    have eBids := out64 (ep.dataPtr + EpochOff.claimedBids) b3.1 b3.2.1 b3.2.2
    have eCl := out64 (ep.dataPtr + EpochOff.claimedQuote) b4.1 b4.2.1 b4.2.2
    have ePd := out64 (cfg.dataPtr + RewOff.pendingClaims) b5.1 b5.2.1 b5.2.2
    have eRl := out64 (cfg.dataPtr + RewOff.rolloverQuote) b6.1 b6.2.1 b6.2.2
    have eBk := outPk bd.keyPtr b7.1 b7.2.1 b7.2.2
    apply TailPost.logs
    unfold TailPost
    refine ⟨eMagic.trans zS_magic, eRc.trans zS_rcLam, eBd.trans zS_bdLam, eBids.trans zS_bids,
      (congrArg UInt64.toNat eCl).trans zS_clNat, ?_, (congrArg UInt64.toNat ePd).trans zS_pdNat,
      (congrArg UInt64.toNat eRl).trans zS_rlNat, ?_, fun _ => ⟨?_, ?_⟩, fun hz => absurd hpos (by
        rw [hz]
        exact fun h => absurd h (by decide)), eBk.trans zS_bkp⟩
    · rw [ePd, eRl, zS_pdNat, zS_rlNat]
      exact nat_3bucket_conserve _ _ _ _ sw.pend
    · intro hfin
      apply UInt64.toNat_inj.mp
      change (t2.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
        (t.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat
      rw [eCl, zS_clNat, ite_eq_left hfin]
      exact nat_final_claimed _ _ _ sw.claim
    · show splBalance t2 qv = _
      rw [post.sourceBalance, bV]
    · show splBalance t2 dt = _
      rw [post.destBalance, bD]
  · have hz : ¬ ((payout : UInt64) > 0) := hc
    simp only [hz, ↓reduceIte]
    refine seq_ld rfl ?_
    have p0 : payout = 0 := by
      apply UInt64.toNat_inj.mp
      have : ¬ 0 < payout.toNat := fun h' => hc (UInt64.lt_iff_toNat_lt.mpr h')
      omega
    refine ⟨_, rfl, ?_⟩
    apply TailPost.logs
    unfold TailPost
    refine ⟨zS_magic, zS_rcLam, zS_bdLam, zS_bids, zS_clNat, ?_, zS_pdNat, zS_rlNat, ?_,
      fun h => absurd h (fun h' => hc (UInt64.lt_iff_toNat_lt.mpr h')),
      fun _ => ⟨zS_qv, zS_dt⟩, zS_bkp⟩
    · rw [zS_pdNat, zS_rlNat]
      exact nat_3bucket_conserve _ _ _ _ sw.pend
    · intro hfin
      apply UInt64.toNat_inj.mp
      rw [zS_clNat, ite_eq_left hfin]
      exact nat_final_claimed _ _ _ sw.claim

/-- A payout of zero needs no SPL transfer, and leaves SPL balances untouched while closing the
    receipt and sweeping any final-receipt rounding dust. -/
theorem claimTail_zero_succeeds (cfg ep rc bd au qv dt qm tp : AccountView)
    (epId totBids bidAmt : UInt64) (t : SvmState) (G : Geo cfg ep rc bd au qv dt qm tp)
    (hLam : (t.readU64 (bd + ABI.accLamportsOffset)).toNat +
      (t.readU64 (rc + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (sw : SweepIn t cfg ep totBids bidAmt 0) :
    ∃ u, claimTail cfg ep rc bd au qv dt qm tp epId totBids bidAmt 0 t = .ok () u ∧
      TailPost cfg ep rc bd qv dt t u totBids bidAmt 0 :=
  claimTail_succeeds cfg ep rc bd au qv dt qm tp epId totBids bidAmt 0 t G hLam sw
    (fun h => absurd h (by decide)) fun h => absurd h (by decide)

/-- A positive payout executes the PDA-signed SPL transfer, debiting the vault. -/
theorem claimTail_pos_succeeds (cfg ep rc bd au qv dt qm tp : AccountView)
    (epId totBids bidAmt payout : UInt64) (t : SvmState) (G : Geo cfg ep rc bd au qv dt qm tp)
    (hLam : (t.readU64 (bd + ABI.accLamportsOffset)).toNat +
      (t.readU64 (rc + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (sw : SweepIn t cfg ep totBids bidAmt payout) (room : StackRoom t 449)
    (R : PosIn t cfg ep au qv dt qm tp payout) :
    ∃ u, claimTail cfg ep rc bd au qv dt qm tp epId totBids bidAmt payout t = .ok () u ∧
      TailPost cfg ep rc bd qv dt t u totBids bidAmt payout :=
  claimTail_succeeds cfg ep rc bd au qv dt qm tp epId totBids bidAmt payout t G hLam sw
    (fun _ => room) fun _ => R

theorem stride_big {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) {k : Nat} (hk : k < accs.length)
    (nd : (accs[k]'hk).isDup = false) : 10336 ≤ (accs[k]'hk).stride.toNat := by
  have hs := valid.slotsValid k hk
  unfold ValidAccSlot at hs
  simp only [nd, Bool.false_eq_true, ↓reduceIte] at hs
  have hb := accStride_bounds (accs[k]'hk).dataLen hs.2.2.2.2.2.2.2.2
  have e : (accs[k]'hk).stride = ((accs[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, nd]
  rw [e]
  have h10 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  omega

/-- Nine non-duplicate serialized slots are laid out in order, so the claim geometry holds. -/
theorem geo_of_valid {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) (len : 9 ≤ accs.length)
    (nd : ∀ k, (hk : k < accs.length) → k < 9 → (accs[k]'hk).isDup = false) :
    Geo (accPtr ACC_MEM_LO accs 0) (accPtr ACC_MEM_LO accs 1) (accPtr ACC_MEM_LO accs 2)
      (accPtr ACC_MEM_LO accs 3) (accPtr ACC_MEM_LO accs 4) (accPtr ACC_MEM_LO accs 5)
      (accPtr ACC_MEM_LO accs 6) (accPtr ACC_MEM_LO accs 7) (accPtr ACC_MEM_LO accs 8) := by
  have step (k : Nat) (hk : k < 9) :
      (accPtr ACC_MEM_LO accs k).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs (k + 1)).toNat := by
    have hl : k < accs.length := by omega
    have a := valid.accPtr_toNat (Nat.le_of_lt hl)
    have b := valid.accPtr_toNat (show k + 1 ≤ accs.length by omega)
    have c := accOffsetNat_succ hl
    have d := stride_big valid hl (nd k hl hk)
    omega
  have s0 : (accPtr ACC_MEM_LO accs 0).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 1).toNat :=
    step 0 (by omega)
  have s1 : (accPtr ACC_MEM_LO accs 1).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 2).toNat :=
    step 1 (by omega)
  have s2 : (accPtr ACC_MEM_LO accs 2).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 3).toNat :=
    step 2 (by omega)
  have s3 : (accPtr ACC_MEM_LO accs 3).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 4).toNat :=
    step 3 (by omega)
  have s4 : (accPtr ACC_MEM_LO accs 4).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 5).toNat :=
    step 4 (by omega)
  have s5 : (accPtr ACC_MEM_LO accs 5).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 6).toNat :=
    step 5 (by omega)
  have s6 : (accPtr ACC_MEM_LO accs 6).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 7).toNat :=
    step 6 (by omega)
  have s7 : (accPtr ACC_MEM_LO accs 7).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 8).toNat :=
    step 7 (by omega)
  have a8 := valid.accPtr_toNat (show 8 ≤ accs.length by omega)
  have a0 := valid.accPtr_toNat (show 0 ≤ accs.length by omega)
  have hl : 8 < accs.length := by omega
  have tot := accOffsetNat_add_stride_le_total hl
  have big := stride_big valid hl (nd 8 hl (by omega))
  have no := valid.noWrap
  have lo := valid.aboveAccLo
  have sep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have o : accOffsetNat accs 0 = 0 := by
    cases accs
    · rfl
    · rfl
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The paying-branch inputs survive a stack-only step (`mulDiv64`) that keeps account memory. -/
theorem PosIn.of_fr {s t : SvmState} {cfg ep rc bd au qv dt qm tp : AccountView} {payout : UInt64}
    (G : Geo cfg ep rc bd au qv dt qm tp) (M : TailMeta s t) (F : MemStackOr s t (fun _ => False))
    (R : PosIn s cfg ep au qv dt qm tp payout) : PosIn t cfg ep au qv dt qm tp payout := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hi, nw⟩ := G
  have hE : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x := fun x hx =>
    F x fun h => h.elim (fun a => absurd hx (by omega)) id
  have ag8 (a : UInt64) (hlo : STACK_MEM_HI.toNat ≤ a.toNat) : t.readU8 a = s.readU8 a := hE a hlo
  have ag64 (a : UInt64) (hlo : STACK_MEM_HI.toNat ≤ a.toNat) (n : a.toNat + 8 ≤ 2 ^ 64) :
      t.readU64 a = s.readU64 a :=
    readU64_eq_of_mem_agree n fun x hx => hE x (Nat.le_trans hlo hx.1)
  have agPk (a : UInt64) (hlo : STACK_MEM_HI.toNat ≤ a.toNat) (n : a.toNat + 32 ≤ 2 ^ 64) :
      readPubkey t a = readPubkey s a :=
    readPubkey_eq_of_mem_agree n fun x hx => hE x (Nat.le_trans hlo hx.1)
  have mem {a : UInt64} {sz : UInt64} (h : STACK_MEM_HI.toNat ≤ a.toNat) : memEqRange t.mem s.mem a sz :=
    fun x hx => hE x (Nat.le_trans h hx.1)
  have cE : EpochOff.claimedQuote.toNat = 96 := rfl
  have cP : EpochOff.quotePaid.toNat = 72 := rfl
  have cC : RewOff.pendingClaims.toNat = 376 := rfl
  have cQ : RewOff.quoteDecimals.toNat = 6 := rfl
  have cB : RewOff.pdaBump.toNat = 4 := rfl
  have hE' := dp_add ep EpochOff.claimedQuote (by omega)
  have hP := dp_add ep EpochOff.quotePaid (by omega)
  have hC := dp_add cfg RewOff.pendingClaims (by omega)
  have hQ := dp_add cfg RewOff.quoteDecimals (by omega)
  have hB := dp_add cfg RewOff.pdaBump (by omega)
  have hK : cfg.keyPtr.toNat = cfg.toNat + 8 := by
    have : ABI.accKeyOffset.toNat = 8 := rfl
    unfold AccountView.keyPtr
    rw [u64_add_toNat_noWrap (by omega), this]
  have hA : au.keyPtr.toNat = au.toNat + 8 := by
    have : ABI.accKeyOffset.toNat = 8 := rfl
    unfold AccountView.keyPtr
    rw [u64_add_toNat_noWrap (by omega), this]
  have kA : accKey t au = accKey s au := agPk au.keyPtr (by omega) (by omega)
  have spl := transfer_transport R.spl M R.base R.linked (mem (by omega)) (mem (by omega))
    (mem (by omega)) (mem (by omega)) (mem (by omega))
  rw [← ag8 _ (by omega)] at spl
  refine ⟨M.2.2.2.2.1.trans R.base, M.2.2.2.2.2.trans R.linked, M.2.1 ▸ R.callerLen, ?_, ?_, spl, ?_, ?_⟩
  · rw [ag64 _ (by omega) (by omega), ag64 _ (by omega) (by omega)]
    exact R.claim
  · rw [ag64 _ (by omega) (by omega)]
    exact R.pend
  · rw [agPk _ (by omega) (by omega), ag8 _ (by omega), M.2.1, kA]
    exact R.pda
  · rw [kA]
    exact R.off

theorem nodup_of_guard {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) {k : Nat} (hk : k < accs.length)
    (h : (s.readU8 (accPtr ACC_MEM_LO accs k) == ABI.nonDupMarker) = true) :
    (accs[k]'hk).isDup = false := by
  have hs := valid.slotsValid k hk
  unfold ValidAccSlot at hs
  by_cases d : (accs[k]'hk).isDup = true
  · simp only [d, ↓reduceIte] at hs
    have e : s.readU8 (accPtr ACC_MEM_LO accs k) = ABI.nonDupMarker := beq_iff_eq.mp h
    exact absurd (hs.1.symm.trans e) hs.2
  · exact Bool.eq_false_iff.mpr d

/-- Accounting and dust-sweep inputs survive a stack-only step (`mulDiv64`) that keeps account memory. -/
theorem SweepIn.of_fr {s t : SvmState} {cfg ep rc bd au qv dt qm tp : AccountView}
    {totBids bidAmt payout : UInt64} (G : Geo cfg ep rc bd au qv dt qm tp)
    (F : MemStackOr s t (fun _ => False)) (S : SweepIn s cfg ep totBids bidAmt payout) :
    SweepIn t cfg ep totBids bidAmt payout := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hi, nw⟩ := G
  have hE : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x := fun x hx =>
    F x fun h => h.elim (fun a => absurd hx (by omega)) id
  have ag64 (a : UInt64) (hlo : STACK_MEM_HI.toNat ≤ a.toNat) (n : a.toNat + 8 ≤ 2 ^ 64) :
      t.readU64 a = s.readU64 a :=
    readU64_eq_of_mem_agree n fun x hx => hE x (Nat.le_trans hlo hx.1)
  have cB : EpochOff.claimedBids.toNat = 104 := rfl
  have cE : EpochOff.claimedQuote.toNat = 96 := rfl
  have cP : EpochOff.quotePaid.toNat = 72 := rfl
  have cC : RewOff.pendingClaims.toNat = 376 := rfl
  have cR : RewOff.rolloverQuote.toNat = 368 := rfl
  have hCB := dp_add ep EpochOff.claimedBids (by omega)
  have hE' := dp_add ep EpochOff.claimedQuote (by omega)
  have hP := dp_add ep EpochOff.quotePaid (by omega)
  have hC := dp_add cfg RewOff.pendingClaims (by omega)
  have hR := dp_add cfg RewOff.rolloverQuote (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ag64 _ (by omega) (by omega)]
    exact S.bids
  · rw [ag64 _ (by omega) (by omega), ag64 _ (by omega) (by omega)]
    exact S.claim
  · rw [ag64 _ (by omega) (by omega), ag64 _ (by omega) (by omega), ag64 _ (by omega) (by omega),
      ag64 _ (by omega) (by omega)]
    exact S.pend
  · rw [ag64 _ (by omega) (by omega), ag64 _ (by omega) (by omega), ag64 _ (by omega) (by omega),
      ag64 _ (by omega) (by omega)]
    exact S.roll

/-- What the tail leaves behind, read at the parsed state `s`: unconditional receipt closure, rent sweep,
and bidder-key preservation, plus the full `TailPost` at the floor payout (or at payout zero otherwise). -/
def ClaimPost (cfg ep rc bd qv dt : AccountView) (s u : SvmState) : Prop :=
  u.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED ∧
  u.readU64 (rc + ABI.accLamportsOffset) = 0 ∧
  u.readU64 (bd + ABI.accLamportsOffset) =
    s.readU64 (bd + ABI.accLamportsOffset) + s.readU64 (rc + ABI.accLamportsOffset) ∧
  readPubkey u bd.keyPtr = readPubkey s bd.keyPtr ∧
  (0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat → 0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
    ∀ r : UInt64, r.toNat = floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
      (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat →
      TailPost cfg ep rc bd qv dt s u (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU64 (rc.dataPtr + BidOff.amount)) r) ∧
  (¬ (0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat ∧
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) →
    TailPost cfg ep rc bd qv dt s u (s.readU64 (ep.dataPtr + EpochOff.totalBids))
      (s.readU64 (rc.dataPtr + BidOff.amount)) 0)

/-- Tail post-conditions transport from the stack-frame state `t` back to the parsed state `s`. -/
theorem TailPost.to_s {cfg ep rc bd qv dt : AccountView} {s t u : SvmState} {tb ba r : UInt64}
    (e1 : t.readU64 (bd + ABI.accLamportsOffset) = s.readU64 (bd + ABI.accLamportsOffset))
    (e2 : t.readU64 (rc + ABI.accLamportsOffset) = s.readU64 (rc + ABI.accLamportsOffset))
    (e3 : t.readU64 (ep.dataPtr + EpochOff.claimedQuote) = s.readU64 (ep.dataPtr + EpochOff.claimedQuote))
    (e4 : t.readU64 (cfg.dataPtr + RewOff.pendingClaims) = s.readU64 (cfg.dataPtr + RewOff.pendingClaims))
    (e5 : t.readU64 (ep.dataPtr + EpochOff.claimedBids) = s.readU64 (ep.dataPtr + EpochOff.claimedBids))
    (e6 : t.readU64 (ep.dataPtr + EpochOff.quotePaid) = s.readU64 (ep.dataPtr + EpochOff.quotePaid))
    (e7 : t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) = s.readU64 (cfg.dataPtr + RewOff.rolloverQuote))
    (e8 : splBalance t qv = splBalance s qv) (e9 : splBalance t dt = splBalance s dt)
    (e10 : readPubkey t bd.keyPtr = readPubkey s bd.keyPtr) (h : TailPost cfg ep rc bd qv dt t u tb ba r) :
    TailPost cfg ep rc bd qv dt s u tb ba r := by
  unfold TailPost at h ⊢
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] at h
  exact h

theorem fr_agree {s t : SvmState} (F : MemStackOr s t (fun _ => False)) :
    ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x := fun x hx =>
  F x fun h => h.elim (fun a => absurd hx (by omega)) id

/-- **Constructive compiled `handleClaimQuote` existence.** From a serialized nine-account entry state
whose guards all pass, the real handler succeeds, closes the receipt, sweeps its rent, updates
`claimedBids`, `claimedQuote`, `pendingClaims`, and `rolloverQuote` (sweeping rounding dust on final
receipt closure), and (for a positive floor payout) moves exactly that payout from the vault. -/
theorem handleClaimQuote_exists {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    {cfg ep rc bd au qv dt qm tp : AccountView}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) (len : 9 ≤ accs.length)
    (h0 : cfg = accPtr ACC_MEM_LO accs 0) (h1 : ep = accPtr ACC_MEM_LO accs 1)
    (h2 : rc = accPtr ACC_MEM_LO accs 2) (h3 : bd = accPtr ACC_MEM_LO accs 3)
    (h4 : au = accPtr ACC_MEM_LO accs 4) (h5 : qv = accPtr ACC_MEM_LO accs 5)
    (h6 : dt = accPtr ACC_MEM_LO accs 6) (h7 : qm = accPtr ACC_MEM_LO accs 7)
    (h8 : tp = accPtr ACC_MEM_LO accs 8)
    (G : ClaimGuards s (UInt64.ofNat accs.length) cfg ep rc bd au qv dt qm tp
      (afterAccsPtr ACC_MEM_LO accs + 8 + ixLen))
    (room : StackRoom s 457)
    (lam : (s.readU64 (bd + ABI.accLamportsOffset)).toNat + (s.readU64 (rc + ABI.accLamportsOffset)).toNat <
      2 ^ 64)
    (sw0 : ¬ (0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat ∧
        0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) →
      SweepIn s cfg ep (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU64 (rc.dataPtr + BidOff.amount)) 0)
    (fit : 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat →
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
      (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat + (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat <
        2 ^ 64 ∧ floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
          (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
          (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat <
          2 ^ 64)
    (swPos : ∀ r : UInt64, 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat →
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
      r.toNat = floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
        (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat →
      SweepIn s cfg ep (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU64 (rc.dataPtr + BidOff.amount)) r)
    (pos : ∀ r : UInt64, 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat →
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
      r.toNat = floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
        (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat →
      0 < r.toNat → PosIn s cfg ep au qv dt qm tp r) :
    ∃ u, handleClaimQuote ACC_MEM_LO s = .ok () u ∧ ClaimPost cfg ep rc bd qv dt s u := by
  have nd : ∀ k, (hk : k < accs.length) → k < 9 → (accs[k]'hk).isDup = false := by
    intro k hk h9
    subst h0 h1 h2 h3 h4 h5 h6 h7 h8
    match k, hk with
    | 0, hk => exact nodup_of_guard valid hk G.nd0
    | 1, hk => exact nodup_of_guard valid hk G.nd1
    | 2, hk => exact nodup_of_guard valid hk G.nd2
    | 3, hk => exact nodup_of_guard valid hk G.nd3
    | 4, hk => exact nodup_of_guard valid hk G.nd4
    | 5, hk => exact nodup_of_guard valid hk G.nd5
    | 6, hk => exact nodup_of_guard valid hk G.nd6
    | 7, hk => exact nodup_of_guard valid hk G.nd7
    | 8, hk => exact nodup_of_guard valid hk G.nd8
    | k + 9, _ => omega
  have geo := geo_of_valid valid len nd
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8
  refine handleClaimQuote_reduces_to_tail valid.parseIxOnly_valid
    (valid.nextCursor_at (k := 0) (by omega)) (valid.nextCursor_at (k := 1) (by omega))
    (valid.nextCursor_at (k := 2) (by omega)) (valid.nextCursor_at (k := 3) (by omega))
    (valid.nextCursor_at (k := 4) (by omega)) (valid.nextCursor_at (k := 5) (by omega))
    (valid.nextCursor_at (k := 6) (by omega)) (valid.nextCursor_at (k := 7) (by omega)) G ?_ ?_
  · intro hz
    have hzNat : ¬ (0 < (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO accs 2) + BidOff.amount)).toNat ∧
        0 < (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO accs 1) + EpochOff.totalBids)).toNat) := fun h =>
      hz ⟨UInt64.lt_iff_toNat_lt.mpr h.1, UInt64.lt_iff_toNat_lt.mpr h.2⟩
    obtain ⟨u, run, hP⟩ := claimTail_zero_succeeds _ _ _ _ _ _ _ _ _ _ _ _ s geo lam (sw0 hzNat)
    exact ⟨u, run, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2,
      fun a b => absurd ⟨UInt64.lt_iff_toNat_lt.mpr a, UInt64.lt_iff_toNat_lt.mpr b⟩ hz,
      fun _ => hP⟩
  · intro hA hB
    have ha := UInt64.lt_iff_toNat_lt.mp hA
    have hb := UInt64.lt_iff_toNat_lt.mp hB
    obtain ⟨hsum, hfl⟩ := fit ha hb
    refine ⟨hsum, hfl, room.mono (by decide), fun r t fr mt hr => ?_⟩
    obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hi, nw⟩ := geo
    have hE := fr_agree fr.2
    have st1 := fr.1.1
    have st2 := fr.1.2
    have rm1 := room.1
    have rm2 := room.2
    have roomT : StackRoom t 449 := ⟨by omega, by omega⟩
    have lB := acc_lam (accPtr ACC_MEM_LO accs 3) (by omega)
    have lR := acc_lam (accPtr ACC_MEM_LO accs 2) (by omega)
    have agL (a : UInt64) (hlo : STACK_MEM_HI.toNat ≤ a.toNat) (n : a.toNat + 8 ≤ 2 ^ 64) :
        t.readU64 a = s.readU64 a :=
      readU64_eq_of_mem_agree n fun x hx => hE x (Nat.le_trans hlo hx.1)
    have lamT : (t.readU64 (accPtr ACC_MEM_LO accs 3 + ABI.accLamportsOffset)).toNat +
        (t.readU64 (accPtr ACC_MEM_LO accs 2 + ABI.accLamportsOffset)).toNat < 2 ^ 64 := by
      rw [agL _ (by omega) (by omega), agL _ (by omega) (by omega)]
      exact lam
    have geo' : Geo (accPtr ACC_MEM_LO accs 0) (accPtr ACC_MEM_LO accs 1) (accPtr ACC_MEM_LO accs 2)
        (accPtr ACC_MEM_LO accs 3) (accPtr ACC_MEM_LO accs 4) (accPtr ACC_MEM_LO accs 5)
        (accPtr ACC_MEM_LO accs 6) (accPtr ACC_MEM_LO accs 7) (accPtr ACC_MEM_LO accs 8) :=
      ⟨o0, o1, o2, o3, o4, o5, o6, o7, hi, nw⟩
    have cA : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
    have cE : EpochOff.claimedQuote.toNat = 96 := rfl
    have cB : EpochOff.claimedBids.toNat = 104 := rfl
    have cP : EpochOff.quotePaid.toNat = 72 := rfl
    have cT : EpochOff.totalBids.toNat = 64 := rfl
    have cBa : BidOff.amount.toNat = 112 := rfl
    have cC : RewOff.pendingClaims.toNat = 376 := rfl
    have cR : RewOff.rolloverQuote.toNat = 368 := rfl
    have dq := dp_add (accPtr ACC_MEM_LO accs 5) SPL_TOKEN_AMOUNT_OFF (by omega)
    have dd := dp_add (accPtr ACC_MEM_LO accs 6) SPL_TOKEN_AMOUNT_OFF (by omega)
    have de := dp_add (accPtr ACC_MEM_LO accs 1) EpochOff.claimedQuote (by omega)
    have deb := dp_add (accPtr ACC_MEM_LO accs 1) EpochOff.claimedBids (by omega)
    have dep := dp_add (accPtr ACC_MEM_LO accs 1) EpochOff.quotePaid (by omega)
    have det := dp_add (accPtr ACC_MEM_LO accs 1) EpochOff.totalBids (by omega)
    have dba := dp_add (accPtr ACC_MEM_LO accs 2) BidOff.amount (by omega)
    have dc := dp_add (accPtr ACC_MEM_LO accs 0) RewOff.pendingClaims (by omega)
    have dcr := dp_add (accPtr ACC_MEM_LO accs 0) RewOff.rolloverQuote (by omega)
    have hKb : (AccountView.keyPtr (accPtr ACC_MEM_LO accs 3)).toNat = (accPtr ACC_MEM_LO accs 3).toNat + 8 := by
      have : ABI.accKeyOffset.toNat = 8 := rfl
      unfold AccountView.keyPtr
      rw [u64_add_toNat_noWrap (by omega), this]
    have toS {u : SvmState} {r : UInt64} (h : TailPost (accPtr ACC_MEM_LO accs 0) (accPtr ACC_MEM_LO accs 1)
        (accPtr ACC_MEM_LO accs 2) (accPtr ACC_MEM_LO accs 3) (accPtr ACC_MEM_LO accs 5)
        (accPtr ACC_MEM_LO accs 6) t u
        (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO accs 1) + EpochOff.totalBids))
        (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO accs 2) + BidOff.amount)) r) :
        TailPost (accPtr ACC_MEM_LO accs 0) (accPtr ACC_MEM_LO accs 1) (accPtr ACC_MEM_LO accs 2)
          (accPtr ACC_MEM_LO accs 3) (accPtr ACC_MEM_LO accs 5) (accPtr ACC_MEM_LO accs 6) s u
          (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO accs 1) + EpochOff.totalBids))
          (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO accs 2) + BidOff.amount)) r :=
      TailPost.to_s (agL _ (by omega) (by omega)) (agL _ (by omega) (by omega))
        (agL _ (by omega) (by omega)) (agL _ (by omega) (by omega)) (agL _ (by omega) (by omega))
        (agL _ (by omega) (by omega)) (agL _ (by omega) (by omega)) (by
          unfold splBalance
          exact agL _ (by omega) (by omega)) (by
          unfold splBalance
          exact agL _ (by omega) (by omega))
        (readPubkey_eq_of_mem_agree (by omega) fun x hx => hE x (Nat.le_trans (by omega) hx.1)) h
    have swT := SweepIn.of_fr geo' fr.2 (swPos r ha hb hr)
    by_cases hr0 : 0 < r.toNat
    · obtain ⟨u, run, hP⟩ := claimTail_pos_succeeds _ _ _ _ _ _ _ _ _ _ _ _ r t geo' lamT swT roomT
        (PosIn.of_fr geo' mt fr.2 (pos r ha hb hr hr0))
      have hS := toS hP
      refine ⟨u, run, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2, fun _ _ r' hr' => ?_,
        fun hh => absurd ⟨ha, hb⟩ hh⟩
      have e : r' = r := UInt64.toNat_inj.mp (hr'.trans hr.symm)
      subst e
      exact hS
    · have z0 : (0 : UInt64).toNat = 0 := rfl
      have z : r = 0 := UInt64.toNat_inj.mp (by omega)
      subst z
      obtain ⟨u, run, hP⟩ := claimTail_zero_succeeds _ _ _ _ _ _ _ _ _ _ _ _ t geo' lamT swT
      have hS := toS hP
      refine ⟨u, run, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2, fun _ _ r' hr' => ?_,
        fun hh => absurd ⟨ha, hb⟩ hh⟩
      have e : r' = 0 := UInt64.toNat_inj.mp (by
        have := hr'.trans hr.symm
        omega)
      subst e
      exact hS

/-- Only `debit` and `credit` mention the transfer amount. -/
theorem _root_.LeanSVM.Verify.ConstructiveAuto.TransferInputsGeneral.reamount {s : SvmState}
    {tp qv qm dt au : AccountView} {a0 a1 : UInt64}
    {dec : UInt8} (I : TransferInputsGeneral s tp qv qm dt au a0 dec)
    (debit : a1.toNat ≤ (splBalance s qv).toNat) (credit : (splBalance s dt).toNat + a1.toNat < 2 ^ 64) :
    TransferInputsGeneral s tp qv qm dt au a1 dec :=
  ⟨I.handler, I.budget, I.tokenSpan, I.sourceSpan, I.mintSpan, I.destSpan, I.authoritySpan, I.tokenKey,
    I.sourceOwner, I.mintOwner, I.destOwner, I.sourceSize, I.mintSize, I.destSize, I.sourceWritable,
    I.destWritable, I.mintInitialized, I.mintDecimals, I.sourceInitialized, I.destInitialized, I.sourceMint,
    I.destMint, I.sourceNonNative, I.destNonNative, I.sourceAuthority, I.noMatchingDelegate, I.distinct,
    I.mintDistinct, I.srcMintDistinct, I.authCanonical, I.balanceDisjoint, I.srcDstDisjoint,
    I.srcMintDisjoint, I.dstMintDisjoint, debit, credit, I.baseline, I.directMode, I.callerSlots⟩

/-- **Compiled claim liveness, solvency, and 3-bucket dust sweep.** For a reachable settled model epoch
whose unclaimed bidder receipt is mirrored in the serialized entry state, `handleClaimQuote` succeeds,
closes the receipt, refunds its rent to `bidderKey owner`, pays the exact floor payout from `quoteVault`,
conserves `pendingClaims + rolloverQuote + payout` in `Nat`, and sweeps all remaining rounding dust on
final receipt closure (`claimedQuote' = quotePaid`). -/
theorem reward_claim_quote_liveness_and_solvency {m : TypedRewardExitLiveness.St}
    (reach : TypedRewardExitLiveness.Reach m) (settledM : m.settled = true)
    (pre post : List TypedRewardExitLiveness.Rec) (owner amount : Nat)
    (receipt : m.recs = pre ++ ⟨owner, amount, false⟩ :: post) (denom : 0 < m.tot + m.virt)
    (bidderKey : Nat → Pubkey)
    {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    {cfg ep rc bd au qv dt qm tp : AccountView}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) (len : 9 ≤ accs.length)
    (h0 : cfg = accPtr ACC_MEM_LO accs 0) (h1 : ep = accPtr ACC_MEM_LO accs 1)
    (h2 : rc = accPtr ACC_MEM_LO accs 2) (h3 : bd = accPtr ACC_MEM_LO accs 3)
    (h4 : au = accPtr ACC_MEM_LO accs 4) (h5 : qv = accPtr ACC_MEM_LO accs 5)
    (h6 : dt = accPtr ACC_MEM_LO accs 6) (h7 : qm = accPtr ACC_MEM_LO accs 7)
    (h8 : tp = accPtr ACC_MEM_LO accs 8)
    (G : ClaimGuards s (UInt64.ofNat accs.length) cfg ep rc bd au qv dt qm tp
      (afterAccsPtr ACC_MEM_LO accs + 8 + ixLen))
    (room : StackRoom s 457)
    (lam : (s.readU64 (bd + ABI.accLamportsOffset)).toNat + (s.readU64 (rc + ABI.accLamportsOffset)).toNat <
      2 ^ 64)
    (hBidder : readPubkey s bd.keyPtr = bidderKey owner)
    (hPot : m.pot = (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat)
    (hVirt : m.virt = (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hTot : m.tot = (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (hPaid : m.paid = (s.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat)
    (hClaimed : m.claimed = (s.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat)
    (hVault : m.vault = (splBalance s qv).toNat)
    (hAmt : amount = (s.readU64 (rc.dataPtr + BidOff.amount)).toNat)
    (hBids : (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + amount ≤ m.tot)
    (hsum : (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
      (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64)
    (hPendDust : m.paid - m.claimed ≤ (s.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat)
    (hRollRoom : 0 < m.tot → (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + amount = m.tot →
      (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        (m.paid - (m.claimed + m.pot * amount / (m.tot + m.virt))) < 2 ^ 64)
    (credit : (splBalance s dt).toNat + m.pot * amount / (m.tot + m.virt) < 2 ^ 64)
    (spl0 : TransferInputsGeneral s tp qv qm dt au 0 (s.readU8 (cfg.dataPtr + RewOff.quoteDecimals)))
    (base : s.cpiBaselineMem = none) (linked : s.linkedCalleeProgs = [])
    (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey s cfg.keyPtr)
      (s.readU8 (cfg.dataPtr + RewOff.pdaBump))) s.callerProgramId = pubkeyToBytes (accKey s au))
    (off : ConcreteIsOffCurvePda (accKey s au)) :
    ∃ u, handleClaimQuote ACC_MEM_LO s = .ok () u ∧ ClaimPost cfg ep rc bd qv dt s u ∧
      u.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED ∧
      u.readU64 (rc + ABI.accLamportsOffset) = 0 ∧
      u.readU64 (bd + ABI.accLamportsOffset) =
        s.readU64 (bd + ABI.accLamportsOffset) + s.readU64 (rc + ABI.accLamportsOffset) ∧
      readPubkey u bd.keyPtr = bidderKey owner ∧
      m.vault + m.claimed = m.pot ∧ m.claimed + m.pot * amount / (m.tot + m.virt) ≤ m.paid ∧
      m.pot * amount / (m.tot + m.virt) ≤ m.vault ∧
      (u.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
        (u.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        m.pot * amount / (m.tot + m.virt) =
        (s.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
          (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat ∧
      (0 < m.tot ∧ (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + amount = m.tot →
        u.readU64 (ep.dataPtr + EpochOff.claimedQuote) = s.readU64 (ep.dataPtr + EpochOff.quotePaid) ∧
        (u.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
          (s.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat -
            m.pot * amount / (m.tot + m.virt) - (m.paid - (m.claimed + m.pot * amount / (m.tot + m.virt))) ∧
        (u.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
          (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
            (m.paid - (m.claimed + m.pot * amount / (m.tot + m.virt)))) ∧
      ∃ t, TypedRewardExitLiveness.Reach t ∧ TypedRewardExitLiveness.Step [owner] m t ∧
        t.claimed = m.claimed + m.pot * amount / (m.tot + m.virt) ∧
        (¬ (0 < m.tot ∧ (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + amount = m.tot) →
          t.claimed = (u.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat) ∧
        t.vault = (splBalance u qv).toNat := by
  obtain ⟨cons, claimLe, payLe, t, rt, stp, tc, tv⟩ :=
    TypedRewardClaimExists.reward_claim_model_enabled reach settledM pre post owner amount receipt denom
  have amtLe := TypedRewardClaimExists.reach_receipt_le_tot reach pre post owner amount receipt
  have vb : (splBalance s qv).toNat < 2 ^ 64 := (splBalance s qv).toNat_lt
  have payLt : m.pot * amount / (m.tot + m.virt) < 2 ^ 64 := Nat.lt_of_le_of_lt payLe (hVault ▸ vb)
  have hfl : floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
      (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat =
      m.pot * amount / (m.tot + m.virt) := by
    unfold floorMulDiv
    rw [u64_add_toNat_noWrap hsum, ← hPot, ← hAmt, ← hTot, ← hVirt]
  have swBuild : ∀ r : UInt64, r.toNat = m.pot * amount / (m.tot + m.virt) →
      SweepIn s cfg ep (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU64 (rc.dataPtr + BidOff.amount)) r := by
    intro r hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hAmt, ← hTot]
      exact hBids
    · rw [← hClaimed, ← hPaid, hr]
      exact claimLe
    · rw [← hTot, ← hAmt, ← hPaid, ← hClaimed, hr]
      by_cases hf : 0 < m.tot ∧ (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + amount = m.tot
      · rw [ite_eq_left hf]
        omega
      · rw [ite_eq_right hf]
        omega
    · intro htb hcb
      rw [← hTot] at htb hcb
      rw [← hAmt] at hcb
      rw [← hPaid, ← hClaimed, hr]
      exact hRollRoom htb hcb
  obtain ⟨u, run, CP⟩ := handleClaimQuote_exists valid len h0 h1 h2 h3 h4 h5 h6 h7 h8 G room lam
    (fun hz => swBuild 0 (by
      have a0 : amount = 0 := by omega
      rw [a0]
      simp))
    (fun _ _ => ⟨hsum, hfl ▸ Nat.lt_of_le_of_lt payLe (hVault ▸ vb)⟩)
    (fun r _ _ hr => swBuild r (hr.trans hfl))
    (fun r _ _ hr hpos => by
      rw [hfl] at hr
      have pay' : r.toNat ≤ (splBalance s qv).toNat := hVault ▸ hr ▸ payLe
      refine ⟨base, linked, callerLen, ?_, ?_, spl0.reamount pay' (hr ▸ credit), pda, off⟩
      · rw [← hClaimed, ← hPaid, hr]
        exact claimLe
      · rw [hr]
        omega)
  have key : ∃ r : UInt64, r.toNat = m.pot * amount / (m.tot + m.virt) ∧
      TailPost cfg ep rc bd qv dt s u (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU64 (rc.dataPtr + BidOff.amount)) r := by
    by_cases hp : 0 < amount ∧ 0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
    · have hr : (UInt64.ofNat (m.pot * amount / (m.tot + m.virt))).toNat = m.pot * amount / (m.tot + m.virt) :=
        UInt64.toNat_ofNat_of_lt payLt
      exact ⟨_, hr, CP.2.2.2.2.1 (by omega) hp.2 _ (hr.trans hfl.symm)⟩
    · have a0 : amount = 0 := by omega
      refine ⟨0, ?_, CP.2.2.2.2.2 (fun h => hp ⟨by omega, h.2⟩)⟩
      rw [a0]
      simp
  obtain ⟨r, hr, c1, c2, c3, _, hClQ, hBuck, hPendEq, hRollEq, hFinCl, posImp, zeroImp, kk⟩ := key
  have z0 : (0 : UInt64).toNat = 0 := rfl
  have claimedEq : ¬ (0 < m.tot ∧ (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + amount = m.tot) →
      t.claimed = (u.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat := by
    intro hnf
    have hnf' : ¬ (0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat ∧
        (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat +
          (s.readU64 (rc.dataPtr + BidOff.amount)).toNat =
          (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) := by
      rwa [← hTot, ← hAmt]
    rw [hClQ, ite_eq_right hnf', tc, hClaimed, hr, Nat.add_zero]
  have vaultEq : t.vault = (splBalance u qv).toNat := by
    by_cases hrp : 0 < r.toNat
    · obtain ⟨hv, -⟩ := posImp hrp
      rw [hv, u64_sub_toNat_noWrap (by omega), tv, hVault, hr]
    · have e : r = 0 := UInt64.toNat_inj.mp (by omega)
      obtain ⟨hv, -⟩ := zeroImp e
      rw [hv, tv, hVault, ← hr]
      omega
  refine ⟨u, run, CP, c1, c2, c3, kk.trans hBidder, cons, claimLe, payLe, ?_, ?_,
    t, rt, stp, tc, claimedEq, vaultEq⟩
  · rw [← hr]
    exact hBuck
  · intro hfin
    have hfin' : 0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat ∧
        (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat +
          (s.readU64 (rc.dataPtr + BidOff.amount)).toNat =
          (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat := by
      rwa [← hTot, ← hAmt]
    rw [ite_eq_left hfin', ← hPaid, ← hClaimed, hr] at hPendEq hRollEq
    refine ⟨hFinCl hfin', ?_, hRollEq⟩
    omega

/-- **Final-receipt dust sweep corollary.** Whenever the final receipt of a settled epoch closes
(`tot > 0` and `claimedBids + amount = tot`), `handleClaimQuote` reduces remaining unclaimed dust to `0`
(`claimedQuote' = quotePaid`) while preserving exact `Nat` 3-bucket conservation
(`pendingClaims' + rolloverQuote' + payout = pendingClaims + rolloverQuote`) and explicitly moving
`dust` from `pendingClaims` into `rolloverQuote`. -/
theorem reward_claim_quote_final_dust_sweep_conserved {m : TypedRewardExitLiveness.St}
    (reach : TypedRewardExitLiveness.Reach m) (settledM : m.settled = true)
    (pre post : List TypedRewardExitLiveness.Rec) (owner amount : Nat)
    (receipt : m.recs = pre ++ ⟨owner, amount, false⟩ :: post) (denom : 0 < m.tot + m.virt)
    (bidderKey : Nat → Pubkey)
    {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    {cfg ep rc bd au qv dt qm tp : AccountView}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) (len : 9 ≤ accs.length)
    (h0 : cfg = accPtr ACC_MEM_LO accs 0) (h1 : ep = accPtr ACC_MEM_LO accs 1)
    (h2 : rc = accPtr ACC_MEM_LO accs 2) (h3 : bd = accPtr ACC_MEM_LO accs 3)
    (h4 : au = accPtr ACC_MEM_LO accs 4) (h5 : qv = accPtr ACC_MEM_LO accs 5)
    (h6 : dt = accPtr ACC_MEM_LO accs 6) (h7 : qm = accPtr ACC_MEM_LO accs 7)
    (h8 : tp = accPtr ACC_MEM_LO accs 8)
    (G : ClaimGuards s (UInt64.ofNat accs.length) cfg ep rc bd au qv dt qm tp
      (afterAccsPtr ACC_MEM_LO accs + 8 + ixLen))
    (room : StackRoom s 457)
    (lam : (s.readU64 (bd + ABI.accLamportsOffset)).toNat + (s.readU64 (rc + ABI.accLamportsOffset)).toNat <
      2 ^ 64)
    (hBidder : readPubkey s bd.keyPtr = bidderKey owner)
    (hPot : m.pot = (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat)
    (hVirt : m.virt = (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hTot : m.tot = (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (hPaid : m.paid = (s.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat)
    (hClaimed : m.claimed = (s.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat)
    (hVault : m.vault = (splBalance s qv).toNat)
    (hAmt : amount = (s.readU64 (rc.dataPtr + BidOff.amount)).toNat)
    (hPos : 0 < m.tot)
    (hFin : (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + amount = m.tot)
    (hsum : (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
      (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64)
    (hPendDust : m.paid - m.claimed ≤ (s.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat)
    (hRollRoom : (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        (m.paid - (m.claimed + m.pot * amount / (m.tot + m.virt))) < 2 ^ 64)
    (credit : (splBalance s dt).toNat + m.pot * amount / (m.tot + m.virt) < 2 ^ 64)
    (spl0 : TransferInputsGeneral s tp qv qm dt au 0 (s.readU8 (cfg.dataPtr + RewOff.quoteDecimals)))
    (base : s.cpiBaselineMem = none) (linked : s.linkedCalleeProgs = [])
    (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey s cfg.keyPtr)
      (s.readU8 (cfg.dataPtr + RewOff.pdaBump))) s.callerProgramId = pubkeyToBytes (accKey s au))
    (off : ConcreteIsOffCurvePda (accKey s au)) :
    ∃ u, handleClaimQuote ACC_MEM_LO s = .ok () u ∧
      u.readU64 (ep.dataPtr + EpochOff.claimedQuote) = s.readU64 (ep.dataPtr + EpochOff.quotePaid) ∧
      (u.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
        (s.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat -
          m.pot * amount / (m.tot + m.virt) - (m.paid - (m.claimed + m.pot * amount / (m.tot + m.virt))) ∧
      (u.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
        (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
          (m.paid - (m.claimed + m.pot * amount / (m.tot + m.virt))) ∧
      (u.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
        (u.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        m.pot * amount / (m.tot + m.virt) =
        (s.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
          (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat := by
  obtain ⟨u, run, -, -, -, -, -, -, -, -, hBuck, hFinCl, -⟩ :=
    reward_claim_quote_liveness_and_solvency reach settledM pre post owner amount receipt denom bidderKey
      valid len h0 h1 h2 h3 h4 h5 h6 h7 h8 G room lam hBidder hPot hVirt hTot hPaid hClaimed hVault hAmt
      (by omega) hsum hPendDust (fun _ _ => hRollRoom) credit spl0 base linked callerLen pda off
  obtain ⟨hCq, hPd, hRl⟩ := hFinCl ⟨hPos, hFin⟩
  exact ⟨u, run, hCq, hPd, hRl, hBuck⟩

end Percolator.Verify.TypedRewardClaimTail

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardClaimTail."
