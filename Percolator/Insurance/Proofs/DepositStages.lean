import LeanSVM.Verify.CallStages
import LeanSVM.Verify.DslPostStage
import Percolator.Insurance.Proofs.DepositMeaning
import Percolator.Insurance.Proofs.Records
import LeanSVM.Verify.DslStageCheckKit

/-!
# Percolator.Insurance.Proofs.DepositStages

Op 1 `Deposit`: the state in which Core is called, and how the finished run relates to it.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.DepositStages

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Deposit
open DepositRun DslStageCheckKit

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {cpi : VerifyCpiHandler} {post : SvmState}

/-- The ten named accounts, decoded, and their addresses. -/
abbrev named {hB : AgaveTxBounds c ms sg ix} (N : Named hB pid) : Query.Inputs (Fin 10) :=
  Query.trailingInputs c ms sg ix pid (prefixIndex 10 N.len) 10
abbrev cursor {hB : AgaveTxBounds c ms sg ix} (N : Named hB pid) : Query.Cursor (Fin 10) :=
  Query.trailingCursor (slots hB pid) (prefixIndex 10 N.len) 10

/-- The state in which Core is called: both of our accounts are written, nothing else changed. -/
structure Mid {hB : AgaveTxBounds c ms sg ix} (N : Named hB pid) (a : DepositRead) (b : DepositPlan)
    (mid : SvmState) : Prop where
  sp : mid.stackSp = STACK_MEM_HI - 40
  mem : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
    ¬ inSpanNat ((slots hB pid).dataPtr 0 + InsPoolOff.totalShares) 8 x →
    ¬ inSpanNat ((slots hB pid).dataPtr 1) InsRecOff.size.toNat x → mid.mem x = (slots hB pid).sPre.mem x

/-- Writing words changes memory only. -/
theorem writeWords_mem (p : Ptr) (s : SvmState) (fs : Contract.Words) :
    ∃ m, Contract.writeWords p s fs = { s with mem := m } := by
  induction fs generalizing s with
  | nil => exact ⟨s.mem, rfl⟩
  | cons f rest ih =>
    obtain ⟨m, h⟩ := ih (s.writeU64 (p + f.1) f.2)
    exact ⟨m, h.trans rfl⟩

theorem writeWords_only (p : Ptr) (s : SvmState) (fs : Contract.Words) :
    (Contract.writeWords p s fs).stackSp = s.stackSp := by
  obtain ⟨m, h⟩ := writeWords_mem p s fs
  rw [h]

/-- A write of words that all fit into `size` bytes at `p` leaves everything else alone. -/
theorem writeWords_off {p : Ptr} {s : SvmState} {fs : Contract.Words} {size : Nat} (hNW : p.toNat + size < 2 ^ 64)
    (hFit : ∀ f ∈ fs, f.1.toNat + 8 ≤ size) {x : Ptr} (hOut : ¬ inSpanNat p size x) :
    (Contract.writeWords p s fs).mem x = s.mem x := by
  refine writeWords_mem_outside p s fs x (fun f hf => ?_) fun f hf hIn => ?_
  · have hF := hFit f hf
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  · have hF := hFit f hf
    have hAt : (p + f.1).toNat = p.toNat + f.1.toNat := u64_add_toNat_noWrap (by omega)
    refine hOut ⟨?_, ?_⟩
    · have := hIn.1
      omega
    · have h8 : (8 : UInt64).toNat = 8 := rfl
      have := hIn.2
      omega

theorem receipt_words_fit (a : DepositRead) (slot : UInt64) (b : DepositPlan) :
    ∀ f ∈ ((deposit 0).fields 1 a slot b).words, f.1.toNat + 8 ≤ InsRecOff.size.toNat := by
  exact Rec.Receipt.set_fits _ _ (by decide)

/-- Both writes, one after the other, give the state in which Core is called. -/
theorem mid_written {hB : AgaveTxBounds c ms sg ix} {N : Named hB pid} {a : DepositRead} {b : DepositPlan}
    {w : SvmState} (hSat : ∀ q ∈ (deposit 0).specs, q.2.Sat (named N) q.1) (hSp : w.stackSp = STACK_MEM_HI - 40)
    (hMem : MemStackOr (slots hB pid).sPre w (fun _ => False)) :
    Mid N a b (Contract.writeWords ((slots hB pid).dataPtr 1) (Contract.writeWords ((slots hB pid).dataPtr 0) w
      ((deposit 0).fields 0 a c.slot b).words) ((deposit 0).fields 1 a c.slot b).words) := by
  refine ⟨?_, ?_⟩
  · rw [writeWords_only, writeWords_only, hSp]
  · intro x hx hPool hRec
    have hP := ((slots hB pid).slot_info (N.full pool)).2.1
    have hR := ((slots hB pid).slot_info (N.full receipt)).2.1
    have hSizeR : InsRecOff.size.toNat ≤ ((slots hB pid).acct (prefixIndex 10 N.len receipt)).data.size :=
      AccountSpec.Sat.minSize_le (hSat _ (.tail _ (.head _)))
    have hSizeP : InsPoolOff.size.toNat ≤ ((slots hB pid).acct (prefixIndex 10 N.len pool)).data.size :=
      AccountSpec.Sat.minSize_le (hSat _ (.head _))
    have hAtP : ((slots hB pid).dataPtr 0).toNat = ((slots hB pid).slotPtr 0).toNat + 88 :=
      dataPtr_toNat_of_lt (by
        change ((slots hB pid).slotPtr 0).toNat + _ + _ + _ < _ at hP
        omega)
    have hAtR : ((slots hB pid).dataPtr 1).toNat = ((slots hB pid).slotPtr 1).toNat + 88 :=
      dataPtr_toNat_of_lt (by
        change ((slots hB pid).slotPtr 1).toNat + _ + _ + _ < _ at hR
        omega)
    change ((slots hB pid).slotPtr 0).toNat + _ + _ + _ < _ at hP
    change ((slots hB pid).slotPtr 1).toNat + _ + _ + _ < _ at hR
    have hTot : ((slots hB pid).dataPtr 0 + InsPoolOff.totalShares).toNat = ((slots hB pid).dataPtr 0).toNat + 16 :=
      u64_add_toNat_noWrap (by
        change _ + 16 < _
        have : InsPoolOff.size.toNat = 168 := rfl
        omega)
    refine (writeWords_off (size := InsRecOff.size.toNat) (by omega) (receipt_words_fit a c.slot b) hRec).trans ?_
    refine (writeWords_mem_outside _ w _ x ?_ ?_).trans (hMem x ?_)
    · intro f hf
      obtain rfl := List.mem_singleton.mp hf
      change ((slots hB pid).dataPtr 0 + InsPoolOff.totalShares).toNat + 8 ≤ _
      have : InsPoolOff.size.toNat = 168 := rfl
      omega
    · intro f hf
      obtain rfl := List.mem_singleton.mp hf
      exact hPool
    · exact fun h => h.elim (fun h => absurd h (Nat.not_lt.mpr hx)) id

theorem deposit_safe : (deposit 0).toUpdateN.Safe := by
  refine (deposit 0).toVerifiedHandlerN.safe
    (tSpecs := fun i => if i = 0 then Rec.Pool.account { writable := true } else
      { writable := true, owner := .program, minSize := Rec.Receipt.size })
    (fun i j ne => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) fun _ _ _ _ _ _ _ _ _ i => ?_
  · match i, j with
    | 0, 0 => exact absurd rfl ne
    | 0, 1 => exact .inl (.head _)
    | 1, 0 => exact .inr (.head _)
    | 1, 1 => exact absurd rfl ne
  · match i with
    | 0 => exact .head _
    | 1 => exact .tail _ (.head _)
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => exact Rec.Pool.set_fits _ _ (by decide)
    | 1 => exact Rec.Receipt.set_fits _ _ (by decide)

/-- The handler, for a deposit that passes the checks and has a price: it writes both accounts, calls Core and logs. -/
theorem run_call {hB : AgaveTxBounds c ms sg ix} {N : Named hB pid} {a : DepositRead} {b : DepositPlan} {w : SvmState}
    (hMem : MemStackOr (slots hB pid).sPre w (fun _ => False)) (hIx : 17 ≤ ix.size)
    (hSat : ∀ q ∈ (deposit 0).specs, q.2.Sat (named N) q.1) (hRead : depositRead.eval (named N) = .ok a)
    (hPrice : (depositPrice a c.slot).eval = .ok b) :
    (deposit c.slot).run (pure c.slot) (cursor N) w =
      (depositCpi.toAfter a c.slot b (cursor N) >>= fun _ => ((deposit 0).event a c.slot b).emit)
        (Contract.writeWords ((slots hB pid).dataPtr 1) (Contract.writeWords ((slots hB pid).dataPtr 0) w
          ((deposit 0).fields 0 a c.slot b).words) ((deposit 0).fields 1 a c.slot b).words) := by
  have hDistinct : (named N).key pool ≠ (named N).key receipt :=
    (slots hB pid).key_ne (i := prefixIndex 10 N.len 0) (j := prefixIndex 10 N.len 1)
      (fun hEq => absurd (Fin.mk.inj hEq) (by decide)) (N.full 0) (N.full 1)
  have enough : decide ((cursor N).ix.len ≥ 17) = true := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le]
    exact (slots hB pid).ixSlice_len_toNat.symm ▸ hIx
  have checked : (deposit 0).toUpdateN.read.eval (named N) =
      .ok a := (guardedRead_eval_ok_iff ..).mpr ⟨hSat, fun q hq => by
        obtain rfl := List.mem_singleton.mp hq
        exact hDistinct, hRead⟩
  have reads := (deposit 0).toUpdateN.read.valid
    (Query.decodeTrailing (l := 17) (slots hB pid) (prefixIndex 10 N.len) N.full (t := w) hMem hIx 10 N.len)
    (deposit_bounded _ hIx)
  rw [checked] at reads
  unfold Handler.run
  refine (CheckedDispatch.bind_ok (s := w) (a := ()) (by
    unfold SolanaM.require
    rw [ite_eq_left enough]
    rfl)).trans ?_
  refine (CheckedDispatch.bind_ok reads).trans ?_
  refine (CheckedDispatch.bind_ok (s := w) (a := c.slot) rfl).trans ?_
  have priced : ((deposit 0).compute a c.slot).run w = .ok b w := by
    rw [Query.Scalar.valid]
    exact congrArg (Query.result w) hPrice
  refine (CheckedDispatch.bind_ok priced).trans ?_
  rw [DslMultiWrite.emitTargets_valid, DslPostStage.wordStoresN_eq]
  rfl

/-- A successful deposit, started in any state `st` that holds the transaction's input, with the clock read into `w`:
    the checks and the price, the state in which Core was called, and Core's return. -/
theorem ran_handler (hB : AgaveTxBounds c ms sg ix) {st w : SvmState} (hSt : st.mem = (slots hB pid).sPre.mem)
    (hClock : LeanSVM.getClockSlot st = .ok c.slot w)
    (hSp : w.stackSp = STACK_MEM_HI - 40)
    (hMem : MemStackOr (slots hB pid).sPre w (fun _ => False)) (hOk : depositEntry ACC_MEM_LO st = .ok () post) :
    ∃ (N : Named hB pid) (a : DepositRead) (b : DepositPlan) (mid t : SvmState),
      ms.length = 10 ∧ 17 ≤ ix.size ∧ (∀ q ∈ (deposit 0).specs, q.2.Sat (named N) q.1) ∧
      depositRead.eval (named N) = .ok a ∧ (depositPrice a c.slot).eval = .ok b ∧
      mid = Contract.writeWords ((slots hB pid).dataPtr 1) (Contract.writeWords ((slots hB pid).dataPtr 0) w
        ((deposit 0).fields 0 a c.slot b).words) ((deposit 0).fields 1 a c.slot b).words ∧
      Mid N a b mid ∧ depositCpi.toAfter a c.slot b (cursor N) mid = .ok () t ∧
      post.mem = t.mem := by
  rw [depositEntry_eq] at hOk
  obtain ⟨ten, hOk⟩ := CheckedDispatch.exactly_ok (pid := pid) hB hSt hOk
  have N : Named hB pid := named_of_ok hB hSt hOk
  rw [entry_run hB hSt N hClock] at hOk
  obtain ⟨a, b, _, _, hIx, _, hSat, hRead, hPrice, _⟩ :=
    Handler.ran_parsed (deposit c.slot) deposit_safe deposit_bounded (slots hB pid) N.len N.full hMem hOk
  rw [run_call (N := N) hMem hIx hSat hRead hPrice] at hOk
  obtain ⟨_, t, hCall, hLog⟩ := (bind_ok_iff ..).mp hOk
  exact ⟨N, a, b, _, t, ten, hIx, hSat, hRead, hPrice, rfl, mid_written hSat hSp hMem, hCall,
    (congrArg SvmState.mem (SvmStep.ok.inj hLog).2).symm⟩

/-- The same for a run of the deployed dispatcher. -/
theorem ran_at (hB : AgaveTxBounds c ms sg ix) {st w : SvmState} (hSt : st.mem = (slots hB pid).sPre.mem)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 1) (hClock : LeanSVM.getClockSlot st = .ok c.slot w)
    (hSp : w.stackSp = STACK_MEM_HI - 40)
    (hMem : MemStackOr (slots hB pid).sPre w (fun _ => False)) (hOk : dispatch ACC_MEM_LO st = .ok () post) :
    ∃ (N : Named hB pid) (a : DepositRead) (b : DepositPlan) (mid t : SvmState),
      ms.length = 10 ∧ 17 ≤ ix.size ∧ (∀ q ∈ (deposit 0).specs, q.2.Sat (named N) q.1) ∧
      depositRead.eval (named N) = .ok a ∧ (depositPrice a c.slot).eval = .ok b ∧
      mid = Contract.writeWords ((slots hB pid).dataPtr 1) (Contract.writeWords ((slots hB pid).dataPtr 0) w
        ((deposit 0).fields 0 a c.slot b).words) ((deposit 0).fields 1 a c.slot b).words ∧
      Mid N a b mid ∧ depositCpi.toAfter a c.slot b (cursor N) mid = .ok () t ∧
      post.mem = t.mem :=
  ran_handler hB hSt hClock hSp hMem ((dispatch_eq_at hB hSt hPos hOp).symm.trans hOk)

theorem ran {linked : List (List UInt8)} (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 1) (hOk : dispatch ACC_MEM_LO (start c ms sg ix pid cpi linked) = .ok () post) :
    ∃ (N : Named hB pid) (a : DepositRead) (b : DepositPlan) (w mid t : SvmState),
      ms.length = 10 ∧ 17 ≤ ix.size ∧ (∀ q ∈ (deposit 0).specs, q.2.Sat (named N) q.1) ∧
      depositRead.eval (named N) = .ok a ∧ (depositPrice a c.slot).eval = .ok b ∧
      Clocked hB pid cpi linked w ∧
      mid = Contract.writeWords ((slots hB pid).dataPtr 1) (Contract.writeWords ((slots hB pid).dataPtr 0) w
        ((deposit 0).fields 0 a c.slot b).words) ((deposit 0).fields 1 a c.slot b).words ∧
      Mid N a b mid ∧ depositCpi.toAfter a c.slot b (cursor N) mid = .ok () t ∧
      post.mem = t.mem := by
  obtain ⟨w, hRun, W⟩ := clocked hB pid cpi linked
  obtain ⟨N, a, b, mid, t, ten, hIx, hSat, hRead, hPrice, hRest⟩ :=
    ran_at (st := start c ms sg ix pid cpi linked) hB rfl hPos hOp hRun W.sp W.mem hOk
  exact ⟨N, a, b, w, mid, t, ten, hIx, hSat, hRead, hPrice, W, hRest⟩

/-- A deposit that passes the checks and has a price succeeds if the call to Core does. -/
theorem dispatch_of_call (hB : AgaveTxBounds c ms sg ix) {a : DepositRead} {b : DepositPlan} {cpi : VerifyCpiHandler}
    {w t : SvmState} (ten : ms.length = 10) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 1) (N : Named hB pid) (hIx : 17 ≤ ix.size)
    (hSat : ∀ q ∈ (deposit 0).specs, q.2.Sat (named N) q.1) (hRead : depositRead.eval (named N) = .ok a)
    (hPrice : (depositPrice a c.slot).eval = .ok b)
    (hClock : LeanSVM.getClockSlot (serializeTxWithCpi c ms sg ix pid cpi) = .ok c.slot w)
    (hCall : depositCpi.toAfter a c.slot b (cursor N) (Contract.writeWords ((slots hB pid).dataPtr 1)
      (Contract.writeWords ((slots hB pid).dataPtr 0) w ((deposit 0).fields 0 a c.slot b).words)
      ((deposit 0).fields 1 a c.slot b).words) = .ok () t) :
    ∃ post, dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) = .ok () post ∧ post.mem = t.mem := by
  have hMem : MemStackOr (slots hB pid).sPre w (fun _ => False) := by
    obtain ⟨_, again, W⟩ := clocked hB pid cpi []
    cases again.symm.trans hClock
    exact W.mem
  rw [dispatch_eq_at (pid := pid) hB (by exact rfl) hPos hOp, depositEntry_eq,
    CheckedDispatch.exactly_run (pid := pid) hB (by exact rfl), ite_eq_right (by omega), ite_eq_right (by omega),
    entry_run hB (by exact rfl) N hClock, run_call (N := N) hMem hIx hSat hRead hPrice]
  exact ⟨_, (bind_ok_iff ..).mpr ⟨(), t, hCall, rfl⟩, rfl⟩

end Percolator.Insurance.Proofs.DepositStages
