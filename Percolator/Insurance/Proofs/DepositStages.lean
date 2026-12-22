import Percolator.Insurance.Proofs.CallTrace
import Percolator.Insurance.Proofs.DepositMeaning
import LeanSVM.Verify.DslStageCheckKit

/-!
# Percolator.Insurance.Proofs.DepositStages

Op 1 `Deposit`: the state in which Core is called, and how the finished run relates to it.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.DepositStages

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Deposit
open DepositRun CallTrace DslStageCheckKit

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {cpi : VerifyCpiHandler} {post : SvmState}

/-- The ten named accounts, decoded, and their addresses. -/
abbrev named {hB : AgaveTxBounds c ms sg ix} (N : Named hB pid) : Query.Inputs (Fin 10) :=
  Query.inputs c ms sg ix pid (prefixIndex 10 N.len)
abbrev cursor {hB : AgaveTxBounds c ms sg ix} (N : Named hB pid) : Query.Cursor (Fin 10) :=
  Query.slotCursor (slots hB pid) (prefixIndex 10 N.len)

/-- The state in which Core is called: both of our accounts are written, nothing else changed. -/
structure Mid {hB : AgaveTxBounds c ms sg ix} (N : Named hB pid) (a : DepositRead) (b : DepositPlan)
    (mid : SvmState) : Prop where
  sp : mid.stackSp = STACK_MEM_HI - 40
  trace : mid.cpiTrace = []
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
    (Contract.writeWords p s fs).stackSp = s.stackSp ∧ (Contract.writeWords p s fs).cpiTrace = s.cpiTrace := by
  obtain ⟨m, h⟩ := writeWords_mem p s fs
  rw [h]
  exact ⟨rfl, rfl⟩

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
    ∀ f ∈ (deposit.fields₂ a slot b).words, f.1.toNat + 8 ≤ InsRecOff.size.toNat := by
  intro f hf
  simp only [deposit, LeanSVM.Writes.put, LeanSVM.Writes.putPubkey, LeanSVM.Writes.putPubkeyWords,
    LeanSVM.Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only
    decide

/-- Both writes, one after the other, give the state in which Core is called. -/
theorem mid_written {hB : AgaveTxBounds c ms sg ix} {N : Named hB pid} {a : DepositRead} {b : DepositPlan}
    {w : SvmState} (hSat : ∀ q ∈ deposit.specs, q.2.Sat (named N) q.1) (hSp : w.stackSp = STACK_MEM_HI - 40)
    (hTr : w.cpiTrace = []) (hMem : MemStackOr (slots hB pid).sPre w (fun _ => False)) :
    Mid N a b (Contract.writeWords ((slots hB pid).dataPtr 1) (Contract.writeWords ((slots hB pid).dataPtr 0) w
      (deposit.fields₁ a c.slot b).words) (deposit.fields₂ a c.slot b).words) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(writeWords_only ..).1, (writeWords_only ..).1, hSp]
  · rw [(writeWords_only ..).2, (writeWords_only ..).2, hTr]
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

/-- A successful deposit, started in any state `st` that holds the transaction's input, with the clock read into `w`:
    the checks and the price, the state in which Core was called, and Core's return. -/
theorem ran_handler (hB : AgaveTxBounds c ms sg ix) {st w : SvmState} (hSt : st.mem = (slots hB pid).sPre.mem)
    (hClock : InsuranceModule.getClockSlot st = .ok c.slot w)
    (hSp : w.stackSp = STACK_MEM_HI - 40) (hTr : w.cpiTrace = [])
    (hMem : MemStackOr (slots hB pid).sPre w (fun _ => False)) (hOk : handleDeposit ACC_MEM_LO st = .ok () post) :
    ∃ (N : Named hB pid) (a : DepositRead) (b : DepositPlan) (mid t : SvmState),
      17 ≤ ix.size ∧ (∀ q ∈ deposit.specs, q.2.Sat (named N) q.1) ∧ depositRead.eval (named N) = .ok a ∧
      (depositPrice a c.slot).eval = .ok b ∧
      mid = Contract.writeWords ((slots hB pid).dataPtr 1) (Contract.writeWords ((slots hB pid).dataPtr 0) w
        (deposit.fields₁ a c.slot b).words) (deposit.fields₂ a c.slot b).words ∧
      Mid N a b mid ∧ depositCpi.toAfter a c.slot b (cursor N) mid = .ok () t ∧
      post.mem = t.mem ∧ post.cpiTrace = t.cpiTrace := by
  obtain ⟨N, hIx, hSat, _, hPost⟩ := post_spec hB hSt hClock hOk
  refine ⟨N, ?_⟩
  cases hRead : deposit.read.eval (named N) with
  | error _ =>
    rw [hRead] at hPost
    exact hPost.elim
  | ok a =>
    simp only [hRead] at hPost
    cases hPrice : (deposit.compute a c.slot).eval with
    | error _ =>
      rw [hPrice] at hPost
      exact hPost.elim
    | ok b =>
      simp only [hPrice] at hPost
      obtain ⟨_, t, hCall, hLog⟩ := (bind_ok_iff ..).mp hPost
      cases hLog
      exact ⟨a, b, _, t, hIx, hSat, hRead, hPrice, rfl, mid_written hSat hSp hTr hMem, hCall, rfl, rfl⟩

/-- The same for a run of the deployed dispatcher. -/
theorem ran_at (hB : AgaveTxBounds c ms sg ix) {st w : SvmState} (hSt : st.mem = (slots hB pid).sPre.mem)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 1) (hClock : InsuranceModule.getClockSlot st = .ok c.slot w)
    (hSp : w.stackSp = STACK_MEM_HI - 40) (hTr : w.cpiTrace = [])
    (hMem : MemStackOr (slots hB pid).sPre w (fun _ => False)) (hOk : dispatch ACC_MEM_LO st = .ok () post) :
    ∃ (N : Named hB pid) (a : DepositRead) (b : DepositPlan) (mid t : SvmState),
      17 ≤ ix.size ∧ (∀ q ∈ deposit.specs, q.2.Sat (named N) q.1) ∧ depositRead.eval (named N) = .ok a ∧
      (depositPrice a c.slot).eval = .ok b ∧
      mid = Contract.writeWords ((slots hB pid).dataPtr 1) (Contract.writeWords ((slots hB pid).dataPtr 0) w
        (deposit.fields₁ a c.slot b).words) (deposit.fields₂ a c.slot b).words ∧
      Mid N a b mid ∧ depositCpi.toAfter a c.slot b (cursor N) mid = .ok () t ∧
      post.mem = t.mem ∧ post.cpiTrace = t.cpiTrace :=
  ran_handler hB hSt hClock hSp hTr hMem
    ((congrFun (handleDeposit_eq _) st).trans ((dispatch_eq_at hB hSt hPos hOp).symm.trans hOk))

theorem ran (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 1)
    (hOk : dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) = .ok () post) :
    ∃ (N : Named hB pid) (a : DepositRead) (b : DepositPlan) (w mid t : SvmState),
      17 ≤ ix.size ∧ (∀ q ∈ deposit.specs, q.2.Sat (named N) q.1) ∧ depositRead.eval (named N) = .ok a ∧
      (depositPrice a c.slot).eval = .ok b ∧ MemStackOr (slots hB pid).sPre w (fun _ => False) ∧
      mid = Contract.writeWords ((slots hB pid).dataPtr 1) (Contract.writeWords ((slots hB pid).dataPtr 0) w
        (deposit.fields₁ a c.slot b).words) (deposit.fields₂ a c.slot b).words ∧
      Mid N a b mid ∧ depositCpi.toAfter a c.slot b (cursor N) mid = .ok () t ∧
      post.mem = t.mem ∧ post.cpiTrace = t.cpiTrace := by
  obtain ⟨w, hRun, W⟩ := clocked hB pid cpi
  obtain ⟨N, a, b, mid, t, hIx, hSat, hRead, hPrice, hRest⟩ :=
    ran_at (st := serializeTxWithCpi c ms sg ix pid cpi) hB rfl hPos hOp hRun W.sp W.trace W.mem hOk
  exact ⟨N, a, b, w, mid, t, hIx, hSat, hRead, hPrice, W.mem, hRest⟩

end Percolator.Insurance.Proofs.DepositStages
