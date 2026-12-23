import Percolator.Insurance.Proofs.DepositBooks
import LeanSVM.Verify.DslPostStage
import LeanSVM.Verify.CallAccepted

/-!
# Percolator.Insurance.Proofs.DepositWorks

Op 1 `Deposit`: a deposit that passes the checks and has a price succeeds when Core accepts the call.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.DepositWorks

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiCallerFrame
open LeanSVM.Verify.DslBoundCpiExt
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Deposit
open LeanSVM.Verify.CallAccepted
open DepositRun DepositStages DepositPayment Percolator.Insurance.Audit

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {hB : AgaveTxBounds c ms sg ix} {N : Named hB pid} {a : DepositRead} {b : DepositPlan} {mid : SvmState}

theorem named_of_distinct (hLen : 10 ≤ ms.length) (h : ((ms.take 10).map TxAccMeta.key).Nodup) : Named hB pid :=
  ⟨hLen, fun j => (⟨hB, h⟩ : StrictInput.Prefix 10 c ms sg ix pid).full _ j.isLt, h⟩

/-- Our writes stay inside account data, so the layout of the transaction's input is intact. -/
theorem layout_same (M : Mid N a b mid) (hP : InsPoolOff.size.toNat ≤ ((named N).acct pool).data.size)
    (hR : InsRecOff.size.toNat ≤ ((named N).acct receipt).data.size) {x : Ptr}
    (hx : CallerHeaderByte ACC_MEM_LO (slots hB pid).specs x) : mid.mem x = (slots hB pid).sPre.mem x := by
  have body (i : Fin 10) (h : (addr hB pid i).toNat + 88 ≤ x.toNat ∧
      x.toNat < (addr hB pid i).toNat + 88 + ((named N).acct i).data.size) : False := by
    have hi : i.val < ms.length := Nat.lt_of_lt_of_le i.isLt N.len
    have hiS : i.val < (slots hB pid).specs.length := (txAccSpecs_length c ms sg).symm ▸ hi
    have hNd : ((slots hB pid).specs[i.val]'hiS).isDup = false := (slots hB pid).hNonDup _ (N.full i)
    have hFit := addr_fits N i
    have hLen : ((slots hB pid).specs[i.val]'hiS).dataLen.toNat = ((named N).acct i).data.size := by
      refine (congrArg UInt64.toNat (txAccSpecs_nonDup_fields c ms sg hi hNd).2.2.2.2.2.2).trans ?_
      change (UInt64.ofNat ((named N).acct i).data.size).toNat = _
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    refine CallerHeaderByte.not_body (slots hB pid).validInput hiS hNd (Or.inr ?_) hx
    rw [hLen]
    change (addr hB pid i).toNat + 88 ≤ _ ∧ _ < (addr hB pid i).toNat + 88 + _ + _
    omega
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hLo := CallerHeaderByte.input_le (slots hB pid).validInput hx
  have hAtP : ((slots hB pid).dataPtr 0).toNat = (addr hB pid pool).toNat + 88 := data_at N pool
  have hAtR : ((slots hB pid).dataPtr 1).toNat = (addr hB pid receipt).toNat + 88 := data_at N receipt
  have hFit := addr_fits N pool
  have hSz : InsPoolOff.size.toNat = 168 := rfl
  have hRz : InsRecOff.size.toNat = 136 := rfl
  have hTot : ((slots hB pid).dataPtr 0 + InsPoolOff.totalShares).toNat = ((slots hB pid).dataPtr 0).toNat + 16 :=
    u64_add_toNat_noWrap (by
      change _ + 16 < _
      omega)
  refine M.mem x (by omega) (fun h => body pool ?_) fun h => body receipt ?_
  all_goals
    have h1 := h.1
    have h2 := h.2
    exact ⟨by omega, by omega⟩

/-- A deposit that passes the checks and has a price succeeds if the call to Core does. -/
theorem dispatch_of_call {cpi : VerifyCpiHandler} {w t : SvmState} (ten : ms.length = 10) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 1) (N : Named hB pid) (hIx : 17 ≤ ix.size)
    (hSat : ∀ q ∈ deposit.specs, q.2.Sat (named N) q.1) (hRead : depositRead.eval (named N) = .ok a)
    (hPrice : (depositPrice a c.slot).eval = .ok b)
    (hClock : LeanSVM.getClockSlot (serializeTxWithCpi c ms sg ix pid cpi) = .ok c.slot w)
    (hCall : depositCpi.toAfter a c.slot b (cursor N) (Contract.writeWords ((slots hB pid).dataPtr 1)
      (Contract.writeWords ((slots hB pid).dataPtr 0) w (deposit.fields₁ a c.slot b).words)
      (deposit.fields₂ a c.slot b).words) = .ok () t) :
    ∃ post, dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) = .ok () post ∧ post.mem = t.mem := by
  have hDistinct {i j : Fin 10} (h : i ≠ j) : (named N).key i ≠ (named N).key j :=
    (slots hB pid).key_ne (i := prefixIndex 10 N.len i) (j := prefixIndex 10 N.len j)
      (fun hEq => h (Fin.ext (Fin.mk.inj hEq))) (N.full i) (N.full j)
  have hEval : deposit.toCpiUpdate2.eval (named N) c.slot =
      .ok (a, b, (deposit.fields₁ a c.slot b).words, (deposit.fields₂ a c.slot b).words) :=
    (deposit.toCpiUpdate2.eval_ok ..).mpr ⟨hIx, (guardedRead_eval_ok_iff ..).mpr ⟨hSat, fun q hq => by
      obtain rfl := List.mem_singleton.mp hq
      exact hDistinct (by decide), hRead⟩, hPrice, rfl, rfl⟩
  have hRun := deposit.toCpiUpdate2.performs deposit_bounded (x := named N) (p := cursor N)
    (s := serializeTxWithCpi c ms sg ix pid cpi)
    (slots hB pid).ixSlice_len_toNat (fun h => Query.decodeSlots (slots hB pid) (prefixIndex 10 N.len) N.full
      (Query.Update.memStackOr_of_mem_eq rfl) h) hClock
  rw [hEval] at hRun
  have hBody := hRun.trans ((DslPostStage.wordStores_eq ..).trans (DslPostStage.wordStores_eq ..))
  rw [dispatch_eq_at (pid := pid) hB (by exact rfl) hPos hOp, handleDeposit_eq,
    CheckedDispatch.exactly_run (pid := pid) hB (by exact rfl), ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold VerifiedCpiHandler2.entry
  have hMem : (serializeTxWithCpi c ms sg ix pid cpi).mem = (slots hB pid).sPre.mem := rfl
  rw [CheckedDispatch.bind_ok (parsePrefixStrict_valid_mem 10 PErr.aliasedAccounts (slots hB pid) N.len N.full hMem)]
  have hAfter : ∃ post, deposit.after a c.slot b (cursor N) _ = .ok () post ∧ post.mem = t.mem :=
    ⟨_, (bind_ok_iff ..).mpr ⟨(), t, hCall, rfl⟩, rfl⟩
  obtain ⟨post, hPost, hSame⟩ := hAfter
  exact ⟨post, hBody.trans hPost, hSame⟩

/-- A deposit that passes the checks and has a price succeeds when Core accepts the call. -/
theorem deposit_works {cpi : VerifyCpiHandler} (ten : ms.length = 10) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 1) (N : Named hB pid) (hIx : 17 ≤ ix.size)
    (hSat : ∀ q ∈ deposit.specs, q.2.Sat (named N) q.1) (hRead : depositRead.eval (named N) = .ok a)
    (hPrice : (depositPrice a c.slot).eval = .ok b)
    (hCore : (named N).key core = (DepositMeaning.poolOf (named N)).core)
    (accepts : ∀ mem inv, memReadPubkey mem inv.progKeyPtr = (named N).key core → cpi mem inv = (0, mem))
    (hGrant : ∀ e ∈ (depositCpi.entries a c.slot b).list,
      Granted (slots hB pid) (prefixIndex 10 N.len e.1) e.2.1 e.2.2) :
    ∃ post, dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) = .ok () post := by
  have hSizeP : InsPoolOff.size.toNat ≤ ((named N).acct pool).data.size :=
    AccountSpec.Sat.minSize_le (hSat _ (.head _))
  have hSizeR : InsRecOff.size.toNat ≤ ((named N).acct receipt).data.size :=
    AccountSpec.Sat.minSize_le (hSat _ (.tail _ (.head _)))
  obtain ⟨w, hClock, W⟩ := clocked hB pid cpi []
  obtain ⟨m, hw⟩ := W.shape
  have M : Mid N a b _ := mid_written hSat W.sp W.mem
  have hDistinct {i j : Fin 10} (h : i ≠ j) : (named N).key i ≠ (named N).key j :=
    (slots hB pid).key_ne (i := prefixIndex 10 N.len i) (j := prefixIndex 10 N.len j)
      (fun hEq => h (Fin.ext (Fin.mk.inj hEq))) (N.full i) (N.full j)
  obtain ⟨m1, h1⟩ := writeWords_mem ((slots hB pid).dataPtr 0) { start c ms sg ix pid cpi [] with
    mem := m, stackSp := STACK_MEM_HI - 40 } (deposit.fields₁ a c.slot b).words
  obtain ⟨m2, h2⟩ := writeWords_mem ((slots hB pid).dataPtr 1) { start c ms sg ix pid cpi [] with
    mem := m1, stackSp := STACK_MEM_HI - 40 } (deposit.fields₂ a c.slot b).words
  have hCaller : Caller (slots hB pid) (Contract.writeWords ((slots hB pid).dataPtr 1)
      (Contract.writeWords ((slots hB pid).dataPtr 0) w (deposit.fields₁ a c.slot b).words)
      (deposit.fields₂ a c.slot b).words) := by
    have hLayout := fun x => layout_same (x := x) M hSizeP hSizeR
    rw [hw, h1, h2] at hLayout ⊢
    exact ⟨(by decide : (STACK_MEM_HI - 40).toNat ≤ STACK_MEM_HI.toNat), hLayout, rfl, rfl, rfl, rfl, rfl⟩
  have hHandler : (Contract.writeWords ((slots hB pid).dataPtr 1) (Contract.writeWords ((slots hB pid).dataPtr 0) w
      (deposit.fields₁ a c.slot b).words) (deposit.fields₂ a c.slot b).words).cpiHandler = cpi := by
    rw [hw, h1, h2]
    rfl
  obtain ⟨t, ht⟩ := call_accepted (idx := prefixIndex 10 N.len) (j := prefixIndex 10 N.len core)
    (target := depositCpi.target) (reserve := 544) (ixReserve := 72) (ix := depositCpi.data a c.slot b)
    (entries := depositCpi.entries a c.slot b) (err := depositCpi.err) (by decide) (show 9 ≤ 72 by decide) (by decide)
    (show 40 + 72 * 7 ≤ 544 by decide) (show 7 ≤ 255 by decide) (by
      rw [M.sp]
      decide) hCaller
    (N.full core) ((hCaller.slot (N.full core)).1.trans (hCore.trans (mid_target M hSizeP).symm))
    (fun mem inv h => (congrFun (congrFun hHandler mem) inv).trans
      (accepts mem inv (h.trans ((mid_target M hSizeP).trans hCore.symm))))
    (by
      refine List.pairwise_map.mpr (List.Pairwise.imp (R := fun (e e' : Fin 10 × Bool × Bool) => e.1 ≠ e'.1)
        (fun h => hDistinct h) ?_)
      change List.Pairwise (fun (e e' : Fin 10 × Bool × Bool) => e.1 ≠ e'.1) [(dex, true, false), (mkt, true, false),
        (owner, false, true), (src, true, false), (mint, false, false), (vault, true, false), (token, false, false)]
      decide) hGrant
  obtain ⟨post, hPost, _⟩ := dispatch_of_call ten hPos hOp N hIx hSat hRead hPrice hClock ht
  exact ⟨post, hPost⟩

end Percolator.Insurance.Proofs.DepositWorks
