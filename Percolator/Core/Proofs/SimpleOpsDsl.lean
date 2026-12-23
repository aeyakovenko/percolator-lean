import Percolator.Core.Audit.AdminAndOracle
import Percolator.Core.Audit.WindDown
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.RefineWindDown
import LeanSVM.Verify.ConstructiveExitAuto

/-!
# Percolator.Core.Proofs.SimpleOpsDsl

Kernel-pure `#128` DSL safety, boundedness, and direct `Contract.Outcome` refinement proofs
for real compiled `Percolator.Core.dispatch` on Ops 5 (`initPortfolioHandler`), 16
(`resolveMarketHandler`).
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Svm.DeclExt LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslLifecycle
open LeanSVM.Verify.DslBranch LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.CheckedDispatch
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.PromiseCoreWindDownCranksFwd (dispatch_route dispatch_route_slots)

/-! ### 1. Word-List & Zero-Writes Fit Helpers -/

theorem zeroWordList_fits {sz : Nat} : ∀ (n : Nat) (off : UInt64),
    off.toNat + n * 8 ≤ sz → sz < 2 ^ 64 → Contract.Fits sz (zeroWordList n off)
  | 0, _, _, _, _, hm => nomatch hm
  | n + 1, off, hFit, hSz, f, hm => by
    simp only [zeroWordList, List.mem_cons] at hm
    rcases hm with rfl | hm
    · dsimp only
      omega
    · have hOff : (off + 8).toNat = off.toNat + 8 := by
        have h8 : (8 : UInt64).toNat = 8 := rfl
        rw [UInt64.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]
      exact zeroWordList_fits n (off + 8) (by omega) hSz f hm

theorem zeroWrites_fits {sz n : Nat} {hn : n < UInt64.size} {next : LeanSVM.Writes}
    (hZero : n * 8 ≤ sz) (hSz : sz < 2 ^ 64) (hNext : Contract.Fits sz next.words) :
    Contract.Fits sz (zeroWrites n hn next).words := by
  intro f hf
  simp only [zeroWrites, List.mem_append] at hf
  rcases hf with hf | hf
  · exact zeroWordList_fits n 0 (by simpa using hZero) hSz f hf
  · exact hNext f hf

private theorem checkLegsFlatQuery_bounded {ι : Type} {l : Nat} {i : ι} {x : Inputs ι}
    (hSz : PflOff.size.toNat ≤ (UInt64.ofNat (x.acct i).data.size).toNat) :
    ∀ n : Nat, n ≤ 8 → (checkLegsFlatQuery (l := l) i n).bounded x
  | 0, _ => trivial
  | n + 1, hn => by
    have hU : UInt64.size = 2 ^ 64 := rfl
    have hFits : ∀ off : UInt64, off.toNat + 1 ≤ 104 →
        Query.Fits x i (PortfolioHeader.size + UInt64.ofNat n * Leg.size + off) 1 := by
      intro off ho
      have hMul : (UInt64.ofNat n * Leg.size).toNat = n * 104 := by
        have h104 : Leg.size.toNat = 104 := rfl
        rw [UInt64.toNat_mul, h104, UInt64.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
      have hBase : (PortfolioHeader.size + UInt64.ofNat n * Leg.size).toNat = 144 + n * 104 := by
        have h144 : PortfolioHeader.size.toNat = 144 := rfl
        rw [UInt64.toNat_add, h144, hMul, Nat.mod_eq_of_lt (by omega)]
      have hAdd : (PortfolioHeader.size + UInt64.ofNat n * Leg.size + off).toNat = 144 + n * 104 + off.toNat := by
        rw [UInt64.toNat_add, hBase, Nat.mod_eq_of_lt (by omega)]
      have hPfl : PflOff.size.toNat = 976 := rfl
      change (PortfolioHeader.size + UInt64.ofNat n * Leg.size + off).toNat + 1 ≤
        (UInt64.ofNat (x.acct i).data.size).toNat
      rw [hAdd]
      omega
    refine ⟨hFits Leg.activeOff (by decide), fun _ _ => ⟨hFits Leg.sideOff (by decide), fun _ _ =>
      ⟨trivial, fun _ _ => checkLegsFlatQuery_bounded hSz n (by omega)⟩⟩⟩

private theorem readFieldKey_bounded {ι : Type} {l : Nat} {i : ι} {x : Inputs ι} {off : UInt64}
    (h0 : Query.Fits x i off 8) (h1 : Query.Fits x i (off + 8) 8)
    (h2 : Query.Fits x i (off + 16) 8) (h3 : Query.Fits x i (off + 24) 8) :
    (readFieldKey (l := l) i off).bounded x :=
  ⟨h0, fun _ _ => ⟨h1, fun _ _ => ⟨h2, fun _ _ => ⟨h3, fun _ _ => trivial⟩⟩⟩⟩

/-! ### 2. Op 5 (`initPortfolioHandler`) Bounded, Safe & `RefinesEv` -/

theorem initPortfolio_bounded : initPortfolioHandler.toUpdateEv.Bounded :=
  initPortfolioHandler.bounded
    (fun p hp => by
      simp only [initPortfolioHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      all_goals decide)
    (fun _ _ _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩⟩⟩)

theorem initPortfolio_safe : initPortfolioHandler.toUpdateEv.Safe :=
  initPortfolioHandler.safe (specT := freshPflSpec) (by simp [initPortfolioHandler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ => zeroWrites_fits (hn := by decide) (by decide) (by decide) fun f hf => by
      simp only [putPubkey, LeanSVM.Writes.put, LeanSVM.Writes.nil,
        List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        dsimp only
        decide)

theorem initPortfolio_refines_slots {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (hLen : 3 ≤ ms.length) (nd : ∀ i : Fin ms.length, i.val < 3 → b.nonDup i = true)
    (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.initPortfolio) :
    (initPortfolioHandler.model (Query.inputs c ms sg ix pid (prefixIndex 3 hLen)) 0).Outcome
      (fun _ _ => False) ⟨pid, ms, sg⟩ c (Contract.succeeded (Core.dispatch ACC_MEM_LO b.sPre))
      (executeChainTxn c pid Core.dispatch ms sg ix).accts := by
  refine Contract.refines (prog := Core.dispatch) (ix := ix)
    (initPortfolioHandler.toUpdateEv.verifySlots initPortfolio_safe initPortfolio_bounded b
      (prefixIndex 3 hLen) (fun j => nd _ j.isLt) STACK_MEM_HI 0 (fwd_pure _ 0) ?_).valid
  have hUnp := TxForward.fwd_unpack3 b PErr.aliasedAccounts hLen nd
  refine (dispatch_route_slots b hIx).trans ((congrArg (route · ACC_MEM_LO b.sPre) hOp).trans ?_)
  change Core.SimpleOps.handleInitPortfolio ACC_MEM_LO b.sPre = _
  unfold Core.SimpleOps.handleInitPortfolio
  rw [CheckedDispatch.bind_ok hUnp.run]
  dsimp only
  refine (congrFun (LeanSVM.Verify.DslEvent.verifiedBody_eq _ _) b.sPre).trans ?_
  have hCur : (
      (Query.Cursor.fixed (slot3 (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2))
        (TxBuilderAuto.ixSlice b) b.progIdPtr) : Query.Cursor (Fin 3)) =
      Query.slotCursor b (prefixIndex 3 hLen) := by
    congr 1
    funext j
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  rw [hCur]
  rfl

theorem initPortfolio_refines_dispatch : RefinesEv IxOp.initPortfolio initPortfolioHandler := by
  intro c pid ms sg ix hLen _ S hIx hOp
  exact initPortfolio_refines_slots S.slots hLen (fun i _ => S.nonDup i) hIx hOp

/-! ### 3. Op 16 (`resolveMarketHandler`) Bounded, Safe & `RefinesNEv` -/

theorem resolveMarket_bounded : resolveMarketHandler.toUpdateNEv.Bounded :=
  resolveMarketHandler.bounded
    (fun p hp => by
      simp only [resolveMarketHandler, VerifiedHandlerNEv.mk2, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have hD := hSat (0, simpleDexSpec true) (by simp [resolveMarketHandler, VerifiedHandlerNEv.mk2])
      have hM := hSat (1, marketSpec) (by simp [resolveMarketHandler, VerifiedHandlerNEv.mk2])
      simp only [resolveMarketHandler, VerifiedHandlerNEv.mk2]
      refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨⟨hM.fits (by decide) (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ =>
        ⟨hD.fits (by decide) (by decide), fun _ _ => ⟨hD.fits (by decide) (by decide), fun _ _ =>
        ⟨hD.fits (by decide) (by decide), fun _ _ => ⟨hD.fits (by decide) (by decide), fun _ _ =>
        ⟨readFieldKey_bounded (hM.fits (by decide) (by decide)) (hM.fits (by decide) (by decide))
            (hM.fits (by decide) (by decide)) (hM.fits (by decide) (by decide)), fun _ _ =>
        ⟨readFieldKey_bounded (hM.fits (by decide) (by decide)) (hM.fits (by decide) (by decide))
            (hM.fits (by decide) (by decide)) (hM.fits (by decide) (by decide)), fun _ _ =>
        ⟨readFieldKey_bounded (hM.fits (by decide) (by decide)) (hM.fits (by decide) (by decide))
            (hM.fits (by decide) (by decide)) (hM.fits (by decide) (by decide)), fun _ _ =>
          trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)

theorem resolveMarket_safe : resolveMarketHandler.toUpdateNEv.Safe :=
  resolveMarketHandler.safe (tSpecs := fun i => match i.val with | 0 => simpleDexSpec true | _ => marketSpec)
    (fun i j hij => by
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
      | ⟨0, _⟩, ⟨1, _⟩ => exact Or.inl (by simp [resolveMarketHandler, VerifiedHandlerNEv.mk2])
      | ⟨1, _⟩, ⟨0, _⟩ => exact Or.inr (by simp [resolveMarketHandler, VerifiedHandlerNEv.mk2])
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij)
    (fun i => by match i with | ⟨0, _⟩ => simp [resolveMarketHandler, VerifiedHandlerNEv.mk2]
                              | ⟨1, _⟩ => simp [resolveMarketHandler, VerifiedHandlerNEv.mk2])
    (fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
    (fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
    (fun _ _ _ _ _ _ _ _ _ i f hf => by
      match i with
      | ⟨0, _⟩ =>
        simp only [resolveMarketHandler, VerifiedHandlerNEv.mk2, LeanSVM.Writes.put, LeanSVM.Writes.nil,
          List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl
        all_goals
          dsimp only
          decide
      | ⟨1, _⟩ =>
        simp only [resolveMarketHandler, VerifiedHandlerNEv.mk2, LeanSVM.Writes.put, LeanSVM.Writes.nil,
          List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          dsimp only
          decide)

theorem resolveMarket_refines_dispatch : RefinesNEv IxOp.resolveMarket resolveMarketHandler := by
  intro c pid ms sg ix hLen _ S hIx hOp
  refine Contract.refines (prog := Core.dispatch) (ix := ix)
    (resolveMarketHandler.toUpdateNEv.verifySlots resolveMarket_safe resolveMarket_bounded S.slots
      (prefixIndex 2 hLen) (fun j => S.nonDup _) STACK_MEM_HI 0 (fwd_pure _ 0) ?_).valid
  have hUnp := TxForward.fwd_unpack2 S.slots PErr.aliasedAccounts hLen (fun j _ => S.nonDup j)
  refine (dispatch_route S hIx).trans ((congrArg (route · ACC_MEM_LO S.slots.sPre) hOp).trans ?_)
  change Core.SimpleOps.handleResolveMarket ACC_MEM_LO S.slots.sPre = _
  unfold Core.SimpleOps.handleResolveMarket
  rw [CheckedDispatch.bind_ok hUnp.run]
  dsimp only
  refine (congrFun (LeanSVM.Verify.DslEvent.verifiedBody_eq _ _) S.slots.sPre).trans ?_
  have hCur : (
      (Query.Cursor.fixed (slot2 (S.slots.slotPtr 0) (S.slots.slotPtr 1))
        (TxBuilderAuto.ixSlice S.slots) S.slots.progIdPtr) : Query.Cursor (Fin 2)) =
      Query.slotCursor S.slots (prefixIndex 2 hLen) := by
    congr 1
    funext j
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  rw [hCur]
  rfl

end Percolator.Core.Proofs
