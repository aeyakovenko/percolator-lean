import Percolator.Verify.TypedRewardDbSlotHelpers
import Percolator.Verify.AbstractRewardOpenDefs
import LeanSVM.Verify.LinkedCpiAuto

/-!
Bidirectional handler-stripping equivalence (`setLink`, `mapLink`, `addLink`,
`sysInvokeSignedC_link_eq`, and `SwapCpiFree` helpers) backed directly by
`LeanSVM.Verify.LinkedCpiAuto`.
-/
namespace Percolator.Verify.AbstractRewardOpenStrip

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.LinkedCpiAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace
open Percolator.Verify.AbstractRewardOpenDefs

/-- Rewrite `cpiHandler` and `linkedCalleeProgs` on a `SvmState`. -/
def setLink (h : VerifyCpiHandler) (l : List (List UInt8)) (s : SvmState) : SvmState :=
  swapCpi h l s

/-- Lift `setLink` over `SvmStep`. -/
def mapLink {α : Type} (h : VerifyCpiHandler) (l : List (List UInt8)) : SvmStep α → SvmStep α
  | .ok a s => .ok a (setLink h l s)
  | .err e s => .err e (setLink h l s)

/-- Add `coreProgId` CalleeLink configuration to an unlinked state. -/
abbrev addLink (coreProgId : Pubkey) (s : SvmState) : SvmState :=
  setLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] s

theorem addLink_serialize (tx : RewardDbTxn) (L : RewardDbLayout) (coreProgId : Pubkey)
    (c : AccountDb) :
    addLink coreProgId (tx.serialize L c) = serializeLinked tx L coreProgId c := rfl

theorem setLink_unlinked (tx : RewardDbTxn) (L : RewardDbLayout) (c : AccountDb) :
    (tx.serialize L c).cpiHandler = defaultCpiHandler ∧
    (tx.serialize L c).linkedCalleeProgs = [] :=
  ⟨rfl, rfl⟩

theorem commitTx_setLink (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey)
    (h : VerifyCpiHandler) (l : List (List UInt8)) (u : SvmState) :
    commitTx c metas signers (setLink h l u) = commitTx c metas signers u := by
  have hGo : ∀ (specs : List SerializedAccSpec) (idx : Nat) (ms : List TxAccMeta)
      (ss : List SerializedAccSpec) (acc : Pubkey → Option ChainAcct),
      commitAcctsGo metas specs (setLink h l u) idx ms ss acc =
        commitAcctsGo metas specs u idx ms ss acc := by
    intro specs idx ms
    induction ms generalizing idx with
    | nil =>
      intro ss acc
      cases ss with
      | nil => rfl
      | cons _ _ => rfl
    | cons _ _ ih =>
      intro ss acc
      cases ss with
      | nil => rfl
      | cons _ ss' => exact ih (idx + 1) ss' _
  unfold commitTx
  dsimp only
  congr 1
  exact hGo _ 0 metas _ c.accts

theorem mapLink_ok_iff {α : Type} {h : VerifyCpiHandler} {l : List (List UInt8)}
    {r : SvmStep α} {a : α} {t : SvmState} :
    mapLink h l r = .ok a t ↔ ∃ t0, r = .ok a t0 ∧ t = setLink h l t0 := by
  cases r with
  | ok a0 s0 =>
    simp only [mapLink, SvmStep.ok.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨s0, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨t0, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩
  | err _ _ =>
    simp only [mapLink, reduceCtorEq, false_iff, not_exists, not_and]
    intro _ h1
    cases h1

/-- Convert `SwapCpiFree m` directly into `m (setLink h l s) = mapLink h l (m s)`. -/
theorem swapCpiFree_mapLink {α : Type} {m : SolanaM α} (hm : SwapCpiFree m)
    (h : VerifyCpiHandler) (l : List (List UInt8)) (s : SvmState) :
    m (setLink h l s) = mapLink h l (m s) := by
  have h1 := hm h l s
  cases hms : m s with
  | ok a t =>
    rw [hms] at h1
    exact h1
  | err e t =>
    rw [hms] at h1
    exact h1

/-- Bind combinator when `m` and `f` commute with `setLink` along reachable post-states. -/
theorem bind_link_eq {α β : Type} {h : VerifyCpiHandler} {l : List (List UInt8)} {s : SvmState}
    {m : SolanaM α} {f : α → SolanaM β}
    (hm : m (setLink h l s) = mapLink h l (m s))
    (hf : ∀ a s', m s = .ok a s' → f a (setLink h l s') = mapLink h l (f a s')) :
    (m >>= f) (setLink h l s) = mapLink h l ((m >>= f) s) := by
  change (match m (setLink h l s) with | .ok a s' => f a s' | .err e s' => .err e s') =
    mapLink h l (match m s with | .ok a s' => f a s' | .err e s' => .err e s')
  rw [hm]
  cases hM : m s with
  | err _ _ => rfl
  | ok a t => exact hf a t hM

/-- Pure-step combinator using `SwapCpiFree` and `PureM`. -/
theorem step_pure {α β : Type} {coreProgId : Pubkey} {s : SvmState} {m : SolanaM α}
    {f : α → SolanaM β} (hm : SwapCpiFree m) (hp : PureM m)
    (hf : ∀ a, m s = .ok a s → f a (addLink coreProgId s) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] (f a s)) :
    (m >>= f) (addLink coreProgId s) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] ((m >>= f) s) :=
  bind_link_eq (swapCpiFree_mapLink hm _ _ s) fun a s' hOk => by
    have hs' := hp.eq_state hOk
    subst hs'
    exact hf a hOk

/-- Tail combinator using a stateful link equivalence followed by a `SwapCpiFree` tail. -/
theorem step_tail {α β : Type} {coreProgId : Pubkey} {s : SvmState} {m : SolanaM α}
    {f : α → SolanaM β}
    (hm : m (addLink coreProgId s) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] (m s))
    (hf : ∀ a, SwapCpiFree (f a)) :
    (m >>= f) (addLink coreProgId s) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] ((m >>= f) s) :=
  bind_link_eq hm fun a s' _ => swapCpiFree_mapLink (hf a) _ _ s'

/-- `SwapCpiFree` instances for Percolator RewardModule and CPI staging helpers. -/
theorem swapCpiFree_nextReserveRateU64 (a b c d : UInt64) :
    SwapCpiFree (nextReserveRateU64 a b c d) := by
  unfold nextReserveRateU64
  exact SwapCpiFree.ite _
    (fun _ => SwapCpiFree.ite _ (fun _ => SwapCpiFree.pure _)
      (fun _ => SwapCpiFree.bind (SwapCpiFree.mulDiv64 _ _ _) fun _ => SwapCpiFree.pure _))
    (fun _ => SwapCpiFree.ite _
      (fun _ => SwapCpiFree.ite _ (fun _ => SwapCpiFree.pure _)
        (fun _ => SwapCpiFree.ite _ (fun _ => SwapCpiFree.pure _) (fun _ => SwapCpiFree.pure _)))
      (fun _ => SwapCpiFree.pure _))

theorem swapCpiFree_checkTokenOr2022 (v : AccountView) (e : UInt64) :
    SwapCpiFree (LeanSVM.Token2022.checkTokenOr2022ProgWithErr v e) := by
  have hSpl : SwapCpiFree (LeanSVM.Token2022.keyIsSplToken v.keyPtr) := by
    unfold LeanSVM.Token2022.keyIsSplToken
    exact SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ => SwapCpiFree.pure _
  have h22 : SwapCpiFree (LeanSVM.Token2022.keyIsToken2022 v.keyPtr) := by
    unfold LeanSVM.Token2022.keyIsToken2022
    exact SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ => SwapCpiFree.pure _
  unfold LeanSVM.Token2022.checkTokenOr2022ProgWithErr
  exact SwapCpiFree.bind hSpl fun _ => SwapCpiFree.bind h22 fun _ => SwapCpiFree.require _ _

theorem swapCpiFree_checkRewardCfg (cfg : AccountView) (pid : Ptr) :
    SwapCpiFree (checkRewardCfg cfg pid) := by
  unfold checkRewardCfg
  exact SwapCpiFree.bind (SwapCpiFree.pubkeyEq _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.dataLen _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.loadU32 _ _) fun _ => SwapCpiFree.require _ _

theorem swapCpiFree_checkEpochAcc (ep cfg : AccountView) (pid : Ptr) :
    SwapCpiFree (checkEpochAcc ep cfg pid) := by
  unfold checkEpochAcc
  exact SwapCpiFree.bind (SwapCpiFree.pubkeyEq _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.dataLen _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.loadU32 _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.pubkeyEq _ _) fun _ => SwapCpiFree.require _ _

theorem swapCpiFree_writeMeta (p : Ptr) (v : AccountView) (w sg : UInt8) :
    SwapCpiFree (CPI.writeMeta p v w sg) := by
  unfold CPI.writeMeta
  exact SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU8 _ _ _) fun _ => SwapCpiFree.storeU8 _ _ _

theorem swapCpiFree_writeAccountInfo (p : Ptr) (v : AccountView) :
    SwapCpiFree (CPI.writeAccountInfo p v) := by
  unfold CPI.writeAccountInfo
  exact SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.loadU8 _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.loadU8 _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.loadU8 _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU8 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU8 _ _ _) fun _ => SwapCpiFree.storeU8 _ _ _

theorem swapCpiFree_writeInstruction (p kp mp ml dp dl : Ptr) :
    SwapCpiFree (CPI.writeInstruction p kp mp ml dp dl) := by
  unfold CPI.writeInstruction
  exact SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.storeU64 _ _ _

theorem swapCpiFree_writePdaSigner3 (p : Ptr) (t : UInt32) (k : Ptr) (b : UInt8) :
    SwapCpiFree (CPI.writePdaSigner3 p t k b) := by
  unfold CPI.writePdaSigner3
  exact SwapCpiFree.bind (SwapCpiFree.storeU32 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU8 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.pure _

/-- Bidirectional `sysInvokeSignedC` equivalence whenever the invoked program is `≠ coreProgId`. -/
theorem sysInvokeSignedC_link_eq {coreProgId : Pubkey} {s : SvmState}
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    (hDef : s.cpiHandler = defaultCpiHandler) (hNil : s.linkedCalleeProgs = [])
    (hNe : readPubkey s (s.readU64 ixPtr) ≠ coreProgId) :
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen (addLink coreProgId s) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s) := by
  let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
    s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent s.callerSlotOrigDataLens
  have hNotCore : ¬ isProgInv coreProgId s.mem inv := by
    intro hIs
    apply hNe
    unfold readPubkey isProgInv at *
    cases coreProgId
    simp only [Pubkey.mk.injEq]
    exact hIs
  have hPairEq : rewardLinkedCpi coreProgId s.mem inv = s.cpiHandler s.mem inv := by
    rw [hDef]
    exact calleeLinkedCpiHandler_fallback coreProgId _ defaultCpiHandler s.mem inv hNotCore
  have hBytesNe : memReadBytes s.mem inv.progKeyPtr 32 ≠ pubkeyToBytes coreProgId := fun hEq =>
    hNe (pubkeyToBytes_injective ((memReadBytes_32_eq_pubkeyToBytes s (s.readU64 ixPtr)).symm.trans hEq))
  have hModeEq : cpiModeOf (addLink coreProgId s) inv = cpiModeOf s inv := by
    unfold cpiModeOf addLink setLink swapCpi
    rw [hNil]
    have hCont : ([pubkeyToBytes coreProgId]).contains (memReadBytes s.mem inv.progKeyPtr 32) = false := by
      change (match (memReadBytes s.mem inv.progKeyPtr 32 == pubkeyToBytes coreProgId) with
        | true => true | false => false) = false
      rw [beq_false_of_ne hBytesNe]
    simp only [hCont, Bool.false_eq_true, ↓reduceIte, List.contains_nil]
  have hMapIte : ∀ (p : Prop) [Decidable p] (a b : SvmStep UInt64),
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] (if p then a else b) =
        if p then mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] a
        else mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] b := by
    intro p _ a b
    by_cases hp : p
    · simp only [hp, ↓reduceIte]
    · simp only [hp, ↓reduceIte]
  dsimp only [inv, addLink, setLink, swapCpi] at hPairEq hModeEq
  change sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen
      { s with cpiHandler := rewardLinkedCpi coreProgId, linkedCalleeProgs := [pubkeyToBytes coreProgId] } =
    mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
      (sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s)
  unfold sysInvokeSignedC
  dsimp only
  simp only [hMapIte]
  simp only [hPairEq, hModeEq, mapLink, setLink, swapCpi]

end Percolator.Verify.AbstractRewardOpenStrip

#print axioms Percolator.Verify.AbstractRewardOpenStrip.sysInvokeSignedC_link_eq
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenStrip."
