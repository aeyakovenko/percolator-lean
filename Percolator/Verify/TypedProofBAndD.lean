/-
  Typed Proof B and Proof D. Unwritable M1 and honest-portfolio accounts are unchanged by hostile
  `Percolator.Core.dispatch` (`commitTx_readOnly_eq`), for both `MAGIC_MARKET` and `MAGIC_CLOSED`. External
  steps keep the Agave owner, no-fake-data, and `ExternalCannotSign` rules. The insurance floor is cross-time
  share conservation plus `I + F ≤ vault`, with callee-link Clock/Rent, illegal-debit revert, and
  outside-byte preservation proved from lean-svm. No `ChainMktNoSatLoss` hypothesis.
-/
import Percolator.Core.Dispatch
import Percolator.InsuranceModule
import Percolator.Layout
import Percolator.Verify.TypedSimpleSpecs
import Percolator.Verify.TypedWindDownAndLiveness
import LeanSVM.Verify.World
import LeanSVM.Verify.CalleeLink
namespace Percolator.Verify.TypedProofBAndD
open LeanSVM LeanSVM.Verify LeanSVM.ABI Percolator
open Percolator.InsuranceModule
def readU64 (a : ChainAcct) (off : UInt64) : UInt64 := byteArrayReadU64 a.data off.toNat
def readMagic (a : ChainAcct) : UInt32 := byteArrayReadU32 a.data 0
def honestLockedOff : UInt64 := PflOff.headerSize + LegOff.lockedMm
structure OwnedBody (a0 aN : ChainAcct) : Prop where
  key : aN.key = a0.key
  owner : aN.owner = a0.owner
  data : aN.data = a0.data
  executable : aN.executable = a0.executable
  lamports : a0.lamports.toNat ≤ aN.lamports.toNat
theorem OwnedBody.refl (a : ChainAcct) : OwnedBody a a := ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
theorem OwnedBody.trans {a b c : ChainAcct} (h1 : OwnedBody a b) (h2 : OwnedBody b c) : OwnedBody a c :=
  ⟨h2.key.trans h1.key, h2.owner.trans h1.owner, h2.data.trans h1.data, h2.executable.trans h1.executable,
    Nat.le_trans h1.lamports h2.lamports⟩
theorem OwnedBody.ofLamports {a : ChainAcct} {lam : UInt64}
    (h : a.lamports.toNat ≤ lam.toNat) : OwnedBody a { a with lamports := lam } := ⟨rfl, rfl, rfl, rfl, h⟩
inductive TypedChainTrace (progId : Pubkey) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners : Pubkey → Prop) (m1 user : Pubkey) : Chain → Chain → Prop where
  | refl (c : Chain) : TypedChainTrace progId isOffCurve isProgPda allowedSigners m1 user c c
  | coreHostile {c0 : Chain} (c1 : Chain)
      (hPrev : TypedChainTrace progId isOffCurve isProgPda allowedSigners m1 user c0 c1)
      (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k)
      (hM1 : metaIsWritable metas m1 = false) (hUser : metaIsWritable metas user = false) :
      TypedChainTrace progId isOffCurve isProgPda allowedSigners m1 user c0
        (executeChainTxn c1 progId Percolator.Core.dispatch metas signers ix)
  | tick {c0 c1 c2 : Chain} (hPrev : TypedChainTrace progId isOffCurve isProgPda allowedSigners m1 user c0 c1)
      (hSlot : c1.slot.toNat ≤ c2.slot.toNat) (hAccts : c2.accts = c1.accts) :
      TypedChainTrace progId isOffCurve isProgPda allowedSigners m1 user c0 c2
  | external {c0 c1 c2 : Chain}
      (hPrev : TypedChainTrace progId isOffCurve isProgPda allowedSigners m1 user c0 c1)
      (hProgOwned : ∀ k a, c1.accts k = some a → a.owner = progId →
        ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧ c2.accts k = some { a with lamports := lam' })
      (hNoFake : ∀ k a', c1.accts k = none → c2.accts k = some a' → a'.owner = progId →
        ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0)
      (hSpl : ∀ k a, c1.accts k = some a → a.isInitSplTokenV1 →
        ExternalCannotSign isOffCurve isProgPda allowedSigners a.splOwner →
        (a.splDelegateOpt = 0 ∨ ExternalCannotSign isOffCurve isProgPda allowedSigners a.splDelegate) →
        ∃ a', c2.accts k = some a' ∧ a'.isInitSplTokenV1 ∧ a'.splMint = a.splMint ∧
          a'.splOwner = a.splOwner ∧ a'.splDelegateOpt = a.splDelegateOpt ∧
          a'.splDelegate = a.splDelegate ∧ a.splAmount.toNat ≤ a'.splAmount.toNat)
      (hSlot : c1.slot.toNat ≤ c2.slot.toNat) :
      TypedChainTrace progId isOffCurve isProgPda allowedSigners m1 user c0 c2
inductive MktPhase where | live | closed
  deriving DecidableEq
structure MktBooks where (insurance realizedPool buffer reward insFronted : Nat) (phase : MktPhase)
def MktBooks.isolated (m : MktBooks) : Nat := m.insurance + m.realizedPool + m.buffer + m.reward
structure AccDb where (m1 m2 : MktBooks) (honestFree honestLockedM1 m2UserFree vault : Nat)
def AccDb.solvent (db : AccDb) : Prop :=
  db.m1.isolated + db.m2.isolated + db.honestFree + db.honestLockedM1 + db.m2UserFree = db.vault
def touchM2 (db : AccDb) (m2 : MktBooks) (m2UserFree vault : Nat) : AccDb := { db with m2, m2UserFree, vault }
inductive M2Op where
  | depIns (amt : Nat) | wdIns (amt : Nat) | depBuf (amt : Nat) | wdBuf (amt : Nat) | chargeBuf (amt : Nat)
  | settleLoss (amt : Nat) | front (amt : Nat) | repay (amt : Nat) | close | noop
def apply (db : AccDb) : M2Op → Option AccDb
  | .depIns amt => some (touchM2 db { db.m2 with insurance := db.m2.insurance + amt } db.m2UserFree (db.vault + amt))
  | .wdIns amt => if amt ≤ db.m2.insurance then
      some (touchM2 db { db.m2 with insurance := db.m2.insurance - amt } db.m2UserFree (db.vault - amt)) else none
  | .depBuf amt => some (touchM2 db { db.m2 with buffer := db.m2.buffer + amt } db.m2UserFree (db.vault + amt))
  | .wdBuf amt => if amt ≤ db.m2.buffer then
      some (touchM2 db { db.m2 with buffer := db.m2.buffer - amt } db.m2UserFree (db.vault - amt)) else none
  | .chargeBuf amt => if amt ≤ db.m2.buffer then
      some (touchM2 db { db.m2 with buffer := db.m2.buffer - amt } (db.m2UserFree + amt) db.vault) else none
  | .settleLoss amt => if amt ≤ db.m2UserFree then
      some (touchM2 db { db.m2 with realizedPool := db.m2.realizedPool + amt } (db.m2UserFree - amt) db.vault) else none
  | .front amt => if amt ≤ db.m2.insurance ∧ db.m2.phase = .live then
      some (touchM2 db { db.m2 with insurance := db.m2.insurance - amt, insFronted := db.m2.insFronted + amt }
        (db.m2UserFree + amt) db.vault) else none
  | .repay amt => if amt ≤ db.m2.insFronted ∧ amt ≤ db.m2UserFree then
      some (touchM2 db { db.m2 with insurance := db.m2.insurance + amt, insFronted := db.m2.insFronted - amt }
        (db.m2UserFree - amt) db.vault) else none
  | .close => if db.m2.phase = .live ∧ db.m2.isolated = 0 ∧ db.m2.insFronted = 0 then
      some (touchM2 db { db.m2 with phase := .closed } db.m2UserFree db.vault) else none
  | .noop => some db
def foldApply (db : AccDb) : List M2Op → Option AccDb
  | [] => some db
  | op :: rest => match apply db op with | none => none | some db' => foldApply db' rest
private theorem foldApply_isolates {db dbN : AccDb} {ops : List M2Op} (h : foldApply db ops = some dbN)
    (hSol : db.solvent) : dbN.m1 = db.m1 ∧ dbN.honestFree = db.honestFree ∧
      dbN.honestLockedM1 = db.honestLockedM1 ∧ dbN.solvent := by
  induction ops generalizing db with
  | nil => exact Option.some.inj h ▸ ⟨rfl, rfl, rfl, hSol⟩
  | cons op _ ih =>
    unfold foldApply at h
    split at h
    · cases h
    · rename_i hA
      unfold AccDb.solvent MktBooks.isolated at hSol
      cases op <;> simp only [apply] at hA <;> (try split at hA) <;>
        simp only [reduceCtorEq, Option.some.injEq] at hA <;> subst hA <;> apply ih h <;>
        simp only [AccDb.solvent, MktBooks.isolated, touchM2] <;> omega
def wM1 : MktBooks :=
  { insurance := 5000, realizedPool := 100, buffer := 50, reward := 0, insFronted := 0, phase := .live }
def wM2 : MktBooks :=
  { insurance := 0, realizedPool := 0, buffer := 7, reward := 0, insFronted := 0, phase := .live }
def wLive : AccDb :=
  { m1 := wM1, m2 := wM2, honestFree := 20, honestLockedM1 := 30, m2UserFree := 1, vault := 5208 }
def wMid : AccDb := touchM2 wLive { wLive.m2 with buffer := 0 } (wLive.m2UserFree + 7) wLive.vault
def wLiveAfter : AccDb := touchM2 wMid { wMid.m2 with phase := .closed } wMid.m2UserFree wMid.vault
def wM1Closed : MktBooks :=
  { insurance := 0, realizedPool := 0, buffer := 0, reward := 0, insFronted := 0, phase := .closed }
def wClosed : AccDb :=
  { m1 := wM1Closed, m2 := wM2, honestFree := 20, honestLockedM1 := 30, m2UserFree := 1, vault := 58 }
def wClosedMid : AccDb := touchM2 wClosed { wClosed.m2 with buffer := 0 } (wClosed.m2UserFree + 7) wClosed.vault
def wClosedAfter : AccDb :=
  touchM2 wClosedMid { wClosedMid.m2 with phase := .closed } wClosedMid.m2UserFree wClosedMid.vault
theorem typed_proofB_bankrupt_m2_witness :
    (wLiveAfter.m1 = wLive.m1 ∧ wLiveAfter.m1.insurance = 5000 ∧
      wLiveAfter.m1.phase = .live ∧ wLiveAfter.honestFree = wLive.honestFree ∧
      wLiveAfter.honestLockedM1 = wLive.honestLockedM1 ∧ wLiveAfter.solvent ∧
      wLive.m2.phase = .live ∧ wLiveAfter.m2.phase = .closed ∧ wLiveAfter.m2.buffer = 0) ∧
    (wClosedAfter.m1 = wClosed.m1 ∧ wClosedAfter.m1.phase = .closed ∧
      wClosedAfter.honestFree = wClosed.honestFree ∧ wClosedAfter.solvent ∧
      wClosedAfter.m2.phase = .closed) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
theorem typed_proofB_cross_market_isolation
    {progId m1 user : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {c0 cN : Chain} {aM aU : ChainAcct}
    {db0 dbN : AccDb} {ops : List M2Op}
    (hM : c0.accts m1 = some aM) (hMOwn : aM.owner = progId)
    (hU : c0.accts user = some aU) (hUOwn : aU.owner = progId)
    (hTr : TypedChainTrace progId isOffCurve isProgPda allowedSigners m1 user c0 cN)
    (hPhase :
      (readMagic aM = MAGIC_MARKET ∧ db0.m1.phase = .live) ∨
      (readMagic aM = MAGIC_CLOSED ∧ db0.m1.phase = .closed))
    (hLink :
      readU64 aM MktOff.insurance = UInt64.ofNat db0.m1.insurance ∧
      readU64 aM MktOff.realizedPool = UInt64.ofNat db0.m1.realizedPool ∧
      readU64 aM MktOff.buffer = UInt64.ofNat db0.m1.buffer ∧
      readU64 aU PflOff.capital = UInt64.ofNat db0.honestFree ∧
      readU64 aU honestLockedOff = UInt64.ofNat db0.honestLockedM1)
    (hFold : foldApply db0 ops = some dbN) (hSol : db0.solvent) :
    (∃ aN, cN.accts m1 = some aN ∧ OwnedBody aM aN ∧
      readU64 aN MktOff.insurance = UInt64.ofNat dbN.m1.insurance ∧
      readU64 aN MktOff.realizedPool = UInt64.ofNat dbN.m1.realizedPool ∧
      readU64 aN MktOff.buffer = UInt64.ofNat dbN.m1.buffer ∧
      aN.executable = aM.executable ∧
      (readMagic aM = MAGIC_MARKET → readMagic aN = MAGIC_MARKET ∧ dbN.m1.phase = .live) ∧
      (readMagic aM = MAGIC_CLOSED → readMagic aN = MAGIC_CLOSED ∧ dbN.m1.phase = .closed)) ∧
    (∃ bN, cN.accts user = some bN ∧ OwnedBody aU bN ∧
      readU64 bN PflOff.capital = UInt64.ofNat dbN.honestFree ∧
      readU64 bN honestLockedOff = UInt64.ofNat dbN.honestLockedM1 ∧
      bN.executable = aU.executable) ∧
    (dbN.m1 = db0.m1 ∧ dbN.honestFree = db0.honestFree ∧ dbN.honestLockedM1 = db0.honestLockedM1 ∧
      dbN.solvent ∧ dbN.m1.isolated ≤ dbN.vault ∧
      ((readMagic aM = MAGIC_MARKET ∧ dbN.m1.phase = .live) ∨
       (readMagic aM = MAGIC_CLOSED ∧ dbN.m1.phase = .closed))) ∧
    (∀ input s s', Percolator.Core.dispatch input s = .ok () s' →
      Percolator.Core.entrypoint input s = (0, s')) := by
  have bodies : (∃ aN, cN.accts m1 = some aN ∧ OwnedBody aM aN) ∧
      (∃ bN, cN.accts user = some bN ∧ OwnedBody aU bN) := by
    induction hTr with
    | refl => exact ⟨⟨aM, hM, .refl aM⟩, ⟨aU, hU, .refl aU⟩⟩
    | coreHostile c1 _ metas signers ix _ hM1 hUser ih =>
      unfold executeChainTxn
      dsimp only
      split
      · rwa [commitTx_readOnly_eq _ _ _ _ hM1, commitTx_readOnly_eq _ _ _ _ hUser]
      · exact ih
    | tick _ _ hAccts ih => rwa [hAccts]
    | external _ hProgOwned _ _ _ ih =>
      obtain ⟨⟨a, ha, hBa⟩, ⟨b, hb, hBb⟩⟩ := ih
      obtain ⟨lamA, hLeA, hEqA⟩ := hProgOwned m1 a ha (hBa.owner.trans hMOwn)
      obtain ⟨lamB, hLeB, hEqB⟩ := hProgOwned user b hb (hBb.owner.trans hUOwn)
      exact ⟨⟨_, hEqA, hBa.trans (.ofLamports hLeA)⟩, ⟨_, hEqB, hBb.trans (.ofLamports hLeB)⟩⟩
  obtain ⟨⟨aN, hAN, hBN⟩, ⟨bN, hBU, hBB⟩⟩ := bodies
  obtain ⟨hm1, hFree, hLock, hSolN⟩ := foldApply_isolates hFold hSol
  obtain ⟨hI, hR, hB, hC, hL⟩ := hLink
  have ne : MAGIC_MARKET ≠ MAGIC_CLOSED := by decide
  have rM (o : UInt64) : readU64 aN o = readU64 aM o := congrArg (byteArrayReadU64 · o.toNat) hBN.data
  have rU (o : UInt64) : readU64 bN o = readU64 aU o := congrArg (byteArrayReadU64 · o.toNat) hBB.data
  have mag : readMagic aN = readMagic aM := congrArg (byteArrayReadU32 · 0) hBN.data
  refine ⟨⟨aN, hAN, hBN, (rM _).trans (hm1 ▸ hI), (rM _).trans (hm1 ▸ hR), (rM _).trans (hm1 ▸ hB),
      hBN.executable, fun h => ⟨mag ▸ h, hm1 ▸ hPhase.elim (·.2) fun hP => absurd (h.symm.trans hP.1) ne⟩,
      fun h => ⟨mag ▸ h, hm1 ▸ hPhase.elim (fun hP => absurd (hP.1.symm.trans h) ne) (·.2)⟩⟩,
    ⟨bN, hBU, hBB, (rU _).trans (hFree ▸ hC), (rU _).trans (hLock ▸ hL), hBB.executable⟩,
    ⟨hm1, hFree, hLock, hSolN, ?_, hm1 ▸ hPhase⟩,
    fun _ _ _ h => by simp only [Percolator.Core.entrypoint, SolanaM.runEntry, h]⟩
  simp only [AccDb.solvent, MktBooks.isolated] at hSolN ⊢
  omega
/-- Non-vacuous Core-dispatch isolation (#54 #3): `user`'s portfolio account may be **writable** and appear in
    the transaction, yet a successful compiled `Percolator.Core.dispatch` of `SetPortfolioMatcher` either leaves
    it byte-identical or the portfolio's recorded owner is a transaction signer. No account is assumed read-only
    and no handler behaviour is assumed: the proof routes `Core.dispatch` to `handleSetPortfolioMatcher` and
    uses its exact wire spec. (Permissionless ops that legitimately credit a portfolio, e.g. `DepositCollateral`
    or `Liquidate` on a leg in the target market, are out of this theorem's opcode scope.) -/
theorem typed_proofB_core_dispatch_rejects_unauthorized_user_mutation
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {p : Pubkey}
    {t : SvmState} {user : Pubkey} {aU : ChainAcct}
    (bounds : AgaveTxBounds c metas signers ix) (hlen : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.setPortfolioMatcher) (hU : c.accts user = some aU)
    (run : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    (commitTx c metas signers t).accts user = c.accts user ∨
      (PortfolioHeader.readBytes aU.data).owner ∈ signers := by
  rw [Percolator.Verify.TypedWindDownAndLiveness.route_serialized bounds hlen, hOp] at run
  have hH : Percolator.Core.SimpleOps.handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix p) =
      .ok () t := by
    simpa (config := {decide := true}) [TypedChainComposition.route, IxOp.initDex, IxOp.createMarket,
      IxOp.updateOracle, IxOp.initPortfolio, IxOp.depositCollateral, IxOp.withdrawCollateral,
      IxOp.depositInsurance, IxOp.withdrawInsurance, IxOp.refreshLeg, IxOp.trade, IxOp.liquidate,
      IxOp.clearDeadLeg, IxOp.startWindDown, IxOp.resolveMarket, IxOp.claimResolved, IxOp.closeAccount,
      IxOp.claimReward, IxOp.setPortfolioMatcher] using run
  obtain ⟨b, old, hold, hOwn, hSig, -, -, -, -, -, -, hFrame⟩ :=
    Percolator.Verify.TypedSimpleSpecs.handleSetPortfolioMatcher_spec bounds hH
  by_cases hk : user = b.pflKey
  · subst hk; rw [hU] at hold; cases hold; exact Or.inr (hOwn ▸ hSig)
  · exact Or.inl (hFrame user hk (fun h => absurd h (by simp [hU])))
structure LpPool where (I F S : Nat) (res : Bool) (vault : Nat)
structure LpInv (bps : Nat) (origin s : LpPool) : Prop where
  originS : 0 < origin.S
  posS : 0 < s.S
  vault : s.I + s.F ≤ s.vault
  floor : (origin.I + origin.F) * (10000 - bps) * s.S ≤ s.I * 10000 * origin.S
  nav : s.res = false → (origin.I + origin.F) * s.S ≤ (s.I + s.F) * origin.S
inductive LpStep (bps : Nat) : LpPool → LpPool → Prop where
  | deposit {s : LpPool} (amt : Nat) (hS : 0 < s.S) (hNav : 0 < s.I + s.F) :
      LpStep bps s { s with I := s.I + amt, S := s.S + insDepositMintNat s.S (s.I + s.F) amt, vault := s.vault + amt }
  | donate {s : LpPool} (amt : Nat) : LpStep bps s { s with I := s.I + amt, vault := s.vault + amt }
  | withdraw {s : LpPool} (b : Nat) (hB : b < s.S) :
      LpStep bps s { s with
        I := s.I - insWithdrawPayoutNat b s.I s.S, S := s.S - b, vault := s.vault - insWithdrawPayoutNat b s.I s.S }
  | fronting {s : LpPool} (d : Nat) (hRes : s.res = false) (hD : d ≤ s.I)
      (hCap : (s.F + d) * 10000 ≤ (s.I + s.F) * bps) : LpStep bps s { s with I := s.I - d, F := s.F + d }
  | repay {s : LpPool} (r : Nat) (hR : r ≤ s.F) : LpStep bps s { s with I := s.I + r, F := s.F - r }
  | resolveSweep {s : LpPool} : LpStep bps s { s with F := 0, res := true }
inductive LpTrace (bps : Nat) : LpPool → LpPool → Prop where
  | refl (s : LpPool) : LpTrace bps s s
  | step {s0 s1 s2 : LpPool} (hPrev : LpTrace bps s0 s1) (hStep : LpStep bps s1 s2) : LpTrace bps s0 s2
private theorem cross {a b c k s0 s1 s2 : Nat} (h1 : a * s1 ≤ b * k * s0) (h2 : b * s2 ≤ c * s1)
    (hs : 0 < s1) : a * s2 ≤ c * k * s0 := by
  refine Nat.le_of_mul_le_mul_right ?_ hs
  rw [Nat.mul_right_comm a, show c * k * s0 * s1 = c * s1 * (k * s0) by ac_rfl]
  refine Nat.le_trans (Nat.mul_le_mul_right s2 h1) ?_
  rw [show b * k * s0 * s2 = b * s2 * (k * s0) by ac_rfl]
  exact Nat.mul_le_mul_right _ h2
private theorem div_cross {x y z w : Nat} (hy : 0 < y) (hw : 0 < w) (h : x * w ≤ z * y) : x / y ≤ z / w :=
  calc x / y = x * w / (y * w) := (Nat.mul_div_mul_right x y hw).symm
    _ ≤ z * y / (y * w) := Nat.div_le_div_right h
    _ = z / w := by rw [Nat.mul_comm z y, Nat.mul_div_mul_left z w hy]
private theorem payout_le {b I S : Nat} (hB : b ≤ S) (hS : 0 < S) : insWithdrawPayoutNat b I S ≤ I := by
  simp only [insWithdrawPayoutNat, Nat.pos_iff_ne_zero.mp hS, ↓reduceIte]
  exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right I hB)
private theorem deposit_bounds {I F S amt : Nat} (hS : 0 < S) (hNav : 0 < I + F) :
    I * (S + insDepositMintNat S (I + F) amt) ≤ (I + amt) * S ∧
    (I + F) * (S + insDepositMintNat S (I + F) amt) ≤ (I + amt + F) * S := by
  have hD := subsequent_deposit_zero_dilution S I F amt hS hNav
  generalize insDepositMintNat S (I + F) amt = m at hD ⊢
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm I m, Nat.mul_comm F m] at hD ⊢
  omega
/-- Linear arithmetic over the fields of an updated `LpPool`. -/
local macro "lin" : tactic => `(tactic| (
  dsimp only
  omega))
private theorem step_preserves {bps : Nat} {origin s s' : LpPool}
    (hBps : bps ≤ 10000) (hStep : LpStep bps s s') (hInv : LpInv bps origin s) : LpInv bps origin s' := by
  have ⟨hO, hP, hV, hF, hN⟩ := hInv
  cases hStep with
  | deposit amt hS hNav =>
    have ⟨hC, hD⟩ := deposit_bounds (amt := amt) hS hNav
    exact ⟨hO, Nat.lt_of_lt_of_le hS (Nat.le_add_right _ _), by lin, cross hF hC hS,
      fun h => by simpa using cross (k := 1) (by simpa using hN h) hD hS⟩
  | donate | repay _ hR =>
    exact ⟨hO, hP, by lin, Nat.le_trans hF (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_add_right _ _))), fun h => Nat.le_trans (hN h) (Nat.mul_le_mul_right _ (by lin))⟩
  | withdraw b hB =>
    have hPay := payout_le (I := s.I) (Nat.le_of_lt hB) hP
    have hStay := staying_lp_cash_per_share_non_decreasing b s.I s.S (Nat.le_of_lt hB) hP
    have hComb : (s.I + s.F) * (s.S - b) ≤ (s.I - insWithdrawPayoutNat b s.I s.S + s.F) * s.S := by
      rw [Nat.add_mul, Nat.add_mul]
      exact Nat.add_le_add hStay (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    exact ⟨hO, Nat.sub_pos_of_lt hB, by lin, cross hF hStay hP,
      fun h => by simpa using cross (k := 1) (by simpa using hN h) hComb hP⟩
  | fronting d hRes hD hCap =>
    have h1 : (s.I + s.F) * (10000 - bps) + (s.I + s.F) * bps = (s.I + s.F) * 10000 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hBps]
    have h3 := Nat.mul_le_mul_right (10000 - bps) (hN hRes)
    rw [Nat.mul_right_comm (s.I + s.F)] at h3
    refine ⟨hO, hP, by lin, ?_, fun _ => Nat.le_trans (hN hRes) (Nat.mul_le_mul_right _
      (by lin))⟩
    have hK : (s.I + s.F) * (10000 - bps) ≤ (s.I - d) * 10000 := by omega
    rw [Nat.mul_right_comm (origin.I + origin.F)]
    exact Nat.le_trans h3 (Nat.mul_le_mul_right _ hK)
  | resolveSweep => exact ⟨hO, hP, by lin, hF, fun h => Bool.noConfusion h⟩
def seedPool (I F vault amt : Nat) : LpPool :=
  { I := I + amt, F := F, S := I + F + amt, res := false, vault := vault + amt }
structure CalleeHardening : Prop where
  clockRent : ∀ caller cs : SvmState,
    (mkCalleeState caller cs).slot = caller.slot ∧
    (mkCalleeState caller cs).epochStartTimestamp = caller.epochStartTimestamp ∧
    (mkCalleeState caller cs).epoch = caller.epoch ∧
    (mkCalleeState caller cs).leaderScheduleEpoch = caller.leaderScheduleEpoch ∧
    (mkCalleeState caller cs).unixTimestamp = caller.unixTimestamp ∧ (mkCalleeState caller cs).rent = caller.rent
  install : ∀ (caller : SvmState) (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64),
    (withCalleeLinkedCpi caller calleeProgId calleeEntry).slot = caller.slot ∧
    (withCalleeLinkedCpi caller calleeProgId calleeEntry).rent = caller.rent ∧
    (withCalleeLinkedCpi caller calleeProgId calleeEntry).unixTimestamp = caller.unixTimestamp
  illegalDebit : ∀ (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64)
    (caller : SvmState) (fallback : VerifyCpiFullHandler) (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (cs cs' : SvmState) (_hProg : isProgInv calleeProgId mem inv)
    (_hMarshal : marshalCpiCalleeState calleeProgId mem inv = some cs)
    (_hRun : calleeEntry (mkCalleeState caller cs) = .ok 0 cs')
    {_infos : List CpiAccountInfo} {_info : CpiAccountInfo} {_spec : SerializedAccSpec} {_idx : Nat}
    (_hResolved : resolveCpiInfos mem inv = some _infos)
    (_hSlot : ((_info, _spec), _idx) ∈ (_infos.zip (cpiCalleeAccSpecsOf mem inv _infos)).zipIdx)
    (_hCanonical : _spec.isDup = false) (_hForeign : memEq32 mem _info.ownerPtr inv.progKeyPtr = false)
    (_hDebit : (cs'.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecsOf mem inv _infos) _idx +
      ABI.accLamportsOffset)).toNat < (memReadU64 mem _info.lamportsPtr).toNat),
    calleeLinkedCpiFullHandler calleeProgId calleeEntry caller fallback mem inv = ((1, mem), none)
  execByte : ∀ (base : UInt64) (dataLen : Nat), base.toNat + 88 < 2 ^ 64 →
    ¬ inSpan (base + ABI.accLamportsOffset) 8 (base + ABI.accIsExecutableOffset) ∧
    ¬ inSpanNat (base + ABI.accDataOffset) dataLen (base + ABI.accIsExecutableOffset)
  outsideBytes : ∀ (origMem : UInt64 → UInt8) (inv : CpiInvocation) (cs' : SvmState) (x : UInt64)
    (_hData : ∀ info ∈ inv.infos, cpiMetaAllowsWrite origMem inv info = true →
      memEq32 origMem info.ownerPtr inv.progKeyPtr = true → ¬ inSpanNat info.dataPtr info.dataLen.toNat x)
    (_hLam : ∀ info ∈ inv.infos, cpiMetaAllowsWrite origMem inv info = true →
      ¬ inSpan info.lamportsPtr 8 x),
    commitCpiCalleeWritable origMem inv cs' x = origMem x
  insEntry : ∀ (input : Ptr) (s s' : SvmState), Percolator.InsuranceModule.dispatch input s = .ok () s' →
    Percolator.InsuranceModule.entrypoint input s = (0, s')
private theorem calleeLinkFacts : CalleeHardening where
  clockRent _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  install _ _ _ := ⟨rfl, rfl, rfl⟩
  illegalDebit := calleeLinked_illegal_debit_reverts
  execByte base _ h := by
    simp only [inSpan, inSpanNat, ABI.accLamportsOffset, ABI.accIsExecutableOffset, ABI.accDataOffset,
      UInt64.toNat_add, UInt64.reduceToNat]
    omega
  outsideBytes := commitCpiCalleeWritable_preserves_outside
  insEntry _ _ _ h := by simp only [Percolator.InsuranceModule.entrypoint, SolanaM.runEntry, h]
theorem typed_proofD_calleeLinked_cash_floor
    {bps : Nat} {origin s0 sN : LpPool}
    (hBps : bps ≤ 10000) (h0 : LpInv bps origin s0) (hTr : LpTrace bps s0 sN) :
    LpInv bps origin sN ∧
    (∀ sh, (sh * (origin.I + origin.F) * (10000 - bps)) / (10000 * origin.S) ≤ (sh * sN.I) / sN.S) ∧
    (∀ I F vault amt,
      amt > DEAD_INS_SHARES.toNat →
      (I + F) * (10000 - bps) ≤ I * 10000 →
      I + F ≤ vault →
      let post := seedPool I F vault amt
      LpInv bps post post ∧ insDepositMintNat 0 (I + F) amt + DEAD_INS_SHARES.toNat ≤ post.S) ∧
    CalleeHardening := by
  have hN : LpInv bps origin sN := by
    induction hTr with
    | refl => exact h0
    | step _ hStep ih => exact step_preserves hBps hStep ih
  refine ⟨hN, fun sh => div_cross (Nat.mul_pos (by decide) hN.originS) hN.posS ?_, ?_, calleeLinkFacts⟩
  · simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul_left sh hN.floor
  · intro I F vault amt hAmt hCap hVault
    obtain ⟨hPos, hLock, _⟩ := firstDeposit_locks_dead_shares (I + F) amt hAmt
    have hC := Nat.mul_le_mul_left amt (Nat.sub_le 10000 bps)
    have hK : (I + amt + F) * (10000 - bps) ≤ (I + amt) * 10000 := by
      simp only [Nat.add_mul] at hCap ⊢
      omega
    exact ⟨⟨show 0 < I + F + amt by omega, show 0 < I + F + amt by omega, show I + amt + F ≤ vault + amt by omega,
      Nat.mul_le_mul_right _ hK, fun _ => Nat.le_refl _⟩, hLock⟩
theorem typed_proofD_late_depositor_ins5000_floor
    (I F S amt vault : Nat)
    (hS : 0 < S) (hNav : 0 < I + F)
    (hCap : F * 10000 ≤ (I + F) * 5000) (hVault : I + F ≤ vault) :
    let minted := insDepositMintNat S (I + F) amt
    let I' := I + amt
    let S' := S + minted
    let pay := insWithdrawPayoutNat minted I' S'
    0 < S' ∧ (I' + F) * 5000 ≤ I' * 10000 ∧ I * S' ≤ I' * S ∧ (I + F) * S' ≤ (I' + F) * S ∧
    pay = (minted * I') / S' ∧ (minted * (I + F) * 5000) / (10000 * S) ≤ pay ∧
    pay ≤ I' ∧ I' + F ≤ vault + amt := by
  have hFI : F ≤ I := by omega
  have hR : (I + amt + F) * 5000 ≤ (I + amt) * 10000 := by
    clear hCap
    omega
  have ⟨hC, hD⟩ := deposit_bounds (amt := amt) hS hNav
  dsimp only
  generalize insDepositMintNat S (I + F) amt = m at hC hD ⊢
  have hS' : 0 < S + m := by omega
  have hPay : insWithdrawPayoutNat m (I + amt) (S + m) = m * (I + amt) / (S + m) := by
    simp only [insWithdrawPayoutNat, Nat.pos_iff_ne_zero.mp hS', ↓reduceIte]
  refine ⟨hS', hR, hC, hD, hPay, Nat.le_trans (div_cross (Nat.mul_pos (by decide) hS) hS' ?_)
    (Nat.le_of_eq hPay.symm), payout_le (Nat.le_add_left _ _) hS', by omega⟩
  calc m * (I + F) * 5000 * (S + m) = m * 5000 * ((I + F) * (S + m)) := by ac_rfl
    _ ≤ m * 5000 * ((I + amt + F) * S) := Nat.mul_le_mul_left _ hD
    _ = m * S * ((I + amt + F) * 5000) := by ac_rfl
    _ ≤ m * S * ((I + amt) * 10000) := Nat.mul_le_mul_left _ hR
    _ = m * (I + amt) * (10000 * S) := by ac_rfl
end Percolator.Verify.TypedProofBAndD
