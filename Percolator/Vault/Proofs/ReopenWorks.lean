import Percolator.Vault.Proofs.ReopenPromises
import Percolator.Vault.Proofs.QueueWorks

/-!
# Percolator.Vault.Proofs.ReopenWorks

Sentences 5 and 6 of `Percolator.Vault.Audit.Reopen`: a reopen that meets its conditions succeeds.
-/
namespace Percolator.Vault.Audit.Reopen

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslLoop LeanSVM.Verify.DslMultiWrite
open Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.PercolatorVault.Queue
open Percolator.Vault.Audit.Queue
open Percolator.Vault.Audit.Pause (Short)

private theorem bind_ok {α β : Type} {m : Except UInt64 α} {f : α → Except UInt64 β} {a : α} {b : β}
    (first : m = .ok a) (rest : f a = .ok b) : (m >>= f) = .ok b := by
  subst first
  exact rest

private theorem size_ok {ι : Type} {l : Nat} {x : Inputs ι} {i : ι} {n : UInt64}
    (size : (x.acct i).data.size = n.toNat) : (Queue.exactSize (l := l) i n).eval x = .ok () := by
  dsl_unpack Queue.exactSize
  rw [size, UInt64.ofNat_toNat]

/-- The longer of the two waits, as the program computes it. -/
private theorem wait_eq (c : Chain) (vault : Pubkey) :
    waitOf c vault = (if byteArrayReadU64 (c.acctOrEmpty vault).data PvOff.withdrawDelaySlots.toNat <
        byteArrayReadU64 (c.acctOrEmpty vault).data PvOff.lockupSlots.toNat then
      byteArrayReadU64 (c.acctOrEmpty vault).data PvOff.lockupSlots.toNat
    else byteArrayReadU64 (c.acctOrEmpty vault).data PvOff.withdrawDelaySlots.toNat).toNat := by
  unfold waitOf Audit.Queue.word
  split
  next lt => exact Nat.max_eq_right (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp lt))
  next ge => exact Nat.max_eq_left (Nat.not_lt.mp fun lt => ge (UInt64.lt_iff_toNat_lt.mpr lt))

/-- The wait and `extra` slots more are over, in the program's arithmetic. -/
private theorem past_of_waited {c : Chain} {vault : Pubkey} {wait since : UInt64} (extra : UInt64)
    (isWait : waitOf c vault = wait.toNat) (isSince : (word c vault PvOff.ammExitEpoch) = since)
    (waited : Waited c vault extra.toNat) : wait ≤ c.slot - since ∧ extra ≤ c.slot - since - wait := by
  unfold Waited at waited
  rw [isWait, isSince] at waited
  have sinceLe : since ≤ c.slot := UInt64.le_iff_toNat_le.mpr (by omega)
  have waitLe : wait ≤ c.slot - since := UInt64.le_iff_toNat_le.mpr (by
    rw [UInt64.toNat_sub_of_le _ _ sinceLe]; omega)
  refine ⟨waitLe, UInt64.le_iff_toNat_le.mpr ?_⟩
  rw [UInt64.toNat_sub_of_le _ _ waitLe, UInt64.toNat_sub_of_le _ _ sinceLe]
  omega

/-- A reopen without a call succeeds if nothing needs to be paid, or everything a payment needs holds. -/
private theorem works (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (S : LocalTxSetup c ms sg ix pid) (accounts : Addressed c pid ms) (tagged : 0 < ix.size)
    (paused : Paused c (ms.getD 0 ⟨default, false⟩).key)
    (quiet : ¬ Stopping c (ms.getD 4 ⟨default, false⟩).key)
    (allowed : (NobodyWaits c (ms.getD 0 ⟨default, false⟩).key ∨
        Waited c (ms.getD 0 ⟨default, false⟩).key 216000) ∨
      (Waited c (ms.getD 0 ⟨default, false⟩).key 750 ∧
        ¬ Short c (ms.getD 0 ⟨default, false⟩).key (ms.getD 1 ⟨default, false⟩).key ∧
        0 < (word c (ms.getD 0 ⟨default, false⟩).key PvOff.totalShares).toNat ∧
        (word c (ms.getD 0 ⟨default, false⟩).key PvOff.totalPendingShares).toNat ≤
          (word c (ms.getD 0 ⟨default, false⟩).key PvOff.totalShares).toNat ∧
        (word c (ms.getD 1 ⟨default, false⟩).key PflOff.capital).toNat +
          (word c (ms.getD 1 ⟨default, false⟩).key PflOff.totalLockedMm).toNat < 2 ^ 64 ∧
        UpToDate c (keyAt c (ms.getD 0 ⟨default, false⟩).key PvOff.percProg) (ms.getD 1 ⟨default, false⟩).key
          ((ms.drop 5).map (·.key)))) :
    ∃ after, RanCalling reopenEntry c ms sg ix pid after [] := by
  obtain ⟨-, count, writable0, writable4, isVault, ⟨-, portfolioIs, portfolioOwner, pflSize, pflTag⟩, matcher, context,
    authority,
    ctxOwner, ctxSize, ctxTag, live0, live4⟩ := accounts
  dsimp only at isVault portfolioIs portfolioOwner pflSize pflTag matcher context authority ctxOwner ctxSize ctxTag
  dsimp only at live0 live4 writable0 writable4
  generalize key0 : (ms.getD 0 ⟨default, false⟩).key = vault at *
  generalize key1 : (ms.getD 1 ⟨default, false⟩).key = portfolio at *
  generalize key2 : (ms.getD 2 ⟨default, false⟩).key = owner at *
  generalize key3 : (ms.getD 3 ⟨default, false⟩).key = amm at *
  generalize key4 : (ms.getD 4 ⟨default, false⟩).key = ctx at *
  generalize xIs : trailingInputs c ms sg ix pid (prefixIndex 5 count) 5 = x
  have keys (i : Fin 5) : x.key i = (ms.getD i.val ⟨default, false⟩).key := by
    subst xIs
    simp [trailingInputs, Query.inputs, prefixIndex, List.getD_eq_getElem?_getD, Nat.lt_of_lt_of_le i.isLt count]
  have k0 : x.key 0 = vault := (keys 0).trans key0
  have k1 : x.key 1 = portfolio := (keys 1).trans key1
  have k2 : x.key 2 = owner := (keys 2).trans key2
  have k3 : x.key 3 = amm := (keys 3).trans key3
  have k4 : x.key 4 = ctx := (keys 4).trans key4
  have acct (i : Fin 5) : x.acct i = c.acctOrEmpty (x.key i) := by subst xIs; rfl
  have a0 : x.acct 0 = c.acctOrEmpty vault := (acct 0).trans (by rw [k0])
  have a1 : x.acct 1 = c.acctOrEmpty portfolio := (acct 1).trans (by rw [k1])
  have a4 : x.acct 4 = c.acctOrEmpty ctx := (acct 4).trans (by rw [k4])
  have program : x.pid = pid := by subst xIs; rfl
  have writableAt (i : Nat) (below : i < ms.length) (is : (ms.getD i ⟨default, false⟩).isWritable = true) :
      metaIsWritable ms (ms.getD i ⟨default, false⟩).key = true := by
    have same : ms.getD i ⟨default, false⟩ = ms[i] := by simp [List.getD_eq_getElem?_getD, below]
    rw [same] at is ⊢
    exact List.any_eq_true.mpr ⟨ms[i], List.getElem_mem below, by simp [is]⟩
  have w0 : x.writable 0 = true := by
    have k : x.key 0 = (ms.getD 0 ⟨default, false⟩).key := keys 0
    have is := writableAt 0 (by omega) writable0
    rw [← k] at is
    subst xIs
    exact is
  have w4 : x.writable 4 = true := by
    have k : x.key 4 = (ms.getD 4 ⟨default, false⟩).key := keys 4
    have is := writableAt 4 (by omega) writable4
    rw [← k] at is
    subst xIs
    exact is
  have rest : ∀ market ∈ (ms.drop 5).map (·.key), ∀ m d,
      ∃ e, findEval market m d x.rest = .ok e ∧ e.acct = c.acctOrEmpty market := xIs ▸ trailing_found S.keys count
  have noExit : byteArrayReadU64 (x.acct 4).data AmmOff.exitRequestSlot.toNat = 0 := by
    rw [a4]
    exact Classical.byContradiction quiet
  have since := paused
  unfold Paused Audit.Queue.word at since
  generalize waitIs : (if byteArrayReadU64 (c.acctOrEmpty vault).data PvOff.withdrawDelaySlots.toNat <
        byteArrayReadU64 (c.acctOrEmpty vault).data PvOff.lockupSlots.toNat then
      byteArrayReadU64 (c.acctOrEmpty vault).data PvOff.lockupSlots.toNat
    else byteArrayReadU64 (c.acctOrEmpty vault).data PvOff.withdrawDelaySlots.toNat) = wait
  have isWait : waitOf c vault = wait.toNat := (wait_eq c vault).trans (by rw [waitIs])
  generalize sinceIs : byteArrayReadU64 (c.acctOrEmpty vault).data PvOff.ammExitEpoch.toNat = started at since
  generalize pendingIs : byteArrayReadU64 (c.acctOrEmpty vault).data PvOff.totalPendingShares.toNat = pending
  generalize mustIs : (pending != 0 && !(decide (wait ≤ c.slot - started) &&
    decide (PAUSE_MAX ≤ c.slot - started - wait))) = must
  have notZero : (started != 0) = true := bne_iff_ne.mpr since.1
  have notAfter : started ≤ c.slot := UInt64.le_iff_toNat_le.mpr since.2
  have payable : must = true → Waited c vault 750 ∧ ¬ Short c vault portfolio ∧
      0 < (word c vault PvOff.totalShares).toNat ∧
      (word c vault PvOff.totalPendingShares).toNat ≤ (word c vault PvOff.totalShares).toNat ∧
      (word c portfolio PflOff.capital).toNat + (word c portfolio PflOff.totalLockedMm).toNat < 2 ^ 64 ∧
      UpToDate c (keyAt c vault PvOff.percProg) portfolio ((ms.drop 5).map (·.key)) := by
    intro is
    rcases allowed with (nobody | dayOver) | second
    · have none : pending = 0 := pendingIs.symm.trans nobody
      rw [← mustIs, none] at is
      cases is
    · have over := past_of_waited PAUSE_MAX isWait sinceIs dayOver
      rw [← mustIs, decide_eq_true over.1, decide_eq_true over.2] at is
      simp at is
    · exact second
  have timing : (!must || (decide (wait ≤ c.slot - started) &&
        decide (REOPEN_AFTER ≤ c.slot - started - wait))) = true ∧
      ((legs (1 : Fin 5)).allSlots (reopenLeg (l := 1) must c.slot)).eval x = .ok () := by
    cases must with
    | false =>
      refine ⟨rfl, (SlotTable.allSlots_eval_ok_iff (legs 1) _ _).mpr fun i => ?_⟩
      unfold reopenLeg
      dsl_unpack freshLeg
      exact ⟨_, rfl, _, rfl, rfl⟩
    | true =>
      obtain ⟨waited, -, -, -, -, ready⟩ := payable rfl
      have due := past_of_waited REOPEN_AFTER isWait sinceIs waited
      refine ⟨Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true due.1, decide_eq_true due.2⟩)),
        (SlotTable.allSlots_eval_ok_iff (legs 1) _ _).mpr fun i => ?_⟩
      refine freshLeg_ready (ready i.val i.isLt) a1 rest fun e market same record live => ⟨?_, ?_⟩
      · have data : (x.extend e).acct none = c.acctOrEmpty market := same
        refine (AccountSpec.check_eval_ok_iff (l := 1) none positionMarketSpec _).mpr
          { writable := (fun h => nomatch h)
            signer := (fun h => nomatch h)
            owner := trivial
            minSize := fun _ => by
              rw [data, record.2.1, UInt64.ofNat_toNat]
              exact UInt64.le_refl _
            magic := (fun _ _ h => nomatch h)
            tag := fun off expected h => by
              cases h
              rw [data]
              exact record.2.2
            lamports := (fun h => nomatch h) }
      · have data : (x.extend e).acct none = c.acctOrEmpty market := same
        have vaultData : (x.extend e).acct (some 0) = c.acctOrEmpty vault := a0
        refine bind_ok (a := ()) (bind_ok (a := true) ?_ rfl) ?_
        · change Except.ok (decide (((x.extend e).acct none).owner =
              byteArrayReadPubkey ((x.extend e).acct (some 0)).data PvOff.percProg.toNat)) = .ok true
          rw [data, vaultData]
          exact congrArg Except.ok (decide_eq_true record.1)
        · change (if (((x.extend e).acct none).lamports != 0) = true then Except.ok () else _) = .ok ()
          rw [data]
          exact ite_eq_left (bne_iff_ne.mpr live)
  let v : Queue.Reopen := ⟨must, pending, byteArrayReadU64 (x.acct 0).data PvOff.totalShares.toNat,
    byteArrayReadU64 (x.acct 1).data PflOff.capital.toNat,
    byteArrayReadU64 (x.acct 1).data PflOff.totalLockedMm.toNat,
    byteArrayReadU64 (x.acct 1).data PflOff.totalIm.toNat, false,
    byteArrayRead (x.acct 0).data PvOff.pdaBump.toNat⟩
  have read : (reopen c.slot).read.eval x = .ok v := by
    dsl_unpack reopen
    dsl_unpack reopenRead
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsl_unpack ownAmm
      refine ⟨size_ok ?_, ?_, ?_, size_ok ?_, ?_, ?_, ?_, size_ok ?_⟩
      · rw [a0]
        exact isVault.2.1
      · rw [a0, a1]
        exact portfolioOwner
      · rw [a0, k1]
        exact portfolioIs
      · rw [a1]
        exact pflSize
      · rw [a1, k2]
        exact authority
      · rw [a0, k3]
        exact matcher
      · rw [a1, k4]
        exact context
      · rw [a4]
        exact ctxSize
    · rw [a0, sinceIs]
      exact Bool.and_eq_true_iff.mpr ⟨notZero, decide_eq_true notAfter⟩
    · rw [a0, waitIs, sinceIs, pendingIs, mustIs]
      exact timing.1
    · rw [a0, waitIs, sinceIs, pendingIs, mustIs]
      exact timing.2
    · rw [a4] at noExit
      simp only [v, a0, a4, waitIs, sinceIs, pendingIs, mustIs, noExit]
      rfl
  have computed : ((reopen c.slot).compute v c.slot).eval = .ok () := by
    change (reopenCompute v c.slot).eval = _
    unfold reopenCompute
    by_cases is : v.mustPay = true
    case neg =>
      rw [ite_eq_right is]
      rfl
    rw [ite_eq_left is]
    obtain ⟨-, affords, shares, queuedLe, fits, -⟩ := payable is
    have total : v.total.toNat = (word c vault PvOff.totalShares).toNat := by
      change (byteArrayReadU64 (x.acct 0).data _).toNat = _
      rw [a0]
      rfl
    have queuedIs : v.pending.toNat = (word c vault PvOff.totalPendingShares).toNat := by
      change pending.toNat = _
      rw [← pendingIs]
      rfl
    have freeIs : v.free.toNat = (word c portfolio PflOff.capital).toNat := by
      change (byteArrayReadU64 (x.acct 1).data _).toNat = _
      rw [a1]
      rfl
    have lockedIs : v.locked.toNat = (word c portfolio PflOff.totalLockedMm).toNat := by
      change (byteArrayReadU64 (x.acct 1).data _).toNat = _
      rw [a1]
      rfl
    have marginIs : v.margin.toNat = (word c portfolio PflOff.totalIm).toNat := by
      change (byteArrayReadU64 (x.acct 1).data _).toNat = _
      rw [a1]
      rfl
    unfold Short at affords
    dsimp only at affords
    rw [not_or, Nat.not_lt, Nat.not_lt, ← freeIs, ← lockedIs, ← queuedIs, ← total, ← marginIs] at affords
    have fitsSum : v.free.toNat + v.locked.toNat < 2 ^ 64 := by rw [freeIs, lockedIs]; exact fits
    have value : (v.free + v.locked).toNat = v.free.toNat + v.locked.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt fitsSum]
    have nonzero : v.total ≠ 0 := fun zero => by
      rw [← total, zero] at shares
      exact absurd shares (by decide)
    have share : v.pending.toNat * (v.free + v.locked).toNat / v.total.toNat ≤ (v.free + v.locked).toNat := by
      refine Nat.div_le_of_le_mul ?_
      rw [Nat.mul_comm v.total.toNat, Nat.mul_comm (v.free + v.locked).toNat]
      exact Nat.mul_le_mul_right _ (by rw [queuedIs, total]; exact queuedLe)
    have below : v.pending.toNat * (v.free + v.locked).toNat / v.total.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt share (v.free + v.locked).toNat_lt
    let queued := UInt64.ofNat (v.pending.toNat * (v.free + v.locked).toNat / v.total.toNat)
    have queuedNat : queued.toNat = v.pending.toNat * (v.free + v.locked).toNat / v.total.toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt below]
    have paid : (Scalar.mulDiv v.pending (v.free + v.locked) v.total).eval = .ok queued := by
      change (if v.total ≠ 0 ∧ v.pending.toNat * (v.free + v.locked).toNat / v.total.toNat < 2 ^ 64 then _ else _) = _
      exact ite_eq_left ⟨nonzero, below⟩
    have le : queued ≤ v.free + v.locked := UInt64.le_iff_toNat_le.mpr (queuedNat ▸ share)
    have cash : queued ≤ v.free := by
      refine UInt64.le_iff_toNat_le.mpr ?_
      rw [queuedNat, value]
      exact affords.1
    have covered : v.margin ≤ (v.free + v.locked - queued) / 5 := by
      refine UInt64.le_iff_toNat_le.mpr ?_
      rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ le, queuedNat, value]
      exact affords.2
    refine bind_ok (a := v.free + v.locked) (ite_eq_left fitsSum) (bind_ok paid
      (bind_ok (a := v.free + v.locked - queued) (ite_eq_left le) (ite_eq_left ?_)))
    rw [decide_eq_true cash, decide_eq_true covered]
    rfl
  have unique : ((ms.take 5).map (·.key)).Nodup := by
    rw [List.map_take]
    exact S.keys.sublist (List.take_sublist _ _)
  obtain ⟨after, ran⟩ := works_quiet reopen c ms sg ix pid (reopen_safe _) (reopen_bounded _)
    (dupErr := PErr.aliasedAccounts) S.bounds count unique (show 1 ≤ ix.size from tagged) (v := v) (new := ())
    (fun p hp => by
      rw [xIs]
      simp only [reopen, pauseSpecs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact record_sat isVault live0 a0 program w0
      · exact
          { writable := (fun h => nomatch h)
            signer := (fun h => nomatch h)
            owner := trivial
            minSize := fun _ => by
              change PflOff.size ≤ UInt64.ofNat (x.acct 1).data.size
              rw [a1, pflSize, UInt64.ofNat_toNat]
              exact UInt64.le_refl _
            magic := (fun _ _ h => nomatch h)
            tag := fun off expected h => by
              cases h
              change byteArrayReadU32 (x.acct 1).data _ = _
              rw [a1]
              exact pflTag
            lamports := (fun h => nomatch h) }
      · exact
          { writable := fun _ => w4
            signer := (fun h => nomatch h)
            owner := by
              change (x.acct 4).owner = x.key 3
              rw [a4, k3]
              exact ctxOwner
            minSize := fun _ => by
              change AmmOff.size ≤ UInt64.ofNat (x.acct 4).data.size
              rw [a4, ctxSize, UInt64.ofNat_toNat]
              exact UInt64.le_refl _
            magic := (fun _ _ h => nomatch h)
            tag := fun off expected h => by
              cases h
              change byteArrayReadU32 (x.acct 4).data _ = _
              rw [a4]
              exact ctxTag
            lamports := fun _ => by
              change (x.acct 4).lamports ≠ 0
              rw [a4]
              exact live4 })
    (fun p hp => by
      simp only [reopen, List.not_mem_nil] at hp)
    (by rw [xIs]; exact read) computed (fun _ => rfl)
  exact ⟨after, by rw [reopenEntry_eq]; exact ran⟩

theorem reopenAlwaysWorks : ReopenAlwaysWorks := fun c pid ms sg ix S accounts tagged paused over quiet =>
  works c pid ms sg ix S accounts tagged paused quiet (.inl over)

theorem reopenWorksWhenItCanPay : ReopenWorksWhenItCanPay :=
  fun c pid ms sg ix S accounts tagged paused waited affords shares queued fits ready quiet =>
    works c pid ms sg ix S accounts tagged paused quiet (.inr ⟨waited, affords, shares, queued, fits, ready⟩)

end Percolator.Vault.Audit.Reopen
