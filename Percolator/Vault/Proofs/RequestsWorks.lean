import Percolator.Vault.Proofs.QueueWorks
import Percolator.Vault.Proofs.RequestsPromises

/-!
# Percolator.Vault.Proofs.RequestsWorks

`Percolator.Vault.Audit.Requests`: an allowed request (Op 5) and cancel (Op 6) succeed.
-/
set_option autoImplicit false

namespace Percolator.Vault.Audit.Requests

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.PercolatorVault Percolator.PercolatorVault.Queue
open Percolator.Vault Percolator.Core
open Percolator.PercolatorVault.V3 (entry rows)

/-! ## They work -/

/-- The position of an allowed request, in the handler's words. -/
theorem position_of_ready (d : Request) (core portfolio : Pubkey) (i : Nat)
    (own : d.portfolio.old = d.c.acctOrEmpty portfolio)
    (ready : Open d.portfolio.old.data i → Ready d.portfolio.old.data i d.c.slot core (d.passed id)) :
    Audit.Queue.PositionReady d.c core portfolio ((d.metas.drop 5).map (·.key)) i := by
  have at_ (off : UInt64) := leg_at i off
  have active : (leg d.portfolio.old.data i).active =
      Audit.Queue.byteAt d.c portfolio (Audit.Queue.positionAt i LegOff.active) := by
    unfold leg Rec.Leg.readBytesAt Audit.Queue.byteAt
    rw [← at_ LegOff.active, own, show LegOff.active = 0 from rfl, UInt64.add_zero]
  have side : (leg d.portfolio.old.data i).side =
      Audit.Queue.byteAt d.c portfolio (Audit.Queue.positionAt i LegOff.side) := by
    unfold leg Rec.Leg.readBytesAt Audit.Queue.byteAt
    rw [← at_ LegOff.side, own]
  have market : (leg d.portfolio.old.data i).market =
      Audit.Queue.keyAt d.c portfolio (Audit.Queue.positionAt i LegOff.market) := by
    unfold leg Rec.Leg.readBytesAt Audit.Queue.keyAt
    rw [← at_ LegOff.market, own]
  have refreshed : (leg d.portfolio.old.data i).lastRefreshSlot =
      Audit.Queue.word d.c portfolio (Audit.Queue.positionAt i LegOff.lastRefreshSlot) := by
    unfold leg Rec.Leg.readBytesAt Audit.Queue.word
    rw [← at_ LegOff.lastRefreshSlot, own]
  have marked : (leg d.portfolio.old.data i).bankruptMark =
      Audit.Queue.byteAt d.c portfolio (Audit.Queue.positionAt i LegOff.bankruptMark) := by
    unfold leg Rec.Leg.readBytesAt Audit.Queue.byteAt
    rw [← at_ LegOff.bankruptMark, own]
  have booked : (leg d.portfolio.old.data i).entryK =
      Audit.Queue.word d.c portfolio (Audit.Queue.positionAt i LegOff.entryK) := by
    unfold leg Rec.Leg.readBytesAt Audit.Queue.word
    rw [← at_ LegOff.entryK, own]
  have posted : (leg d.portfolio.old.data i).postOracle =
      Audit.Queue.byteAt d.c portfolio (Audit.Queue.positionAt i LegOff.postOracle) := by
    unfold leg Rec.Leg.readBytesAt Audit.Queue.byteAt
    rw [← at_ LegOff.postOracle, own]
  unfold Audit.Queue.PositionReady
  dsimp only
  intro live open_
  have opened : Open d.portfolio.old.data i :=
    ⟨fun h => live (active ▸ h), fun h => open_ (side ▸ h)⟩
  obtain ⟨fresh, mark, a, among, keyIs, record, index_, post, current⟩ := ready opened
  obtain ⟨m, inDrop, rfl⟩ := List.mem_map.mp among
  have mIs : m.key = (leg d.portfolio.old.data i).market := keyIs
  change IsRecord (d.c.acctOrEmpty m.key) core Rec.Market.size marketMagic at record
  change (leg d.portfolio.old.data i).entryK = index (leg d.portfolio.old.data i)
    (Rec.Market.readBytes (d.c.acctOrEmpty m.key).data) at index_
  change byteArrayReadU64 (d.c.acctOrEmpty m.key).data 88 = d.c.slot →
    (leg d.portfolio.old.data i).postOracle = 1 at post
  change byteArrayRead (d.c.acctOrEmpty m.key).data 4 = Audit.Requests.active →
    byteArrayReadU64 (d.c.acctOrEmpty m.key).data 88 = d.c.slot at current
  rw [mIs, market] at record index_ post current
  obtain ⟨lam, own_, size, tag⟩ := record
  refine ⟨refreshed.symm.trans fresh, marked.symm.trans mark, ?_, ⟨own_, size, tag⟩, lam, ?_, current, ?_⟩
  · exact List.mem_map.mpr ⟨m, inDrop, mIs.trans market⟩
  · refine booked.symm.trans (index_.trans ?_)
    unfold index
    rw [side]
    change _ = Audit.Queue.word d.c _ (if Audit.Queue.byteAt d.c portfolio (Audit.Queue.positionAt i LegOff.side) =
      SIDE_LONG then MktOff.kLong else MktOff.kShort)
    split
    next long => rw [ite_eq_left (show _ = SIDE_LONG from long)]; rfl
    next short => rw [ite_eq_right (show ¬ _ = SIDE_LONG from short)]; rfl
  · by_cases now : byteArrayReadU64 (d.c.acctOrEmpty
        (Audit.Queue.keyAt d.c portfolio (Audit.Queue.positionAt i LegOff.market))).data 88 = d.c.slot
    · exact .inr (posted.symm.trans (post now))
    · exact .inl now

private theorem writable_two {op : UInt8} {n : Nat} (d : Attempt entry op n) (distinct : d.Distinct)
    (len : 2 ≤ d.metas.length) (first : metaIsWritable d.metas (d.metas[0]'(by omega)).key = true)
    (second : metaIsWritable d.metas (d.metas[1]'(by omega)).key = true) :
    ∀ m ∈ d.metas.take 2, m.isWritable = true := by
  intro m member
  obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.mp member
  have small : i < d.metas.length := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  have own : metaIsWritable d.metas (d.metas[i]).key = true := by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact first
    · exact second
  obtain ⟨other, inList, both⟩ := List.any_eq_true.mp own
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp inList
  simp only [Bool.and_eq_true, beq_iff_eq] at both
  have same : j = i := by
    refine (List.Nodup.getElem_inj distinct (i := j) (j := i) (hi := by simpa using hj)
      (hj := by simpa using small)).mp ?_
    simpa using both.1
  subst same
  exact both.2

private theorem key_at (ms : List TxAccMeta) (i : Nat) (h : i < ms.length) :
    (ms.getD i ⟨default, false⟩).key = (ms[i]).key := by
  simp [List.getD_eq_getElem?_getD, h]

/-- The handler's success from the start state is the program's. -/
private theorem ok_of {op : UInt8} {n : Nat} (d : Attempt entry op n) (handler : Ptr → SolanaM Unit)
    (row : (op, handler) ∈ rows) (run : ∃ post, handler ACC_MEM_LO d.start = .ok () post) : d.ok := by
  have dispatch : entry ACC_MEM_LO d.start = handler ACC_MEM_LO d.start :=
    Handler.dispatchRows_run d.fits d.opcode.1 (d.opcode.2.symm ▸ row) (by decide)
  obtain ⟨post, run⟩ := run
  exact ⟨post, dispatch.trans run⟩

theorem cancel_works : Cancel.Works := by
  intro d distinct allowed
  obtain ⟨three, signed, w0, w1, ⟨live0, own0, size0, tag0⟩, ⟨live1, own1, size1, tag1⟩, vault, owner, enough⟩ :=
    allowed
  have h0 := key_at d.metas 0 (by omega)
  have h1 := key_at d.metas 1 (by omega)
  have h2 := key_at d.metas 2 (by omega)
  refine ok_of d cancelEntry (by simp [rows]) ?_
  have writable := writable_two d distinct (by omega) w0 w1
  have accepts := Audit.Queue.cancel_accepts d.c d.pid d.metas d.sg d.ix distinct (by omega) writable
  dsimp only at accepts
  rw [h0, h1, h2] at accepts
  obtain ⟨v, new, sat, apart, read, computed⟩ :=
    accepts signed ⟨own0, size0, tag0⟩ ⟨own1, size1, tag1⟩ live0 live1 owner vault enough
  obtain ⟨post, run⟩ := Audit.Queue.works_start cancel d.c d.metas d.sg d.ix d.pid (cancel_safe _) (cancel_bounded _)
    (dupErr := PErr.aliasedAccounts) (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy d.unlinked
    d.fits (by omega) (Audit.Queue.keys_take distinct 3) (show 1 ≤ d.ix.size from d.opcode.1) sat apart read computed
    (fun _ => rfl)
  refine ⟨post, ?_⟩
  change cancelEntry ACC_MEM_LO (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns) = _
  rw [cancelEntry_eq, CheckedDispatch.exactly_run d.fits (by rfl)]
  simp only [three, Nat.lt_irrefl, ↓reduceIte]
  exact run

theorem request_works : Request.Works := by
  intro d distinct allowed
  obtain ⟨long, signed, w0, w1, ⟨live0, own0, size0, tag0⟩, ⟨live1, own1, size1, tag1⟩,
    ⟨live3, own3, size3, tag3⟩, vault, owner, core, folio, positive, atMost, dead, pending, minimum, ready, inTotal,
    queuedFits, valueFits, unlockFits⟩ := allowed
  have len : 5 ≤ d.metas.length := d.enough
  have h0 := key_at d.metas 0 (by omega)
  have h1 := key_at d.metas 1 (by omega)
  have h2 := key_at d.metas 2 (by omega)
  have h3 := key_at d.metas 3 (by omega)
  have h4 := key_at d.metas 4 (by omega)
  refine ok_of d requestEntry (by simp [rows]) ?_
  have writable := writable_two d distinct (by omega) w0 w1
  have accepts := Audit.Queue.request_accepts d.c d.pid d.metas d.sg d.ix distinct len writable
  dsimp only at accepts
  rw [h0, h1, h2, h3, h4] at accepts
  have isPortfolio : Audit.Queue.IsVaultPortfolio d.c d.vault.key d.core.key d.portfolio.key :=
    ⟨core.symm, folio.symm, own3, size3, tag3⟩
  have deadNat : DEAD_PV_SHARES.toNat ≤ d.vault.before.totalShares.toNat - d.asked.toNat := dead
  have valueSum : (byteArrayReadU64 d.portfolio.old.data PflOff.capital.toNat).toNat +
      (byteArrayReadU64 d.portfolio.old.data PflOff.totalLockedMm.toNat).toNat = d.value := rfl
  have capIs : Audit.Queue.capNow d.c d.vault.key d.portfolio.key d.asked = d.cap := rfl
  have capFits : d.cap < 2 ^ 64 := by
    have le : d.asked.toNat ≤ d.vault.before.totalShares.toNat :=
      UInt64.le_iff_toNat_le.mp (UInt64.le_trans atMost inTotal)
    refine Nat.lt_of_le_of_lt ?_ valueFits
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ le)
  obtain ⟨v, new, sat, apart, read, computed⟩ :=
    accepts signed ⟨own0, size0, tag0⟩ ⟨own1, size1, tag1⟩ isPortfolio live0 live1 live3 owner vault pending positive
      atMost inTotal deadNat (valueSum ▸ valueFits) (capIs ▸ capFits) (capIs ▸ minimum) unlockFits queuedFits
      (fun i below => position_of_ready d _ d.portfolio.key i rfl (ready i below))
  obtain ⟨post, run⟩ := Audit.Queue.works_start request d.c d.metas d.sg d.ix d.pid (request_safe _)
    (request_bounded _) (dupErr := PErr.aliasedAccounts) (cpi := d.cpi) (linked := d.linked) (returns := d.returns)
    d.policy d.unlinked d.fits len (Audit.Queue.keys_take distinct 5) (show 17 ≤ d.ix.size from long) sat apart read
    computed (fun _ => rfl)
  refine ⟨post, ?_⟩
  change requestEntry ACC_MEM_LO (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns) = _
  rw [requestEntry_eq]
  exact run

end Percolator.Vault.Audit.Requests
