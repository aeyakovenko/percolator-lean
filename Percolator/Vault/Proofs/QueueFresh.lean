import Percolator.Vault.Proofs.QueuePromises

/-!
# Percolator.Vault.Proofs.QueueFresh

What the check of one position (`freshLeg`) says about the portfolio and the position's market, and from it that a
request is made only on an up-to-date portfolio.
-/
namespace Percolator.Vault.Audit.Queue

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslLoop LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.PercolatorVault Percolator.PercolatorVault.Queue

private theorem except_bind {α β : Type} {m : Except UInt64 α} {f : α → Except UInt64 β} {b : β}
    (ok : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error e => cases ok
  | ok a => exact ⟨a, rfl, ok⟩

/-- A field of position `i` of the portfolio, account 3. -/
private def legOff (i : Fin 8) (off : UInt64) : Nat := ((legs (3 : Fin 5)).fieldOff i.val off.toNat).toNat

/-- The offsets of the promise are those of the program. -/
private theorem legOff_eq (i : Fin 8) (off : UInt64) (small : off.toNat < 104) :
    legOff i off = (positionAt i.val off).toNat := by
  have stride : PflOff.legStride.toNat = 104 := by decide +kernel
  have header : PflOff.headerSize.toNat = 144 := by decide +kernel
  have program : (legs (3 : Fin 5)).stride = 104 := stride
  have at_ : (legs (3 : Fin 5)).fieldOffNat i.val off.toNat = 144 + i.val * 104 + off.toNat := by
    change PflOff.headerSize.toNat + i.val * PflOff.legStride.toNat + off.toNat = _
    rw [stride, header]
  unfold legOff positionAt
  rw [(legs (3 : Fin 5)).fieldOff_toNat i.isLt (show off.toNat + 1 ≤ (legs (3 : Fin 5)).stride by omega), at_]
  have := i.isLt
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', stride, header]
  omega

/-- An open position that passed `freshLeg` was refreshed now, is not marked bankrupt, and its market is one of the
    trailing accounts, owned by account 4, with this slot's price if it is active. -/
private theorem freshLeg_open {x : Inputs (Fin 5)} {now : UInt64} {i : Fin 8}
    (ok : (freshLeg (l := 17) now i).eval x = .ok ())
    (live : (byteArrayRead (x.acct 3).data (legOff i LegOff.active) != 0 &&
      byteArrayRead (x.acct 3).data (legOff i LegOff.side) != SIDE_FLAT) = true) :
    byteArrayReadU64 (x.acct 3).data (legOff i LegOff.lastRefreshSlot) = now ∧
    byteArrayRead (x.acct 3).data (legOff i LegOff.bankruptMark) = 0 ∧
    ∃ e ∈ x.rest, e.key = byteArrayReadPubkey (x.acct 3).data (legOff i LegOff.market) ∧
      e.acct.owner = x.key 4 ∧ UInt64.ofNat e.acct.data.size = Market.size ∧
      byteArrayReadU32 e.acct.data MktOff.magic.toNat = MAGIC_MARKET ∧
      (byteArrayRead e.acct.data MktOff.status.toNat = STATUS_ACTIVE →
        byteArrayReadU64 e.acct.data MktOff.lastOracleSlot.toNat = now) := by
  dsl_unpack freshLeg at ok
  obtain ⟨a, active, side, isSide, ok⟩ := ok
  obtain rfl : byteArrayRead (x.acct 3).data (legOff i LegOff.active) = a := Except.ok.inj active
  obtain rfl : byteArrayRead (x.acct 3).data (legOff i LegOff.side) = side := Except.ok.inj isSide
  rw [ite_eq_left live] at ok
  dsl_unpack findTrailing at ok
  dsl_unpack withTrailing at ok
  obtain ⟨last, lastRead, lastNow, mark, markRead, markZero, ok⟩ := ok
  obtain ⟨e, found, ok⟩ := except_bind ok
  obtain ⟨_, checked, ok⟩ := except_bind ok
  obtain ⟨_, sized, ok⟩ := except_bind ok
  obtain ⟨_, -, ok⟩ := except_bind ok
  obtain ⟨_, -, ok⟩ := except_bind ok
  obtain ⟨_, -, ok⟩ := except_bind ok
  obtain ⟨oracle, oracleRead, ok⟩ := except_bind ok
  obtain ⟨status, statusRead, ok⟩ := except_bind ok
  obtain ⟨_, current, -⟩ := except_bind ok
  obtain ⟨member, key, -⟩ := findEval_ok found
  have sat := (AccountSpec.check_eval_ok_iff (l := 17) none marketSpec (x.extend e)).mp checked
  obtain rfl : byteArrayReadU64 (x.acct 3).data (legOff i LegOff.lastRefreshSlot) = last := Except.ok.inj lastRead
  obtain rfl : byteArrayRead (x.acct 3).data (legOff i LegOff.bankruptMark) = mark := Except.ok.inj markRead
  obtain rfl : byteArrayReadU64 e.acct.data MktOff.lastOracleSlot.toNat = oracle := Except.ok.inj oracleRead
  obtain rfl : byteArrayRead e.acct.data MktOff.status.toNat = status := Except.ok.inj statusRead
  refine ⟨lastNow, markZero, e, member, key, sat.owner, exactSize_ok sized, sat.tag _ _ rfl, fun isActive => ?_⟩
  change (if _ then _ else _) = _ at current
  split at current
  next holds => simpa [isActive] using holds
  next => cases current

theorem requestOnlyUpToDate : RequestOnlyUpToDate := fun q i below => by
  intro field live open_ market
  obtain ⟨c, pid, ms, sg, ix, after, bounds, st, post, same, stack, now, run, rfl⟩ := q
  obtain ⟨count, facts⟩ := request_ran bounds same stack now run
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, fresh, -⟩ := facts
  have key (j : Fin 5) : (ms.getD j.val ⟨default, false⟩).key =
      (Query.trailingInputs c ms sg ix pid (prefixIndex 5 count) 5).key j := by
    have le : j.val < ms.length := Nat.lt_of_lt_of_le j.isLt count
    simp only [List.getD_eq_getElem?_getD, le, getElem?_pos, Option.getD_some]
    rfl
  have at3 : (Query.trailingInputs c ms sg ix pid (prefixIndex 5 count) 5).acct 3 =
      c.acctOrEmpty (ms.getD 3 ⟨default, false⟩).key := by
    rw [show (ms.getD 3 ⟨default, false⟩).key = _ from key 3]
    rfl
  have active := legOff_eq ⟨i, below⟩ LegOff.active (by decide +kernel)
  have side := legOff_eq ⟨i, below⟩ LegOff.side (by decide +kernel)
  obtain ⟨refreshed, unmarked, e, member, marketKey, owner, size, magic, current⟩ :=
    freshLeg_open (fresh ⟨i, below⟩) (by
      rw [at3, active, side]
      simp only [Bool.and_eq_true, bne_iff_ne]
      exact ⟨live, open_⟩)
  rw [at3, legOff_eq ⟨i, below⟩ LegOff.lastRefreshSlot (by decide +kernel)] at refreshed
  rw [at3, legOff_eq ⟨i, below⟩ LegOff.bankruptMark (by decide +kernel)] at unmarked
  rw [at3, legOff_eq ⟨i, below⟩ LegOff.market (by decide +kernel)] at marketKey
  obtain ⟨j, -, rfl⟩ := mem_trailingEntries member
  have is : ms[j].key = market := marketKey
  have small : (c.acctOrEmpty ms[j].key).data.size < 2 ^ 64 := by
    have := bounds.2.1 _ (List.getElem_mem j.isLt)
    have : (c.acctOrEmpty ms[j].key).data.size = (c.acctOrEmpty (ms[j.val]).key).data.size := rfl
    omega
  change (c.acctOrEmpty ms[j].key).owner = _ at owner
  change UInt64.ofNat (c.acctOrEmpty ms[j].key).data.size = _ at size
  change byteArrayReadU32 (c.acctOrEmpty ms[j].key).data _ = _ at magic
  change byteArrayRead (c.acctOrEmpty ms[j].key).data _ = _ →
    byteArrayReadU64 (c.acctOrEmpty ms[j].key).data _ = _ at current
  rw [is] at owner size magic current small
  refine ⟨refreshed, unmarked, ⟨?_, ?_, magic⟩, current⟩
  · rw [owner]
    exact (key 4).symm
  · rw [← size, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]

end Percolator.Vault.Audit.Queue
