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
def legOff (i : Fin 8) (off : UInt64) : Nat := ((legs (3 : Fin 5)).fieldOff i.val off.toNat).toNat

/-- The offsets of the promise are those of the program. -/
theorem legOff_eq (i : Fin 8) (off : UInt64) (small : off.toNat < 104) :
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
    trailing accounts, passed what was asked of it, is booked at the market's index, and has this slot's price if it is
    active. -/
theorem freshLeg_open {l : Nat} {x : Inputs (Fin 5)} {now : UInt64} {i : Fin 8} {pfl : Fin 5}
    {spec : AccountSpec (Option (Fin 5))} {owned : Query (Option (Fin 5)) l Unit}
    (ok : (freshLeg true pfl spec owned now i).eval x = .ok ())
    (live : (byteArrayRead (x.acct pfl).data (legOff i LegOff.active) != 0 &&
      byteArrayRead (x.acct pfl).data (legOff i LegOff.side) != SIDE_FLAT) = true) :
    byteArrayReadU64 (x.acct pfl).data (legOff i LegOff.lastRefreshSlot) = now ∧
    byteArrayRead (x.acct pfl).data (legOff i LegOff.bankruptMark) = 0 ∧
    ∃ e ∈ x.rest, e.key = byteArrayReadPubkey (x.acct pfl).data (legOff i LegOff.market) ∧
      AccountSpec.Sat (x.extend e) none spec ∧ owned.eval (x.extend e) = .ok () ∧
      UInt64.ofNat e.acct.data.size = Market.size ∧
      byteArrayReadU64 (x.acct pfl).data (legOff i LegOff.entryK) = byteArrayReadU64 e.acct.data
        (if byteArrayRead (x.acct pfl).data (legOff i LegOff.side) = SIDE_LONG then MktOff.kLong
          else MktOff.kShort).toNat ∧
      (byteArrayRead e.acct.data MktOff.status.toNat = STATUS_ACTIVE →
        byteArrayReadU64 e.acct.data MktOff.lastOracleSlot.toNat = now) ∧
      (byteArrayReadU64 e.acct.data MktOff.lastOracleSlot.toNat ≠ now ∨
        byteArrayRead (x.acct pfl).data (legOff i LegOff.postOracle) = 1) := by
  dsl_unpack freshLeg at ok
  obtain ⟨a, active, side, isSide, ok⟩ := ok
  obtain rfl : byteArrayRead (x.acct pfl).data (legOff i LegOff.active) = a := Except.ok.inj active
  obtain rfl : byteArrayRead (x.acct pfl).data (legOff i LegOff.side) = side := Except.ok.inj isSide
  simp only [Bool.true_and] at ok
  rw [ite_eq_left live] at ok
  dsl_unpack findTrailing at ok
  dsl_unpack withTrailing at ok
  obtain ⟨last, lastRead, lastNow, mark, markRead, markZero, ok⟩ := ok
  obtain ⟨e, found, ok⟩ := except_bind ok
  obtain ⟨_, checked, ok⟩ := except_bind ok
  obtain ⟨_, asked, ok⟩ := except_bind ok
  obtain ⟨_, sized, ok⟩ := except_bind ok
  obtain ⟨k, kRead, ok⟩ := except_bind ok
  obtain ⟨entry, entryRead, ok⟩ := except_bind ok
  obtain ⟨_, booked, ok⟩ := except_bind ok
  obtain ⟨oracle, oracleRead, ok⟩ := except_bind ok
  obtain ⟨status, statusRead, ok⟩ := except_bind ok
  obtain ⟨_, current, ok⟩ := except_bind ok
  obtain ⟨member, key, -⟩ := findEval_ok found
  have sat := (AccountSpec.check_eval_ok_iff (l := l) none spec (x.extend e)).mp checked
  obtain rfl : byteArrayReadU64 (x.acct pfl).data (legOff i LegOff.lastRefreshSlot) = last := Except.ok.inj lastRead
  obtain rfl : byteArrayRead (x.acct pfl).data (legOff i LegOff.bankruptMark) = mark := Except.ok.inj markRead
  obtain rfl : byteArrayReadU64 e.acct.data
      (if byteArrayRead (x.acct pfl).data (legOff i LegOff.side) = SIDE_LONG then MktOff.kLong
        else MktOff.kShort).toNat = k := Except.ok.inj kRead
  obtain rfl : byteArrayReadU64 (x.acct pfl).data (legOff i LegOff.entryK) = entry := Except.ok.inj entryRead
  obtain rfl : byteArrayReadU64 e.acct.data MktOff.lastOracleSlot.toNat = oracle := Except.ok.inj oracleRead
  obtain rfl : byteArrayRead e.acct.data MktOff.status.toNat = status := Except.ok.inj statusRead
  obtain ⟨_, -, ok⟩ := except_bind ok
  obtain ⟨post, postRead, last⟩ := except_bind ok
  obtain rfl : byteArrayRead (x.acct pfl).data (legOff i LegOff.postOracle) = post := Except.ok.inj postRead
  refine ⟨lastNow, markZero, e, member, key, sat, asked, exactSize_ok sized, ?_, ?_, ?_⟩
  · change (if byteArrayReadU64 (x.acct pfl).data (legOff i LegOff.entryK) = byteArrayReadU64 e.acct.data
          (if byteArrayRead (x.acct pfl).data (legOff i LegOff.side) = SIDE_LONG then MktOff.kLong
            else MktOff.kShort).toNat then (Except.ok () : Except UInt64 Unit)
          else .error PErr.stalePortfolioLeg) = .ok _ at booked
    by_cases holds : byteArrayReadU64 (x.acct pfl).data (legOff i LegOff.entryK) = byteArrayReadU64 e.acct.data
        (if byteArrayRead (x.acct pfl).data (legOff i LegOff.side) = SIDE_LONG then MktOff.kLong
          else MktOff.kShort).toNat
    · exact holds
    · rw [ite_eq_right holds] at booked
      cases booked
  · intro isActive
    change (if _ then _ else _) = _ at current
    split at current
    next holds => simpa [isActive] using holds
    next => cases current
  · change (if _ then _ else _) = _ at last
    split at last
    next holds => simpa using holds
    next => cases last

/-- A position that passed `freshLeg` is ready, as Request's promises say it. -/
theorem ready_of_passes {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (bounds : AgaveTxBounds c ms sg ix) {count : 5 ≤ ms.length} {l : Nat} {pfl : Fin 5}
    {spec : AccountSpec (Option (Fin 5))} {owned : Query (Option (Fin 5)) l Unit} {core portfolio : Pubkey}
    {i : Nat} (below : i < 8)
    (passes : (freshLeg true pfl spec owned c.slot ⟨i, below⟩).eval
      (Query.trailingInputs c ms sg ix pid (prefixIndex 5 count) 5) = .ok ())
    (own : (Query.trailingInputs c ms sg ix pid (prefixIndex 5 count) 5).acct pfl = c.acctOrEmpty portfolio)
    (market : ∀ e, AccountSpec.Sat ((Query.trailingInputs c ms sg ix pid (prefixIndex 5 count) 5).extend e) none spec →
      owned.eval ((Query.trailingInputs c ms sg ix pid (prefixIndex 5 count) 5).extend e) = .ok () →
      e.acct.owner = core ∧ byteArrayReadU32 e.acct.data MktOff.magic.toNat = MAGIC_MARKET ∧ e.acct.lamports ≠ 0) :
    PositionReady c core portfolio ((ms.drop 5).map (·.key)) i := by
  unfold PositionReady
  dsimp only
  intro live open_
  have offset (off : UInt64) (small : off.toNat < 104) : legOff ⟨i, below⟩ off = (positionAt i off).toNat :=
    legOff_eq ⟨i, below⟩ off small
  have activeAt := offset LegOff.active (by decide +kernel)
  have sideAt := offset LegOff.side (by decide +kernel)
  have refreshedAt := offset LegOff.lastRefreshSlot (by decide +kernel)
  have markAt := offset LegOff.bankruptMark (by decide +kernel)
  have marketAt := offset LegOff.market (by decide +kernel)
  have entryAt := offset LegOff.entryK (by decide +kernel)
  have postAt := offset LegOff.postOracle (by decide +kernel)
  obtain ⟨refreshed, unmarked, e, member, marketKey, sat, asked, size, booked, current, after⟩ :=
    freshLeg_open passes (by
      have isLive := fun zero =>
        live ((congrArg (byteArrayRead (c.acctOrEmpty portfolio).data) activeAt).symm.trans zero)
      have isOpen := fun flat =>
        open_ ((congrArg (byteArrayRead (c.acctOrEmpty portfolio).data) sideAt).symm.trans flat)
      rw [own]
      exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr isLive, bne_iff_ne.mpr isOpen⟩)
  obtain ⟨owner, magic, lamports⟩ := market e sat asked
  rw [own] at refreshed unmarked marketKey booked after
  replace refreshed := (congrArg (byteArrayReadU64 (c.acctOrEmpty portfolio).data) refreshedAt).symm.trans refreshed
  replace unmarked := (congrArg (byteArrayRead (c.acctOrEmpty portfolio).data) markAt).symm.trans unmarked
  replace marketKey : e.key = keyAt c portfolio (positionAt i LegOff.market) :=
    marketKey.trans (congrArg (byteArrayReadPubkey (c.acctOrEmpty portfolio).data) marketAt)
  replace after := after.imp_right fun one =>
    (congrArg (byteArrayRead (c.acctOrEmpty portfolio).data) postAt).symm.trans one
  let same := fun sideOff entryOff : Nat =>
    byteArrayReadU64 (c.acctOrEmpty portfolio).data entryOff = byteArrayReadU64 e.acct.data
      (if byteArrayRead (c.acctOrEmpty portfolio).data sideOff = SIDE_LONG then MktOff.kLong else MktOff.kShort).toNat
  replace booked : same (positionAt i LegOff.side).toNat (positionAt i LegOff.entryK).toNat :=
    Eq.mp (congr (congrArg same sideAt) entryAt) booked
  dsimp only [same] at booked
  obtain ⟨j, inRest, rfl⟩ := mem_trailingEntries member
  have is : ms[j].key = keyAt c portfolio (positionAt i LegOff.market) := marketKey
  have small : (c.acctOrEmpty ms[j].key).data.size < 2 ^ 64 := by
    have := bounds.2.1 _ (List.getElem_mem j.isLt)
    have : (c.acctOrEmpty ms[j].key).data.size = (c.acctOrEmpty (ms[j.val]).key).data.size := rfl
    omega
  have entryIs : (trailingEntry c ms sg j).acct = c.acctOrEmpty ms[j].key := rfl
  rw [entryIs] at owner size magic current after booked lamports
  rw [is] at owner size magic current after booked lamports small
  refine ⟨refreshed, unmarked, ?_, ⟨owner, ?_, magic⟩, lamports, booked, current, after⟩
  · have passed : ms[j] ∈ ms.drop 5 :=
      List.mem_iff_getElem.mpr ⟨j.val - 5, by rw [List.length_drop]; omega, by
        simp [Nat.add_sub_cancel' inRest]⟩
    exact List.mem_map.mpr ⟨_, passed, is⟩
  · rw [← size, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]

theorem requestOnlyUpToDate : RequestOnlyUpToDate := fun q i below => by
  intro field live open_ market
  obtain ⟨c, pid, ms, sg, ix, after, calls, bounds, ran⟩ := q
  obtain ⟨-, count, facts⟩ := request_ran bounds ran
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, fresh, -⟩ := facts
  have key (j : Fin 5) : (ms.getD j.val ⟨default, false⟩).key =
      (Query.trailingInputs c ms sg ix pid (prefixIndex 5 count) 5).key j := by
    have le : j.val < ms.length := Nat.lt_of_lt_of_le j.isLt count
    simp only [List.getD_eq_getElem?_getD, le, getElem?_pos, Option.getD_some]
    rfl
  have at3 : (Query.trailingInputs c ms sg ix pid (prefixIndex 5 count) 5).acct 3 =
      c.acctOrEmpty (ms.getD 3 ⟨default, false⟩).key := by
    rw [show (ms.getD 3 ⟨default, false⟩).key = _ from key 3]
    rfl
  have ready : PositionReady c (ms.getD 4 ⟨default, false⟩).key (ms.getD 3 ⟨default, false⟩).key
      ((ms.drop 5).map (·.key)) i := by
    refine ready_of_passes bounds below (fresh ⟨i, below⟩) at3 fun e sat _ => ?_
    refine ⟨sat.owner.trans (key 4).symm, sat.tag _ _ rfl, sat.lamports rfl⟩
  obtain ⟨refreshed, unmarked, -, record, -, -, current, -⟩ := ready live open_
  exact ⟨refreshed, unmarked, record, current⟩

end Percolator.Vault.Audit.Queue
