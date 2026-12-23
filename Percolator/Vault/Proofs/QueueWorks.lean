import Percolator.Vault.Proofs.QueueFresh
import LeanSVM.Verify.TransactionHandlerWorks

/-!
# Percolator.Vault.Proofs.QueueWorks

Promises 3b and 6 of `Percolator.Vault.Audit.Queue`: a request and a cancel that meet their conditions succeed.
-/
namespace Percolator.Vault.Audit.Queue

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslLoop
open Percolator Percolator.PercolatorVault
open Percolator.PercolatorVault.Queue

/-- A successful step of the model without a call, from `Handler.works`: a run whose `after` does nothing. -/
theorem works_quiet {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded) {dupErr : UInt64}
    (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup)
    (long : len.toNat ≤ ix.size) {v : α} {new : β}
    (sat : ∀ p ∈ (h c.slot).specs, p.2.Sat (trailingInputs c ms sg ix pid (prefixIndex n count) n) p.1)
    (apart : ∀ p ∈ (h c.slot).distinct, (trailingInputs c ms sg ix pid (prefixIndex n count) n).key p.1 ≠
      (trailingInputs c ms sg ix pid (prefixIndex n count) n).key p.2)
    (read : (h c.slot).read.eval (trailingInputs c ms sg ix pid (prefixIndex n count) n) = .ok v)
    (computed : ((h c.slot).compute v c.slot).eval = .ok new)
    (quiet : ∀ p, (h c.slot).after v c.slot new p = Pure.pure ()) :
    ∃ after, RanCalling (Handler.entry h getClockSlot dupErr) c ms sg ix pid after [] := by
  classical
  let d : Deployment := ⟨pid, Handler.entry h getClockSlot dupErr, fun _ => True, fun _ => False, fun _ => True,
    fun _ => True⟩
  have signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg := fun _ _ => .inr ⟨trivial, trivial⟩
  obtain ⟨before, done, after, post, at_, ran, _, _, _, success, _⟩ := Handler.works h safe bound d
    (cpi := defaultCpiHandler) (linked := []) (returns := fun _ _ => none)
    (defaultCpiHandler_satisfies_cpiPolicyNested _) unlinked_nil rfl signed bounds count unique long sat apart read
    computed (dupErr := dupErr) (fun s _ => ⟨s, by rw [quiet]; rfl⟩)
  rw [quiet] at ran
  obtain rfl : before = done := by injection ran
  rw [at_.calls] at success
  exact ⟨after, success⟩

/-- `works_quiet` with any called programs: the handler succeeds from the start state of the transaction. -/
theorem works_start {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded) {dupErr : UInt64}
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {returns : Handler.ReturnData}
    (policy : CpiPolicyNested pid cpi) (unlinked : PinnedUnlinked linked)
    (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup)
    (long : len.toNat ≤ ix.size) {v : α} {new : β}
    (sat : ∀ p ∈ (h c.slot).specs, p.2.Sat (trailingInputs c ms sg ix pid (prefixIndex n count) n) p.1)
    (apart : ∀ p ∈ (h c.slot).distinct, (trailingInputs c ms sg ix pid (prefixIndex n count) n).key p.1 ≠
      (trailingInputs c ms sg ix pid (prefixIndex n count) n).key p.2)
    (read : (h c.slot).read.eval (trailingInputs c ms sg ix pid (prefixIndex n count) n) = .ok v)
    (computed : ((h c.slot).compute v c.slot).eval = .ok new)
    (quiet : ∀ p, (h c.slot).after v c.slot new p = Pure.pure ()) :
    ∃ post, Handler.entry h getClockSlot dupErr ACC_MEM_LO (Handler.start c ms sg ix pid cpi linked returns) =
      .ok () post := by
  classical
  let d : Deployment := ⟨pid, Handler.entry h getClockSlot dupErr, fun _ => True, fun _ => False, fun _ => True,
    fun _ => True⟩
  have signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg := fun _ _ => .inr ⟨trivial, trivial⟩
  obtain ⟨_, _, _, post, _, _, _, run, _⟩ := Handler.works h safe bound d (cpi := cpi) (linked := linked)
    (returns := returns) policy unlinked rfl signed bounds count unique long sat apart read computed
    (dupErr := dupErr) (fun s _ => ⟨s, by rw [quiet]; rfl⟩)
  exact ⟨post, run⟩

/-- The trailing lookup finds the account with that key, when no account is passed twice. -/
private theorem findEval_of_mem {key : Pubkey} {missing dupErr : UInt64} :
    ∀ {es : List TrailEntry}, (∀ e ∈ es, e.dup = false) → (∃ e ∈ es, e.key = key) →
      ∃ e ∈ es, e.key = key ∧ findEval key missing dupErr es = .ok e
  | [], _, ⟨_, member, _⟩ => nomatch member
  | a :: es, once, ⟨e, member, same⟩ => by
    have fresh : a.dup = false := once a List.mem_cons_self
    by_cases first : a.key = key
    · exact ⟨a, List.mem_cons_self, first, by simp [findEval, fresh, first]⟩
    have later : e ∈ es := by
      rcases List.mem_cons.mp member with rfl | later
      · exact absurd same first
      · exact later
    obtain ⟨e', member', same', found⟩ :=
      findEval_of_mem (missing := missing) (dupErr := dupErr) (es := es)
        (fun b hb => once b (List.mem_cons_of_mem _ hb)) ⟨e, later, same⟩
    exact ⟨e', List.mem_cons_of_mem _ member', same', by simp [findEval, fresh, first, found]⟩

/-- A step that succeeds, then the rest. -/
private theorem ok_then {α β : Type} {m : Except UInt64 α} {f : α → Except UInt64 β} {a : α} {b : β}
    (first : m = .ok a) (rest : f a = .ok b) : (m >>= f) = .ok b := by
  subst first
  exact rest

private theorem exactSize_pass {ι : Type} {l : Nat} {x : Inputs ι} {i : ι} {n : UInt64}
    (size : (x.acct i).data.size = n.toNat) : (exactSize (l := l) i n).eval x = .ok () := by
  dsl_unpack exactSize
  rw [size, UInt64.ofNat_toNat]

/-- A position that is ready passes `freshLeg`, if the market's record of the vault's Core passes what is asked of
    it. -/
theorem freshLeg_ready {l : Nat} {pfl : Fin 5} {spec : AccountSpec (Option (Fin 5))}
    {owned : Query (Option (Fin 5)) l Unit} {x : Inputs (Fin 5)} {c : Chain} {core portfolio : Pubkey}
    {passed : List Pubkey} {i : Fin 8} (ready : PositionReady c core portfolio passed i.val)
    (own : x.acct pfl = c.acctOrEmpty portfolio)
    (rest : ∀ market ∈ passed, ∀ m d, ∃ e, findEval market m d x.rest = .ok e ∧ e.acct = c.acctOrEmpty market)
    (asked : ∀ e market, e.acct = c.acctOrEmpty market →
      Record c core market Market.size MktOff.magic MAGIC_MARKET → (c.acctOrEmpty market).lamports ≠ 0 →
      (AccountSpec.check (l := l) none spec).eval (x.extend e) = .ok () ∧ owned.eval (x.extend e) = .ok ()) :
    (freshLeg true pfl spec owned c.slot i).eval x = .ok () := by
  have at_ (off : UInt64) (small : off.toNat < 104) :
      ((legs pfl).fieldOff i.val off.toNat).toNat = (positionAt i.val off).toNat := legOff_eq i off small
  have active := at_ LegOff.active (by decide +kernel)
  have side := at_ LegOff.side (by decide +kernel)
  have refreshed := at_ LegOff.lastRefreshSlot (by decide +kernel)
  have unmarked := at_ LegOff.bankruptMark (by decide +kernel)
  have market := at_ LegOff.market (by decide +kernel)
  have entry := at_ LegOff.entryK (by decide +kernel)
  have post := at_ LegOff.postOracle (by decide +kernel)
  dsl_unpack freshLeg
  refine ⟨_, rfl, _, rfl, ?_⟩
  split
  case isFalse => rfl
  next open_ =>
    change (byteArrayRead (x.acct pfl).data ((legs pfl).fieldOff i.val LegOff.active.toNat).toNat != 0 &&
      byteArrayRead (x.acct pfl).data ((legs pfl).fieldOff i.val LegOff.side.toNat).toNat != SIDE_FLAT) = true
      at open_
    rw [own, active, side] at open_
    have isSide : byteArrayRead (x.acct (legs pfl).acct).data ((legs pfl).fieldOff i.val
        LegOff.side.toNat).toNat = byteAt c portfolio (positionAt i.val LegOff.side) := by
      change byteArrayRead (x.acct pfl).data _ = _
      rw [own, side]
      rfl
    rw [isSide]
    simp only [Bool.and_eq_true, bne_iff_ne] at open_
    obtain ⟨isRefreshed, isUnmarked, member, ⟨owner, size, magic⟩, live, isEntry, current, after⟩ :=
      ready open_.1 open_.2
    refine ok_then rfl (ok_then (a := ()) (ite_eq_left ?_) (ok_then rfl (ok_then (a := ()) (ite_eq_left ?_) ?_)))
    · change byteArrayReadU64 (x.acct pfl).data
        ((legs pfl).fieldOff i.val LegOff.lastRefreshSlot.toNat).toNat = c.slot
      rw [own, refreshed]
      exact isRefreshed
    · change byteArrayRead (x.acct pfl).data ((legs pfl).fieldOff i.val LegOff.bankruptMark.toNat).toNat = 0
      rw [own, unmarked]
      exact isUnmarked
    have key : ((legs pfl).key i LegOff.market.toNat).get x =
        keyAt c portfolio (positionAt i.val LegOff.market) := by
      change byteArrayReadPubkey (x.acct pfl).data _ = _
      rw [own, market]
      rfl
    obtain ⟨e, found, acct⟩ := rest _ member PErr.stalePortfolioLeg PErr.aliasedAccounts
    rw [← key] at found
    refine ok_then found ?_
    have data : (x.extend e).acct none = c.acctOrEmpty (keyAt c portfolio (positionAt i.val LegOff.market)) := acct
    obtain ⟨checked, passes⟩ := asked e _ acct ⟨owner, size, magic⟩ live
    refine ok_then (a := ()) checked ?_
    refine ok_then (a := ()) passes ?_
    refine ok_then (a := ()) (exactSize_pass (by rw [data]; exact size)) ?_
    refine ok_then rfl (ok_then rfl (ok_then (a := ()) (ite_eq_left ?_) (ok_then rfl (ok_then rfl
      (ok_then (a := ()) (ite_eq_left ?_) (ok_then rfl (ite_eq_left ?_)))))))
    · change byteArrayReadU64 (x.acct pfl).data ((legs pfl).fieldOff i.val LegOff.entryK.toNat).toNat =
        byteArrayReadU64 ((x.extend e).acct none).data
          (if byteAt c portfolio (positionAt i.val LegOff.side) = SIDE_LONG then MktOff.kLong else MktOff.kShort).toNat
      rw [own, data, entry]
      exact isEntry
    · change (byteArrayRead ((x.extend e).acct none).data _ != STATUS_ACTIVE ||
        byteArrayReadU64 ((x.extend e).acct none).data _ == c.slot) = true
      rw [data]
      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
      by_cases live : byteAt c (keyAt c portfolio (positionAt i.val LegOff.market)) MktOff.status = STATUS_ACTIVE
      · exact .inr (current live)
      · exact .inl live
    · change (byteArrayReadU64 ((x.extend e).acct none).data _ != c.slot ||
        byteArrayRead (x.acct pfl).data _ == 1) = true
      rw [data, own]
      change (_ || byteArrayRead (c.acctOrEmpty portfolio).data ((legs pfl).fieldOff i.val _).toNat == 1) = true
      rw [post]
      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
      exact after

/-- Different accounts, the lookups the two proofs need. -/
private theorem keys_distinct {ms : List TxAccMeta}
    (nodup : (ms.map TxAccMeta.key).Nodup) {i j : Nat} (hi : i < ms.length) (hj : j < ms.length) (before : i < j) :
    (ms.getD i ⟨default, false⟩).key ≠ (ms.getD j ⟨default, false⟩).key := by
  intro same
  have : (ms.map TxAccMeta.key)[i]'(by simpa using hi) = (ms.map TxAccMeta.key)[j]'(by simpa using hj) := by
    simpa [List.getD_eq_getElem?_getD, hi, hj] using same
  exact List.pairwise_iff_getElem.mp nodup i j _ _ before this

theorem keys_take {ms : List TxAccMeta} (nodup : (ms.map TxAccMeta.key).Nodup) (n : Nat) : ((ms.take n).map
    TxAccMeta.key).Nodup := by
  rw [List.map_take]
  exact nodup.sublist (List.take_sublist _ _)

private theorem writable_of {ms : List TxAccMeta} (writable : ∀ m ∈ ms.take 2, m.isWritable = true) {i : Nat}
    (low : i < 2) (at_ : i < ms.length) : metaIsWritable ms (ms[i]).key = true := by
  have member : ms[i] ∈ ms.take 2 := List.mem_take_iff_getElem.mpr ⟨i, Nat.lt_min.mpr ⟨low, at_⟩, rfl⟩
  exact List.any_eq_true.mpr ⟨ms[i], List.getElem_mem at_, by simp [writable _ member]⟩

/-- A record of the program, as the spec of a vault or a receipt asks for it. -/
theorem record_sat {ι : Type} {c : Chain} {pid k : Pubkey} {x : Inputs ι} {i : ι} {size magicOff : UInt64}
    {magic : UInt32} (record : Record c pid k size magicOff magic) (live : (c.acctOrEmpty k).lamports ≠ 0)
    (acct : x.acct i = c.acctOrEmpty k) (program : x.pid = pid) (writable : x.writable i = true) :
    AccountSpec.Sat x i
      { writable := true, owner := .program, minSize := size, tag := some (magicOff, magic),
        errTag := PErr.invalidMagic } := by
  obtain ⟨own, sized, mark⟩ := record
  refine
    { writable := fun _ => writable, signer := (fun h => nomatch h), owner := ?_, minSize := fun _ => ?_,
      magic := (fun _ _ h => nomatch h), tag := fun off expected h => ?_, lamports := fun _ => ?_ }
  · change (x.acct i).owner = x.pid
    rw [acct, program]
    exact own
  · rw [acct, sized, UInt64.ofNat_toNat]
    exact UInt64.le_refl _
  · cases h
    rw [acct]
    exact mark
  · rw [acct]
    exact live

private theorem signer_sat {ι : Type} {x : Inputs ι} {i : ι} (signed : x.signer i = true) :
    AccountSpec.Sat x i { signer := true } :=
  { writable := (fun h => nomatch h)
    signer := fun _ => signed
    owner := trivial
    minSize := fun h => absurd h (show ¬ (0 : UInt64) > 0 by decide)
    magic := (fun _ _ h => nomatch h)
    tag := (fun _ _ h => nomatch h)
    lamports := (fun h => nomatch h) }

private theorem cancelEntry_ran {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {after : Chain} (bounds : AgaveTxBounds c ms sg ix) (three : ms.length = 3)
    (ran : RanCalling (Handler.entry cancel getClockSlot PErr.aliasedAccounts) c ms sg ix pid after []) :
    RanCalling cancelEntry c ms sg ix pid after [] := by
  obtain ⟨st, post, same, stack, now, unix, noCalls, caller, privileges, lens, rent, policy, unlinked, run, result,
    made⟩ := ran
  refine ⟨st, post, same, stack, now, unix, noCalls, caller, privileges, lens, rent, policy, unlinked, ?_, result, made⟩
  rw [cancelEntry_eq, CheckedDispatch.exactly_run bounds same]
  simp only [three, Nat.lt_irrefl, ↓reduceIte]
  exact run

/-- The cancel handler accepts what `CancelWorks` asks for. -/
theorem cancel_accepts (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (nodup : (ms.map TxAccMeta.key).Nodup) (count : 3 ≤ ms.length)
    (writable : ∀ m ∈ ms.take 2, m.isWritable = true) :
    let key := fun i => (ms.getD i ⟨default, false⟩).key
    key 2 ∈ sg → IsVault c pid (key 0) → IsReceipt c pid (key 1) →
    (c.acctOrEmpty (key 0)).lamports ≠ 0 → (c.acctOrEmpty (key 1)).lamports ≠ 0 →
    keyAt c (key 1) PvRecOff.owner = key 2 → keyAt c (key 1) PvRecOff.vault = key 0 →
    word c (key 1) PvRecOff.pendingWithdrawShares ≤ word c (key 0) PvOff.totalPendingShares →
    let x := trailingInputs c ms sg ix pid (prefixIndex 3 count) 3
    ∃ v new, (∀ p ∈ (cancel c.slot).specs, p.2.Sat x p.1) ∧
      (∀ p ∈ (cancel c.slot).distinct, x.key p.1 ≠ x.key p.2) ∧ (cancel c.slot).read.eval x = .ok v ∧
      ((cancel c.slot).compute v c.slot).eval = .ok new := by
  intro key signed isVault isReceipt live0 live1 owner vault enough
  let x := trailingInputs c ms sg ix pid (prefixIndex 3 count) 3
  have keys : ∀ i : Fin 3, x.key i = key i.val := fun i =>
    (show _ = (ms.getD i.val ⟨default, false⟩).key by
      simp [x, trailingInputs, Query.inputs, prefixIndex, List.getD_eq_getElem?_getD,
        Nat.lt_of_lt_of_le i.isLt count])
  have acct : ∀ i : Fin 3, x.acct i = c.acctOrEmpty (key i.val) := fun i => keys i ▸ rfl
  have wr : ∀ i : Fin 3, i.val < 2 → x.writable i = true := fun i low =>
    writable_of writable low (Nat.lt_of_lt_of_le i.isLt count)
  have distinct : x.key 0 ≠ x.key 1 := by
    rw [keys, keys]
    exact keys_distinct nodup (by omega) (by omega) Nat.zero_lt_one
  let v : PercolatorVault.Queue.Cancel :=
    ⟨byteArrayReadU64 (x.acct 1).data PvRecOff.pendingWithdrawShares.toNat,
      byteArrayReadU64 (x.acct 0).data PvOff.totalPendingShares.toNat,
      byteArrayReadU64 (x.acct 1).data PvRecOff.shares.toNat,
      byteArrayReadU64 (x.acct 1).data PvRecOff.lastAccrualSlot.toNat,
      byteArrayReadU64 (x.acct 1).data PvRecOff.cumShareSlots.toNat⟩
  have read : (cancel c.slot).read.eval x = .ok v := by
    dsl_unpack cancel
    refine ⟨?_, rfl⟩
    dsl_unpack ownReceipt
    refine ⟨exactSize_pass ?_, exactSize_pass ?_, ?_, ?_⟩
    · rw [acct]
      exact isVault.2.1
    · rw [acct]
      exact isReceipt.2.1
    · rw [acct, keys]
      exact vault
    · rw [acct, keys]
      exact owner
  have computed : ((cancel c.slot).compute v c.slot).eval =
      .ok (v.queued - v.pending, accrued v.cum v.shares v.pending c.slot v.last) := by
    have le : v.pending ≤ v.queued := by
      change byteArrayReadU64 (x.acct 1).data _ ≤ byteArrayReadU64 (x.acct 0).data _
      rw [acct, acct]
      exact enough
    exact ok_then (a := v.queued - v.pending) (ite_eq_left le) rfl
  refine ⟨v, _, (fun p hp => by
      simp only [cancel, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact record_sat isVault live0 (acct 0) rfl (wr 0 (by decide))
      · exact record_sat isReceipt live1 (acct 1) rfl (wr 1 (by decide))
      · exact signer_sat (decide_eq_true (show x.key 2 ∈ sg from keys 2 ▸ signed))),
    (fun p hp => by
      simp only [cancel, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact distinct), read, computed⟩

theorem cancelWorks : CancelWorks := by
  intro c pid ms sg ix S key three writable tagged signed isVault isReceipt live0 live1 owner vault enough
  have count : 3 ≤ ms.length := Nat.le_of_eq three.symm
  obtain ⟨v, new, sat, apart, read, computed⟩ := cancel_accepts c pid ms sg ix S.keys count writable signed isVault
    isReceipt live0 live1 owner vault enough
  obtain ⟨after, ran⟩ := works_quiet cancel c ms sg ix pid (cancel_safe _) (cancel_bounded _)
    (dupErr := PErr.aliasedAccounts) S.bounds count (keys_take S.keys 3) (show 1 ≤ ix.size from tagged) sat apart read
    computed (fun _ => rfl)
  exact ⟨after, cancelEntry_ran S.bounds three ran⟩

private theorem add_pass {a b : UInt64} (fits : a.toNat + b.toNat < 2 ^ 64) : (Scalar.add a b).eval = .ok (a + b) :=
  ite_eq_left fits

/-- Every account passed after the fifth is found by its key. -/
theorem trailing_found {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (nodup : (ms.map TxAccMeta.key).Nodup) (count : 5 ≤ ms.length) :
    ∀ market ∈ (ms.drop 5).map (·.key), ∀ m d,
      ∃ e, findEval market m d (trailingInputs c ms sg ix pid (prefixIndex 5 count) 5).rest = .ok e ∧
        e.acct = c.acctOrEmpty market := by
  generalize xIs : trailingInputs c ms sg ix pid (prefixIndex 5 count) 5 = x
  have inX : x.rest = (trailingInputs c ms sg ix pid (prefixIndex 5 count) 5).rest := by rw [xIs]
  have once : ∀ e ∈ x.rest, e.dup = false := fun e member => by
    rw [inX] at member
    obtain ⟨j, -, rfl⟩ := mem_trailingEntries member
    refine decide_eq_false fun before => ?_
    obtain ⟨m, hm, same⟩ := List.mem_map.mp before
    obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.mp hm
    have below : i < j.val := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
    have at_ : i < ms.length := Nat.lt_trans below j.isLt
    refine keys_distinct nodup at_ j.isLt below ?_
    simp only [List.getD_eq_getElem?_getD, at_, j.isLt, getElem?_pos, Option.getD_some]
    exact same
  intro market member m d
  obtain ⟨meta_, inDrop, same⟩ := List.mem_map.mp member
  obtain ⟨i, hi, at_⟩ := List.mem_iff_getElem.mp inDrop
  rw [List.getElem_drop] at at_
  have small : 5 + i < ms.length := by
    rw [List.length_drop] at hi
    omega
  have inRest : trailingEntry c ms sg ⟨5 + i, small⟩ ∈ x.rest := by
    rw [inX]
    refine List.mem_map.mpr ⟨⟨5 + i, small⟩, List.mem_iff_getElem.mpr ⟨i, ?_, ?_⟩, rfl⟩
    · simp only [List.length_drop, List.length_finRange]
      omega
    · simp
  obtain ⟨e, inside, sameKey, found⟩ := findEval_of_mem (missing := m) (dupErr := d) once
    ⟨_, inRest, show ms[(⟨5 + i, small⟩ : Fin ms.length)].key = market by rw [← same, ← at_]; rfl⟩
  refine ⟨e, found, ?_⟩
  rw [inX] at inside
  obtain ⟨j, -, rfl⟩ := mem_trailingEntries inside
  change c.acctOrEmpty ms[j].key = _
  rw [show ms[j].key = market from sameKey]

/-- The request handler accepts what `RequestWorks` asks for. -/
theorem request_accepts (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (nodup : (ms.map TxAccMeta.key).Nodup) (count : 5 ≤ ms.length)
    (writable : ∀ m ∈ ms.take 2, m.isWritable = true) :
    let key := fun i => (ms.getD i ⟨default, false⟩).key
    let asked := byteArrayReadU64 ix 1
    let shares := word c (key 1) PvRecOff.shares
    let total := word c (key 0) PvOff.totalShares
    key 2 ∈ sg → IsVault c pid (key 0) → IsReceipt c pid (key 1) → IsVaultPortfolio c (key 0) (key 4) (key 3) →
    (c.acctOrEmpty (key 0)).lamports ≠ 0 → (c.acctOrEmpty (key 1)).lamports ≠ 0 →
    (c.acctOrEmpty (key 3)).lamports ≠ 0 →
    keyAt c (key 1) PvRecOff.owner = key 2 → keyAt c (key 1) PvRecOff.vault = key 0 →
    word c (key 1) PvRecOff.pendingWithdrawShares = 0 →
    0 < asked → asked ≤ shares → shares ≤ total → DEAD_PV_SHARES.toNat ≤ total.toNat - asked.toNat →
    (word c (key 3) PflOff.capital).toNat + (word c (key 3) PflOff.totalLockedMm).toNat < 2 ^ 64 →
    capNow c (key 0) (key 3) asked < 2 ^ 64 → (byteArrayReadU64 ix 9).toNat ≤ capNow c (key 0) (key 3) asked →
    c.slot.toNat + (word c (key 0) PvOff.withdrawDelaySlots).toNat < 2 ^ 64 →
    (word c (key 0) PvOff.totalPendingShares).toNat + asked.toNat < 2 ^ 64 →
    (∀ i < 8, PositionReady c (key 4) (key 3) ((ms.drop 5).map (·.key)) i) →
    let x := trailingInputs c ms sg ix pid (prefixIndex 5 count) 5
    ∃ v new, (∀ p ∈ (request c.slot).specs, p.2.Sat x p.1) ∧
      (∀ p ∈ (request c.slot).distinct, x.key p.1 ≠ x.key p.2) ∧ (request c.slot).read.eval x = .ok v ∧
      ((request c.slot).compute v c.slot).eval = .ok new := by
  intro key asked shares total signed isVault isReceipt isPortfolio live0 live1 live3 owner vault nothing positive
    atMost inTotal dead valueFits capFits minimum unlockFits queuedFits ready
  let x := trailingInputs c ms sg ix pid (prefixIndex 5 count) 5
  have keys : ∀ i : Fin 5, x.key i = key i.val := fun i =>
    (show _ = (ms.getD i.val ⟨default, false⟩).key by
      simp [x, trailingInputs, Query.inputs, prefixIndex, List.getD_eq_getElem?_getD,
        Nat.lt_of_lt_of_le i.isLt count])
  have acct : ∀ i : Fin 5, x.acct i = c.acctOrEmpty (key i.val) := fun i => keys i ▸ rfl
  have wr : ∀ i : Fin 5, i.val < 2 → x.writable i = true := fun i low =>
    writable_of writable low (Nat.lt_of_lt_of_le i.isLt count)
  have distinct : x.key 0 ≠ x.key 1 := by
    rw [keys, keys]
    exact keys_distinct nodup (by omega) (by omega) Nat.zero_lt_one
  have rest := trailing_found (c := c) (sg := sg) (ix := ix) (pid := pid) nodup count
  obtain ⟨isCore, isOwn, portfolio⟩ := isPortfolio
  have total3 : (c.acctOrEmpty (key 3)).data.size = PflOff.size.toNat := portfolio.2.1
  let v : PercolatorVault.Queue.Request :=
    ⟨byteArrayReadU64 ix 1, byteArrayReadU64 ix 9,
      byteArrayReadU64 (x.acct 1).data PvRecOff.shares.toNat,
      byteArrayReadU64 (x.acct 0).data PvOff.totalShares.toNat,
      byteArrayReadU64 (x.acct 0).data PvOff.withdrawDelaySlots.toNat,
      byteArrayReadU64 (x.acct 1).data PvRecOff.pendingWithdrawShares.toNat,
      byteArrayReadU64 (x.acct 0).data PvOff.totalPendingShares.toNat,
      byteArrayReadU64 (x.acct 1).data PvRecOff.lastAccrualSlot.toNat,
      byteArrayReadU64 (x.acct 1).data PvRecOff.cumShareSlots.toNat,
      byteArrayReadU64 (x.acct 3).data PflOff.capital.toNat,
      byteArrayReadU64 (x.acct 3).data PflOff.totalLockedMm.toNat⟩
  have sharesIs : v.shares = shares := by
    change byteArrayReadU64 (x.acct 1).data _ = _
    rw [acct]
    rfl
  have totalIs : v.total = total := by
    change byteArrayReadU64 (x.acct 0).data _ = _
    rw [acct]
    rfl
  have delayIs : v.delay = word c (key 0) PvOff.withdrawDelaySlots := by
    change byteArrayReadU64 (x.acct 0).data _ = _
    rw [acct]
    rfl
  have queuedIs : v.queued = word c (key 0) PvOff.totalPendingShares := by
    change byteArrayReadU64 (x.acct 0).data _ = _
    rw [acct]
    rfl
  have freeIs : v.free = word c (key 3) PflOff.capital := by
    change byteArrayReadU64 (x.acct 3).data _ = _
    rw [acct]
    rfl
  have lockedIs : v.locked = word c (key 3) PflOff.totalLockedMm := by
    change byteArrayReadU64 (x.acct 3).data _ = _
    rw [acct]
    rfl
  have pendingZero : v.pending = 0 := by
    change byteArrayReadU64 (x.acct 1).data _ = _
    rw [acct]
    exact nothing
  have read : (request c.slot).read.eval x = .ok v := by
    dsl_unpack request
    refine ⟨?_, ?_, ?_, exactSize_pass (by rw [acct]; exact total3), ?_, pendingZero, ?_, rfl⟩
    · dsl_unpack ownReceipt
      refine ⟨exactSize_pass ?_, exactSize_pass ?_, ?_, ?_⟩
      · rw [acct]
        exact isVault.2.1
      · rw [acct]
        exact isReceipt.2.1
      · rw [acct, keys]
        exact vault
      · rw [acct, keys]
        exact owner
    · rw [keys, acct]
      exact isCore
    · rw [keys, acct]
      exact isOwn
    · change (decide (v.asked > 0) && decide (v.asked ≤ v.shares) && decide (v.shares ≤ v.total) &&
        decide (v.total - v.asked ≥ DEAD_PV_SHARES)) = true
      have fits : v.asked ≤ v.total := by
        rw [totalIs]
        exact UInt64.le_trans atMost inTotal
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨positive, sharesIs ▸ atMost⟩, sharesIs ▸ totalIs ▸ inTotal⟩, UInt64.le_iff_toNat_le.mpr ?_⟩
      rw [UInt64.toNat_sub_of_le _ _ fits, totalIs]
      exact dead
    · refine (SlotTable.allSlots_eval_ok_iff (legs 3) _ _).mpr fun i => ?_
      refine freshLeg_ready (ready i.val i.isLt) (acct 3) rest fun e market same record live => ⟨?_, rfl⟩
      obtain ⟨owner, size, magic⟩ := record
      have data : (x.extend e).acct none = c.acctOrEmpty market := same
      refine (AccountSpec.check_eval_ok_iff (l := 17) none marketSpec _).mpr
        { writable := (fun h => nomatch h)
          signer := (fun h => nomatch h)
          owner := by
            change ((x.extend e).acct none).owner = x.key 4
            rw [data, keys 4]
            exact owner
          minSize := fun _ => by
            rw [data, size, UInt64.ofNat_toNat]
            exact UInt64.le_refl _
          magic := (fun _ _ h => nomatch h)
          tag := fun off expected h => by
            cases h
            rw [data]
            exact magic
          lamports := fun _ => by
            rw [data]
            exact live }
  have value : (v.free + v.locked).toNat =
      (word c (key 3) PflOff.capital).toNat + (word c (key 3) PflOff.totalLockedMm).toNat := by
    rw [freeIs, lockedIs, UInt64.toNat_add, Nat.mod_eq_of_lt valueFits]
  have nonzero : v.total ≠ 0 := by
    intro zero
    have le : asked ≤ total := UInt64.le_trans atMost inTotal
    rw [← totalIs, zero] at le
    exact absurd (UInt64.lt_of_lt_of_le positive le) (by decide)
  have quotient : v.asked.toNat * (v.free + v.locked).toNat / v.total.toNat = capNow c (key 0) (key 3) asked := by
    rw [value, totalIs]
    rfl
  have computed : ∃ new, ((request c.slot).compute v c.slot).eval = .ok new := by
    have cap : (Scalar.mulDiv v.asked (v.free + v.locked) v.total).eval =
        .ok (UInt64.ofNat (capNow c (key 0) (key 3) asked)) := by
      change (if v.total ≠ 0 ∧ v.asked.toNat * (v.free + v.locked).toNat / v.total.toNat < 2 ^ 64 then _ else _) = _
      rw [ite_eq_left ⟨nonzero, quotient ▸ capFits⟩, quotient]
    have atLeast : v.minCap ≤ UInt64.ofNat (capNow c (key 0) (key 3) asked) := by
      refine UInt64.le_iff_toNat_le.mpr ?_
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt capFits]
      exact minimum
    exact ⟨_, ok_then (add_pass (delayIs ▸ unlockFits)) (ok_then (add_pass (freeIs ▸ lockedIs ▸ valueFits))
      (ok_then cap (ok_then (a := ()) (ite_eq_left (decide_eq_true atLeast))
        (ok_then (add_pass (queuedIs ▸ queuedFits)) rfl))))⟩
  obtain ⟨new, computed⟩ := computed
  let spec : AccountSpec (Fin 5) :=
    { owner := .account 4, minSize := PflOff.size, tag := some (PflOff.magic, MAGIC_PORTFOLIO),
      errTag := PErr.invalidMagic }
  have portfolioSat : spec.Sat x 3 :=
    { writable := (fun h => nomatch h)
      signer := (fun h => nomatch h)
      owner := by
        change (x.acct 3).owner = x.key 4
        rw [acct, keys]
        exact portfolio.1
      minSize := fun _ => by
        rw [acct]
        change PflOff.size ≤ UInt64.ofNat (c.acctOrEmpty (key 3)).data.size
        rw [total3, UInt64.ofNat_toNat]
        exact UInt64.le_refl _
      magic := (fun _ _ h => nomatch h)
      tag := fun off expected h => by
        cases h
        rw [acct]
        exact portfolio.2.2
      lamports := fun _ => by
        rw [acct]
        exact live3 }
  exact ⟨v, _, (fun p hp => by
      simp only [request, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact record_sat isVault live0 (acct 0) rfl (wr 0 (by decide))
      · exact record_sat isReceipt live1 (acct 1) rfl (wr 1 (by decide))
      · exact signer_sat (decide_eq_true (show x.key 2 ∈ sg from keys 2 ▸ signed))
      · exact portfolioSat),
    (fun p hp => by
      simp only [request, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact distinct), read, computed⟩

theorem requestWorks : RequestWorks := by
  intro c pid ms sg ix S key asked shares total count writable long signed isVault isReceipt isPortfolio live0 live1
    live3 owner vault nothing positive atMost inTotal dead valueFits capFits minimum unlockFits queuedFits ready
  obtain ⟨v, new, sat, apart, read, computed⟩ := request_accepts c pid ms sg ix S.keys count writable signed isVault
    isReceipt isPortfolio live0 live1 live3 owner vault nothing positive atMost inTotal dead valueFits capFits minimum
    unlockFits queuedFits ready
  obtain ⟨after, ran⟩ := works_quiet request c ms sg ix pid (request_safe _) (request_bounded _)
    (dupErr := PErr.aliasedAccounts) S.bounds count (keys_take S.keys 5) (show 17 ≤ ix.size from long) sat apart read
    computed (fun _ => rfl)
  rw [← requestEntry_eq] at ran
  exact ⟨after, ran⟩

end Percolator.Vault.Audit.Queue
