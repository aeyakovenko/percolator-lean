import Percolator.Incentives.Proofs.Twice

/-!
# Percolator.Incentives.Proofs.Short

A pool's cap covers its claims: the scores not yet claimed add up to at most the total, and their shares of the cap
to at most what is left.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-- The checkpoint `k` counts for the pool `q`. -/
def Matches (c : Chain) (q k : Pubkey) : Prop :=
  (chkAt c k).cfg = (poolAt c q).cfg ∧ (chkAt c k).target = (poolAt c q).target ∧
    (chkAt c k).lastEpoch = (poolAt c q).epoch

instance (c : Chain) (q k : Pubkey) : Decidable (Matches c q k) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (pid : Pubkey) (c : Chain) (k : Pubkey) : Decidable (Chk pid c k) :=
  inferInstanceAs (Decidable (Rec _ _ _ _ _))

/-- What the checkpoint `k` may still claim of the pool `q`, as a score. -/
def open_ (pid : Pubkey) (c : Chain) (q k : Pubkey) : Nat :=
  if Chk pid c k ∧ Matches c q k ∧ (chkAt c k).hasClaimed = 0 then (chkAt c k).epochScore.toNat else 0

structure PoolOpen (pid : Pubkey) (c : Chain) (q : Pubkey) : Prop where
  live : (c.acctOrEmpty q).lamports ≠ 0
  scores : ∀ L : List Pubkey, L.Nodup → (L.map (open_ pid c q)).sum ≤ (poolAt c q).totalScore.toNat
  left : ∀ L : List Pubkey, L.Nodup →
    (L.map (open_ pid c q)).sum * (poolAt c q).epochMintCap.toNat +
      (poolAt c q).totalMinted.toNat * (poolAt c q).totalScore.toNat ≤
      (poolAt c q).totalScore.toNat * (poolAt c q).epochMintCap.toNat
  early : c.slot.toNat < claimOpen (configAt c (poolAt c q).cfg) (poolAt c q).epoch.toNat →
    (poolAt c q).totalMinted.toNat = 0

structure Short (pid : Pubkey) (c : Chain) : Prop where
  pool : ∀ q, IsPool pid c q → PoolOpen pid c q
  backed : ∀ k, Chk pid c k → (chkAt c k).epochScore.toNat ≠ 0 →
    ∃ q, IsPool pid c q ∧ Matches c q k ∧ 0 < (poolAt c q).epochMintCap.toNat

theorem open_le_of {pid : Pubkey} {c c' : Chain} {q k : Pubkey} (same : poolAt c' q = poolAt c q)
    (chk : Chk pid c' k → Chk pid c k ∧ chkAt c' k = chkAt c k) : open_ pid c' q k ≤ open_ pid c q k := by
  unfold open_
  by_cases is : Chk pid c' k ∧ Matches c' q k ∧ (chkAt c' k).hasClaimed = 0
  · obtain ⟨was, equal⟩ := chk is.1
    have matched : Matches c q k := by
      have := is.2.1
      unfold Matches at this ⊢
      rwa [equal, same] at this
    rw [ite_eq_left is, ite_eq_left (show _ ∧ _ ∧ _ from ⟨was, matched, equal ▸ is.2.2⟩), equal]
    exact Nat.le_refl _
  · rw [ite_eq_right is]
    exact Nat.zero_le _

/-- What every step shows of a pool that it does not write. -/
theorem keeps_pool_open {pid : Pubkey} {c c' : Chain} {q : Pubkey} (before : PoolOpen pid c q)
    (same : poolAt c' q = poolAt c q) (live : (c'.acctOrEmpty q).lamports ≠ 0)
    (less : ∀ L : List Pubkey, L.Nodup → (L.map (open_ pid c' q)).sum ≤ (L.map (open_ pid c q)).sum)
    (slot : c.slot.toNat ≤ c'.slot.toNat)
    (opens : claimOpen (configAt c' (poolAt c q).cfg) (poolAt c q).epoch.toNat =
      claimOpen (configAt c (poolAt c q).cfg) (poolAt c q).epoch.toNat) : PoolOpen pid c' q := by
  refine ⟨live, fun L nodup => ?_, fun L nodup => ?_, fun early => ?_⟩
  · rw [same]
    exact Nat.le_trans (less L nodup) (before.scores L nodup)
  · rw [same]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (less L nodup)) _) (before.left L nodup)
  · rw [same] at early ⊢
    rw [opens] at early
    exact before.early (Nat.lt_of_le_of_lt slot early)

/-- A step that writes no pool and only removes scores. -/
theorem short_less {pid : Pubkey} {c c' : Chain} (slot : c.slot.toNat ≤ c'.slot.toNat) (before : Short pid c)
    (opens : ∀ q, IsPool pid c q → claimOpen (configAt c' (poolAt c q).cfg) (poolAt c q).epoch.toNat =
      claimOpen (configAt c (poolAt c q).cfg) (poolAt c q).epoch.toNat)
    (back : ∀ q, IsPool pid c' q → IsPool pid c q)
    (keep : ∀ q, IsPool pid c q → IsPool pid c' q ∧ poolAt c' q = poolAt c q ∧ (c'.acctOrEmpty q).lamports ≠ 0)
    (chk : ∀ k, Chk pid c' k → (Chk pid c k ∧ chkAt c' k = chkAt c k) ∨ (chkAt c' k).epochScore.toNat = 0) :
    Short pid c' := by
  have less : ∀ q, IsPool pid c q → ∀ k, open_ pid c' q k ≤ open_ pid c q k := by
    intro q pool k
    by_cases is : Chk pid c' k
    · rcases chk k is with old | zero
      · exact open_le_of (keep q pool).2.1 fun _ => old
      · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _)
        unfold open_
        split
        · exact zero
        · rfl
    · exact Nat.le_trans (Nat.le_of_eq (ite_eq_right fun h => is h.1)) (Nat.zero_le _)
  refine ⟨fun q pool' => ?_, fun k is score => ?_⟩
  · have pool := back q pool'
    obtain ⟨-, same, live⟩ := keep q pool
    exact keeps_pool_open (before.pool q pool) same live
      (fun L _ => sum_le_sum L fun k _ => less q pool k) slot (opens q pool)
  · rcases chk k is with ⟨was, equal⟩ | zero
    · rw [equal] at score
      obtain ⟨q, pool, matched, cap⟩ := before.backed k was score
      obtain ⟨pool', same, -⟩ := keep q pool
      refine ⟨q, pool', ?_, same ▸ cap⟩
      unfold Matches at matched ⊢
      rw [equal, same]
      exact matched
    · exact absurd zero score

theorem sameChk {c c' : Chain} {k : Pubkey} (data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    chkAt c' k = chkAt c k ∧ poolAt c' k = poolAt c k := by
  unfold chkAt poolAt
  rw [data]
  exact ⟨rfl, rfl⟩

theorem pool_not_chk {pid : Pubkey} {c : Chain} {k : Pubkey} (pool : IsPool pid c k) (chk : Chk pid c k) : False :=
  absurd (pool.size_of chk) (by decide)

/-- What `Still` at a key says about pools and checkpoints there. -/
theorem still_pool {pid : Pubkey} {c c' : Chain} {q : Pubkey} (same : Still pid c c' q) :
    (IsPool pid c' q → IsPool pid c q) ∧
    (IsPool pid c q → (c.acctOrEmpty q).lamports ≠ 0 →
      IsPool pid c' q ∧ poolAt c' q = poolAt c q ∧ (c'.acctOrEmpty q).lamports ≠ 0) :=
  ⟨fun is => (same.back claimed_pool is).1, fun is live =>
    have kept := same.keep claimed_pool is live
    ⟨kept.1, (sameChk kept.2.1).2, kept.2.2⟩⟩

theorem still_chk {pid : Pubkey} {c c' : Chain} {k : Pubkey} (same : Still pid c c' k) (is : Chk pid c' k) :
    Chk pid c k ∧ chkAt c' k = chkAt c k := by
  have back := same.back claimed_chk is
  exact ⟨back.1, (sameChk back.2).1⟩

theorem short_step {dep : Deployment} {c c' : Chain} (notSystem : dep.progId ≠ systemProgId)
    (step : Step dep.progId c c') (slot : c.slot.toNat ≤ c'.slot.toNat)
    (opens : ∀ q, IsPool dep.progId c q →
      claimOpen (configAt c' (poolAt c q).cfg) (poolAt c q).epoch.toNat =
        claimOpen (configAt c (poolAt c q).cfg) (poolAt c q).epoch.toNat)
    (one : OnePool dep.progId c') (before : Short dep.progId c) : Short dep.progId c' := by
  cases step with
  | quiet same =>
    exact short_less slot before opens (fun q => (still_pool (same q)).1)
      (fun q pool => (still_pool (same q)).2 pool (before.pool q pool).live)
      (fun k is => .inl (still_chk (same k) is))
  | close d ok program others =>
    obtain ⟨closed, -⟩ := closeCheckpoint_effect d ok
    obtain ⟨-, -, -, -, -, -, -, record, -⟩ := closeCheckpoint_onlyIf d ok
    have was : Chk dep.progId d.c d.chk.key := program ▸ record.2
    have gone : (d.committed.acctOrEmpty d.chk.key).data.size = 0 := closed.2.1
    have noPool : ¬IsPool dep.progId d.committed d.chk.key := fun is => by
      exact absurd (gone.symm.trans is.2.1) (by decide)
    have noChk : ¬Chk dep.progId d.committed d.chk.key := fun is => by
      exact absurd (gone.symm.trans is.2.1) (by decide)
    have apart (q : Pubkey) (pool : IsPool dep.progId d.c q) : q ≠ d.chk.key := fun eq =>
      pool_not_chk (eq ▸ pool) was
    refine short_less slot before opens (fun q is => ?_)
      (fun q pool => (still_pool (others q (apart q pool))).2 pool (before.pool q pool).live) (fun k is => ?_)
    · exact (still_pool (others q fun eq => noPool (eq ▸ is))).1 is
    · exact .inl (still_chk (others k fun eq => noChk (eq ▸ is)) is)
  | opened d ok program others =>
    obtain ⟨new, survives, -, -, -, -, -, -, -, score, -⟩ := openCheckpoint_effect d ok
    have unused : (d.c.acctOrEmpty d.chk.key).owner = systemProgId := new.1.1
    have system : (d.c.acctOrEmpty d.chk.key).owner ≠ dep.progId := fun own => notSystem (own.symm.trans unused)
    have size : (d.committed.acctOrEmpty d.chk.key).data.size = ReceiptCheckpoint.size.toNat := new.2.2.1
    have noPool : ¬IsPool dep.progId d.committed d.chk.key := fun is =>
      absurd (size.symm.trans is.2.1) (by decide)
    have apart (q : Pubkey) (pool : IsPool dep.progId d.c q) : q ≠ d.chk.key := fun eq => system (eq ▸ pool.1)
    refine short_less slot before opens (fun q is => ?_)
      (fun q pool => (still_pool (others q (apart q pool))).2 pool (before.pool q pool).live) (fun k is => ?_)
    · exact (still_pool (others q fun eq => noPool (eq ▸ is))).1 is
    · by_cases eq : k = d.chk.key
      · refine .inr ?_
        have now : chkAt d.committed d.chk.key = d.chk.after := by
          unfold chkAt
          rw [show d.committed.acctOrEmpty d.chk.key = d.chk.new from (d.after_survivor ok survives).symm]
          rfl
        rw [eq, now, score]
        rfl
      · exact .inl (still_chk (others k eq) is)
  | pool d ok program others =>
    obtain ⟨new, survives, marker, -, -, -, -, total, minted, -⟩ := openPool_effect d ok
    have system : (d.c.acctOrEmpty d.pool.key).owner ≠ dep.progId := fun own => notSystem (own.symm.trans new.1.1)
    have made := rec_new ok new survives marker
    have is : IsPool dep.progId d.committed d.pool.key := program ▸ made.1
    have apart (q : Pubkey) (pool : IsPool dep.progId d.c q) : q ≠ d.pool.key := fun eq => system (eq ▸ pool.1)
    have notChk : ¬Chk dep.progId d.committed d.pool.key := fun chk => pool_not_chk is chk
    have chkBack : ∀ k, Chk dep.progId d.committed k → Chk dep.progId d.c k ∧ chkAt d.committed k = chkAt d.c k :=
      fun k chk => still_chk (others k fun eq => notChk (eq ▸ chk)) chk
    have kept (q : Pubkey) (pool : IsPool dep.progId d.c q) :=
      (still_pool (others q (apart q pool))).2 pool (before.pool q pool).live
    have fresh : ∀ k, open_ dep.progId d.committed d.pool.key k = 0 := by
      intro k
      unfold open_
      split
      · rename_i counted
        obtain ⟨chk, matched, -⟩ := counted
        refine Classical.byContradiction fun score => ?_
        obtain ⟨was, equal⟩ := chkBack k chk
        rw [equal] at score
        obtain ⟨q, pool, old, -⟩ := before.backed k was score
        obtain ⟨pool', same, -⟩ := kept q pool
        have : q = d.pool.key := by
          refine one q _ pool' is ?_ ?_
          · rw [same, ← old.2.1, ← matched.2.1, equal]
          · rw [same, ← old.2.2, ← matched.2.2, equal]
        exact apart q pool this
      · rfl
    refine ⟨fun q pool' => ?_, fun k chk score => ?_⟩
    · by_cases eq : q = d.pool.key
      · subst eq
        have now : poolAt d.committed d.pool.key = d.pool.after := by
          unfold poolAt
          rw [show d.committed.acctOrEmpty d.pool.key = d.pool.new from (d.after_survivor ok survives).symm]
          rfl
        have zero : ∀ L : List Pubkey, (L.map (open_ dep.progId d.committed d.pool.key)).sum = 0 := by
          intro L
          induction L with
          | nil => rfl
          | cons x rest ih => rw [List.map_cons, List.sum_cons, fresh, ih]
        have total' : (poolAt d.committed d.pool.key).totalScore.toNat = 0 := by rw [now, total]; rfl
        have minted' : (poolAt d.committed d.pool.key).totalMinted.toNat = 0 := by rw [now, minted]; rfl
        refine ⟨made.2, fun L _ => ?_, fun L _ => ?_, fun _ => minted'⟩
        · rw [zero]
          exact Nat.zero_le _
        · rw [zero, total', minted']
          simp
      have old := (still_pool (others q eq)).1 pool'
      obtain ⟨-, same, live⟩ := kept q old
      exact keeps_pool_open (before.pool q old) same live
        (fun L _ => sum_le_sum L fun k _ => open_le_of same (chkBack k)) slot (opens q old)
    · obtain ⟨was, equal⟩ := chkBack k chk
      rw [equal] at score
      obtain ⟨q, pool, matched, cap⟩ := before.backed k was score
      obtain ⟨pool', same, -⟩ := kept q pool
      refine ⟨q, pool', ?_, same ▸ cap⟩
      unfold Matches at matched ⊢
      rw [equal, same]
      exact matched
  | submit d ok program others =>
    obtain ⟨-, -, -, -, -, -, matching, ready, -, capPositive, -, early, -⟩ := submit_onlyIf d ok
    obtain ⟨total, poolEq, poolData, chkMark, cfgEq, targetEq, -, -, lastEpoch, unclaimed, score, -, chkData, -⟩ :=
      submit_scores d ok
    obtain ⟨-, poolRecord, poolCfg, poolTarget⟩ := matching
    obtain ⟨chkRecord, wasCfg, wasTarget, -, later, sameEpoch, -⟩ := ready
    have was : Chk dep.progId d.c d.chk.key := program ▸ chkRecord.2
    have wasPool : IsPool dep.progId d.c d.pool.key := program ▸ poolRecord.2
    have written := rec_written ok chkRecord chkData chkMark
    have poolWritten := rec_written ok poolRecord poolData (submit_poolStays d ok)
    have is : Chk dep.progId d.committed d.chk.key := program ▸ written.1
    have isPool : IsPool dep.progId d.committed d.pool.key := program ▸ poolWritten.1
    have now : chkAt d.committed d.chk.key = d.chk.after := by
      unfold chkAt
      rw [now_data ok chkData]
      rfl
    have poolNow : poolAt d.committed d.pool.key = d.pool.after := by
      unfold poolAt
      rw [now_data ok poolData]
      rfl
    have chkWas : chkAt d.c d.chk.key = d.chk.before := rfl
    have poolWas : poolAt d.c d.pool.key = d.pool.before := rfl
    have cfgSame : (poolAt d.committed d.pool.key).cfg = (poolAt d.c d.pool.key).cfg := by
      rw [poolNow, poolWas, poolEq]
    have targetSame : (poolAt d.committed d.pool.key).target = (poolAt d.c d.pool.key).target := by
      rw [poolNow, poolWas, poolEq]
    have epochSame : (poolAt d.committed d.pool.key).epoch = (poolAt d.c d.pool.key).epoch := by
      rw [poolNow, poolWas, poolEq]
    have capSame : (poolAt d.committed d.pool.key).epochMintCap = (poolAt d.c d.pool.key).epochMintCap := by
      rw [poolNow, poolWas, poolEq]
    have mintedSame : (poolAt d.committed d.pool.key).totalMinted = (poolAt d.c d.pool.key).totalMinted := by
      rw [poolNow, poolWas, poolEq]
    have nothing : (poolAt d.c d.pool.key).totalMinted.toNat = 0 := by
      refine (before.pool _ wasPool).early ?_
      have schedule : configAt d.c (poolAt d.c d.pool.key).cfg = d.cfg.before := by
        rw [poolWas, poolCfg]
        rfl
      rw [schedule]
      exact early
    have totalNow : (poolAt d.committed d.pool.key).totalScore.toNat =
        (poolAt d.c d.pool.key).totalScore.toNat + d.added := by
      rw [poolNow, poolWas]
      exact total
    have newMatch : Matches d.committed d.pool.key d.chk.key := by
      unfold Matches
      rw [now, cfgSame, targetSame, epochSame, poolWas, cfgEq, targetEq, lastEpoch]
      exact ⟨poolCfg.symm, poolTarget.symm, rfl⟩
    have notPool : d.chk.key ≠ d.pool.key := fun eq => pool_not_chk wasPool (eq ▸ was)
    have chkBack : ∀ k, k ≠ d.chk.key → Chk dep.progId d.committed k →
        Chk dep.progId d.c k ∧ chkAt d.committed k = chkAt d.c k :=
      fun k ne chk => still_chk (others k ne fun eq => pool_not_chk isPool (eq ▸ chk)) chk
    have otherPool (q : Pubkey) (ne : q ≠ d.pool.key) (pool : IsPool dep.progId d.c q) :=
      (still_pool (others q (fun eq => pool_not_chk (eq ▸ pool) was) ne)).2 pool (before.pool q pool).live
    have oldPool (q : Pubkey) (ne : q ≠ d.pool.key) (pool : IsPool dep.progId d.committed q) :
        IsPool dep.progId d.c q :=
      (still_pool (others q (fun eq => pool_not_chk (eq ▸ pool) is) ne)).1 pool
    have gains : open_ dep.progId d.committed d.pool.key d.chk.key =
        open_ dep.progId d.c d.pool.key d.chk.key + d.added := by
      have new : open_ dep.progId d.committed d.pool.key d.chk.key =
          (if d.fresh then 0 else d.chk.before.epochScore.toNat) + d.added := by
        unfold open_
        rw [ite_eq_left ⟨is, newMatch, by rw [now]; exact unclaimed⟩, now]
        exact score
      have old : open_ dep.progId d.c d.pool.key d.chk.key =
          if d.fresh then 0 else d.chk.before.epochScore.toNat := by
        unfold open_
        by_cases fresh : d.fresh
        · rw [ite_eq_left fresh, ite_eq_right]
          rintro ⟨-, matched, -⟩
          have equal : d.chk.before.lastEpoch = d.pool.before.epoch := matched.2.2
          unfold Submit.fresh at fresh
          rw [equal] at fresh
          exact absurd (UInt64.lt_iff_toNat_lt.mp fresh) (Nat.lt_irrefl _)
        · have equal : d.chk.before.lastEpoch = d.pool.before.epoch := by
            refine UInt64.toNat_inj.mp (Nat.le_antisymm (UInt64.le_iff_toNat_le.mp later) ?_)
            exact Nat.le_of_not_lt fun h => fresh (UInt64.lt_iff_toNat_lt.mpr h)
          rw [ite_eq_right fresh, ite_eq_left, chkWas]
          refine ⟨was, ?_, chkWas ▸ (sameEpoch equal).1⟩
          unfold Matches
          rw [chkWas, poolWas, wasCfg, wasTarget, poolCfg, poolTarget]
          exact ⟨rfl, rfl, equal⟩
      rw [new, old]
    -- another pool loses at most what the checkpoint had there
    have elsewhere (q : Pubkey) (ne : q ≠ d.pool.key) (pool : IsPool dep.progId d.c q) (k : Pubkey) :
        open_ dep.progId d.committed q k ≤ open_ dep.progId d.c q k := by
      obtain ⟨pool', same, -⟩ := otherPool q ne pool
      by_cases eq : k = d.chk.key
      · subst eq
        refine Nat.le_trans (Nat.le_of_eq (ite_eq_right ?_)) (Nat.zero_le _)
        rintro ⟨-, matched, -⟩
        refine ne (one q _ pool' isPool ?_ ?_)
        · rw [← matched.2.1, ← newMatch.2.1]
        · rw [← matched.2.2, ← newMatch.2.2]
      by_cases chk : Chk dep.progId d.committed k
      · exact open_le_of same fun _ => chkBack k eq chk
      · exact Nat.le_trans (Nat.le_of_eq (ite_eq_right fun h => chk h.1)) (Nat.zero_le _)
    refine ⟨fun q pool' => ?_, fun k chk positive => ?_⟩
    · by_cases eq : q = d.pool.key
      · subst eq
        have others_open : ∀ k, k ≠ d.chk.key →
            open_ dep.progId d.committed d.pool.key k ≤ open_ dep.progId d.c d.pool.key k := by
          intro k ne
          by_cases chk : Chk dep.progId d.committed k
          · obtain ⟨old, equal⟩ := chkBack k ne chk
            unfold open_
            by_cases counted : Chk dep.progId d.committed k ∧ Matches d.committed d.pool.key k ∧
                (chkAt d.committed k).hasClaimed = 0
            · have matched : Matches d.c d.pool.key k := by
                have m := counted.2.1
                unfold Matches at m ⊢
                rwa [equal, cfgSame, targetSame, epochSame] at m
              rw [ite_eq_left counted,
                ite_eq_left (show _ ∧ _ ∧ _ from ⟨old, matched, equal ▸ counted.2.2⟩), equal]
              exact Nat.le_refl _
            · rw [ite_eq_right counted]
              exact Nat.zero_le _
          · exact Nat.le_trans (Nat.le_of_eq (ite_eq_right fun h => chk h.1)) (Nat.zero_le _)
        have scores : ∀ L : List Pubkey, L.Nodup → (L.map (open_ dep.progId d.committed d.pool.key)).sum ≤
            (poolAt d.committed d.pool.key).totalScore.toNat := by
          intro L nodup
          -- lower the others to what they were, then add at the checkpoint
          let f := fun k => if k = d.chk.key then open_ dep.progId d.committed d.pool.key k
            else open_ dep.progId d.c d.pool.key k
          refine Nat.le_trans (sum_le_sum (g := f) L fun k _ => ?_) ?_
          · change _ ≤ if k = d.chk.key then open_ dep.progId d.committed d.pool.key k
              else open_ dep.progId d.c d.pool.key k
            split
            · exact Nat.le_refl _
            · rename_i ne
              exact others_open k ne
          refine sum_update (f := open_ dep.progId d.c d.pool.key) (x := d.chk.key) (fun k ne => ite_eq_right ne)
            (before.pool _ wasPool).scores ?_ L nodup
          rw [ite_eq_left (rfl : d.chk.key = d.chk.key), gains, totalNow]
          omega
        refine ⟨poolWritten.2, scores, fun L nodup => ?_, fun _ => by rw [mintedSame]; exact nothing⟩
        rw [mintedSame, nothing, Nat.zero_mul, Nat.add_zero]
        exact Nat.mul_le_mul_right _ (scores L nodup)
      have old := oldPool q eq pool'
      obtain ⟨-, same, live⟩ := otherPool q eq old
      exact keeps_pool_open (before.pool q old) same live
        (fun L _ => sum_le_sum L fun k _ => elsewhere q eq old k) slot (opens q old)
    · by_cases eq : k = d.chk.key
      · subst eq
        refine ⟨d.pool.key, isPool, newMatch, ?_⟩
        rw [capSame]
        exact capPositive
      obtain ⟨old, equal⟩ := chkBack k eq chk
      rw [equal] at positive
      obtain ⟨q, pool, matched, cap⟩ := before.backed k old positive
      by_cases at_ : q = d.pool.key
      · subst at_
        refine ⟨d.pool.key, isPool, ?_, capSame ▸ cap⟩
        unfold Matches at matched ⊢
        rw [equal, cfgSame, targetSame, epochSame]
        exact matched
      obtain ⟨pool', same, -⟩ := otherPool q at_ pool
      refine ⟨q, pool', ?_, same ▸ cap⟩
      unfold Matches at matched ⊢
      rw [equal, same]
      exact matched
  | claim d ok program others =>
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, poolRecord, chkRecord, poolCfg, chkCfg, sameTarget, -, lastEpoch,
        unclaimed, -, opened⟩,
      -, -, -, -, -⟩ := claim_onlyIf d ok
    obtain ⟨after, chkData, minted, poolEq, poolData, -⟩ := claim_effect d ok
    have was : Chk dep.progId d.c d.chk.key := program ▸ chkRecord.2
    have wasPool : IsPool dep.progId d.c d.pool.key := program ▸ poolRecord.2
    have written := rec_written ok chkRecord chkData (claim_chkMark d ok)
    have poolWritten := rec_written ok poolRecord poolData (claim_poolStays d ok)
    have is : Chk dep.progId d.committed d.chk.key := program ▸ written.1
    have isPool : IsPool dep.progId d.committed d.pool.key := program ▸ poolWritten.1
    have now : chkAt d.committed d.chk.key = d.chk.after := by
      unfold chkAt
      rw [now_data ok chkData]
      rfl
    have poolNow : poolAt d.committed d.pool.key = d.pool.after := by
      unfold poolAt
      rw [now_data ok poolData]
      rfl
    have chkWas : chkAt d.c d.chk.key = d.chk.before := rfl
    have poolWas : poolAt d.c d.pool.key = d.pool.before := rfl
    have cfgSame : (poolAt d.committed d.pool.key).cfg = (poolAt d.c d.pool.key).cfg := by
      rw [poolNow, poolWas, poolEq]
    have targetSame : (poolAt d.committed d.pool.key).target = (poolAt d.c d.pool.key).target := by
      rw [poolNow, poolWas, poolEq]
    have epochSame : (poolAt d.committed d.pool.key).epoch = (poolAt d.c d.pool.key).epoch := by
      rw [poolNow, poolWas, poolEq]
    have capSame : (poolAt d.committed d.pool.key).epochMintCap = (poolAt d.c d.pool.key).epochMintCap := by
      rw [poolNow, poolWas, poolEq]
    have totalSame : (poolAt d.committed d.pool.key).totalScore = (poolAt d.c d.pool.key).totalScore := by
      rw [poolNow, poolWas, poolEq]
    have mintedNow : (poolAt d.committed d.pool.key).totalMinted.toNat =
        (poolAt d.c d.pool.key).totalMinted.toNat + d.payout := by
      rw [poolNow, poolWas]
      exact minted
    have gone : open_ dep.progId d.committed d.pool.key d.chk.key = 0 := by
      refine ite_eq_right ?_
      rintro ⟨-, -, claimed⟩
      rw [now, after] at claimed
      exact absurd claimed (show (1 : UInt8) ≠ 0 by decide)
    have had : open_ dep.progId d.c d.pool.key d.chk.key = d.chk.before.epochScore.toNat := by
      refine ite_eq_left ⟨was, ?_, chkWas ▸ unclaimed⟩
      unfold Matches
      rw [chkWas, poolWas, chkCfg, poolCfg, sameTarget]
      exact ⟨rfl, rfl, lastEpoch⟩
    have notPool : d.chk.key ≠ d.pool.key := fun eq => pool_not_chk wasPool (eq ▸ was)
    have chkBack : ∀ k, k ≠ d.chk.key → Chk dep.progId d.committed k →
        Chk dep.progId d.c k ∧ chkAt d.committed k = chkAt d.c k :=
      fun k ne chk => still_chk (others k ne fun eq => pool_not_chk isPool (eq ▸ chk)) chk
    have otherPool (q : Pubkey) (ne : q ≠ d.pool.key) (pool : IsPool dep.progId d.c q) :=
      (still_pool (others q (fun eq => pool_not_chk (eq ▸ pool) was) ne)).2 pool (before.pool q pool).live
    have oldPool (q : Pubkey) (ne : q ≠ d.pool.key) (pool : IsPool dep.progId d.committed q) :
        IsPool dep.progId d.c q :=
      (still_pool (others q (fun eq => pool_not_chk (eq ▸ pool) is) ne)).1 pool
    have less (q : Pubkey) (same : (poolAt d.committed q).cfg = (poolAt d.c q).cfg ∧
        (poolAt d.committed q).target = (poolAt d.c q).target ∧ (poolAt d.committed q).epoch = (poolAt d.c q).epoch)
        (k : Pubkey) (ne : k ≠ d.chk.key) : open_ dep.progId d.committed q k ≤ open_ dep.progId d.c q k := by
      by_cases chk : Chk dep.progId d.committed k
      · obtain ⟨old, equal⟩ := chkBack k ne chk
        unfold open_
        by_cases counted : Chk dep.progId d.committed k ∧ Matches d.committed q k ∧
            (chkAt d.committed k).hasClaimed = 0
        · have matched : Matches d.c q k := by
            have m := counted.2.1
            unfold Matches at m ⊢
            rwa [equal, same.1, same.2.1, same.2.2] at m
          rw [ite_eq_left counted, ite_eq_left (show _ ∧ _ ∧ _ from ⟨old, matched, equal ▸ counted.2.2⟩), equal]
          exact Nat.le_refl _
        · rw [ite_eq_right counted]
          exact Nat.zero_le _
      · exact Nat.le_trans (Nat.le_of_eq (ite_eq_right fun h => chk h.1)) (Nat.zero_le _)
    -- the claimed score leaves the sum of its pool
    have taken : ∀ L : List Pubkey, L.Nodup → (L.map (open_ dep.progId d.committed d.pool.key)).sum +
        d.chk.before.epochScore.toNat ≤ (((d.chk.key :: L.erase d.chk.key).map
          (open_ dep.progId d.c d.pool.key)).sum) := by
      intro L nodup
      have split : (L.map (open_ dep.progId d.committed d.pool.key)).sum =
          ((L.erase d.chk.key).map (open_ dep.progId d.committed d.pool.key)).sum := by
        by_cases here : d.chk.key ∈ L
        · have := ((List.perm_cons_erase here).map (open_ dep.progId d.committed d.pool.key)).sum_nat
          rw [this, List.map_cons, List.sum_cons, gone, Nat.zero_add]
        · rw [List.erase_of_not_mem here]
      rw [split, List.map_cons, List.sum_cons, had, Nat.add_comm]
      refine Nat.add_le_add_left (sum_le_sum _ fun k member => ?_) _
      exact less _ ⟨cfgSame, targetSame, epochSame⟩ k ((List.Nodup.mem_erase_iff nodup).mp member).1
    have wide : ∀ L : List Pubkey, L.Nodup → (d.chk.key :: L.erase d.chk.key).Nodup := fun L nodup =>
      List.nodup_cons.mpr ⟨fun h => ((List.Nodup.mem_erase_iff nodup).mp h).1 rfl, nodup.erase _⟩
    have share : d.payout * (poolAt d.c d.pool.key).totalScore.toNat ≤
        d.chk.before.epochScore.toNat * (poolAt d.c d.pool.key).epochMintCap.toNat := Nat.div_mul_le_self _ _
    refine ⟨fun q pool' => ?_, fun k chk positive => ?_⟩
    · by_cases eq : q = d.pool.key
      · subst eq
        have old := before.pool _ wasPool
        refine ⟨poolWritten.2, fun L nodup => ?_, fun L nodup => ?_, fun early => ?_⟩
        · rw [totalSame]
          have := old.scores _ (wide L nodup)
          have := taken L nodup
          omega
        · rw [totalSame, capSame, mintedNow, Nat.add_mul]
          have bound := old.left _ (wide L nodup)
          have most := Nat.mul_le_mul_right (poolAt d.c d.pool.key).epochMintCap.toNat (taken L nodup)
          rw [Nat.add_mul] at most
          omega
        · have schedule : configAt d.c (poolAt d.c d.pool.key).cfg = d.cfg.before := by
            rw [poolWas, poolCfg]
            rfl
          rw [cfgSame, epochSame, opens _ wasPool, schedule] at early
          have slotSame : d.committed.slot = d.c.slot := committed_slot d
          rw [slotSame] at early
          exact absurd opened (Nat.not_le_of_lt early)
      have old := oldPool q eq pool'
      obtain ⟨-, same, live⟩ := otherPool q eq old
      refine keeps_pool_open (before.pool q old) same live (fun L _ => sum_le_sum L fun k _ => ?_) slot (opens q old)
      by_cases at_ : k = d.chk.key
      · subst at_
        refine Nat.le_trans (Nat.le_of_eq (ite_eq_right ?_)) (Nat.zero_le _)
        rintro ⟨-, -, claimed⟩
        rw [now, after] at claimed
        exact absurd claimed (show (1 : UInt8) ≠ 0 by decide)
      exact less q (by rw [same]; exact ⟨rfl, rfl, rfl⟩) k at_
    · have found : ∃ q, IsPool dep.progId d.c q ∧ Matches d.c q k ∧ 0 < (poolAt d.c q).epochMintCap.toNat ∧
          (chkAt d.committed k).cfg = (chkAt d.c k).cfg ∧ (chkAt d.committed k).target = (chkAt d.c k).target ∧
          (chkAt d.committed k).lastEpoch = (chkAt d.c k).lastEpoch := by
        by_cases at_ : k = d.chk.key
        · subst at_
          rw [now, after] at positive
          obtain ⟨q, pool, matched, cap⟩ := before.backed _ was positive
          refine ⟨q, pool, matched, cap, ?_, ?_, ?_⟩ <;> rw [now, after, chkWas]
        · obtain ⟨old, equal⟩ := chkBack k at_ chk
          rw [equal] at positive ⊢
          obtain ⟨q, pool, matched, cap⟩ := before.backed _ old positive
          exact ⟨q, pool, matched, cap, rfl, rfl, rfl⟩
      obtain ⟨q, pool, matched, cap, sameC, sameT, sameE⟩ := found
      have kept : ∃ _ : IsPool dep.progId d.committed q, (poolAt d.committed q).cfg = (poolAt d.c q).cfg ∧
          (poolAt d.committed q).target = (poolAt d.c q).target ∧
          (poolAt d.committed q).epoch = (poolAt d.c q).epoch ∧
          (poolAt d.committed q).epochMintCap = (poolAt d.c q).epochMintCap := by
        by_cases at_ : q = d.pool.key
        · subst at_
          exact ⟨isPool, cfgSame, targetSame, epochSame, capSame⟩
        · obtain ⟨pool', same, -⟩ := otherPool q at_ pool
          exact ⟨pool', by rw [same], by rw [same], by rw [same], by rw [same]⟩
      obtain ⟨pool', c1, t1, e1, m1⟩ := kept
      refine ⟨q, pool', ?_, m1 ▸ cap⟩
      unfold Matches at matched ⊢
      rw [sameC, sameT, sameE, c1, t1, e1]
      exact matched

theorem short_of_reached (dep : Deployment) (c : Chain) (reached : Reached entry dep c) : Short dep.progId c := by
  obtain ⟨same, notSystem, c₀, history, fresh, path⟩ := reached
  have start : Reached entry dep c₀ := ⟨same, notSystem, c₀, [], fresh, .nil c₀⟩
  have nothing : Short dep.progId c₀ :=
    ⟨fun q pool => absurd pool.1 (fresh.unowned q), fun k chk => absurd chk.1 (fresh.unowned k)⟩
  have carry {a b es} (path : HistoryPath (EntryStep dep) a es b) :
      Reached entry dep a → Short dep.progId a → Short dep.progId b := by
    have one_ : ∀ {x y : Chain} {fs : List TxEntry}, Reached entry dep x → HistoryPath (EntryStep dep) x fs y →
        Step dep.progId x y → Short dep.progId x → Short dep.progId y := by
      intro x y fs reached path step inv
      have next := reached_after reached path
      refine short_step notSystem step (path_slot path) (fun q pool => ?_) (onePool_of_reached dep y next) inv
      have config := ((epochInv_of_reached dep x reached).pool q pool).config
      have record : IsRecord (x.acctOrEmpty (poolAt x q).cfg) dep.progId IncentiveConfig.size CONFIG :=
        ⟨(epochInv_of_reached dep x reached).alive _ (.inl (.inl config)), config⟩
      exact claimOpen_same (scheduleFixed dep x y _ _ reached path record).2 _
    induction path with
    | nil => exact fun _ inv => inv
    | @entry a b _ e _ step _ ih =>
      intro reached inv
      have path : HistoryPath (EntryStep dep) a [e] b := .entry step (.nil _)
      refine ih (reached_after reached path) (one_ reached path ?_ inv)
      cases e with
      | ours ms sg ix calls => exact ours_step dep same notSystem a b step
      | other p => exact .quiet fun k => (other_still dep notSystem a b p step k).1
    | @reap a _ _ _ ih =>
      intro reached inv
      have path : HistoryPath (EntryStep dep) a [] (reapZeroLamportAccounts a) := .reap (.nil _)
      exact ih (reached_after reached path)
        (one_ reached path (.quiet fun k => reap_still dep notSystem a k) inv)
    | @time a b _ _ slot accts _ ih =>
      intro reached inv
      have path : HistoryPath (EntryStep dep) a [] b := .time slot accts (.nil _)
      have equal : ∀ k, b.acctOrEmpty k = a.acctOrEmpty k := fun k => by simp only [Chain.acctOrEmpty, accts]
      exact ih (reached_after reached path) (one_ reached path (.quiet fun k => still_same (equal k)) inv)
  exact carry path start nothing

theorem poolWithinCap : PoolWithinCap := by
  intro dep c k reached pool
  exact ((epochInv_of_reached dep c reached).pool k pool.2).paid

theorem claimNeverShort : ClaimNeverShort := by
  intro dep c q k reached poolRecord chkRecord p record cfg target epoch unclaimed
  have inv := short_of_reached dep c reached
  have pool : IsPool dep.progId c q := poolRecord.2
  have chk : Chk dep.progId c k := chkRecord.2
  have matched : Matches c q k := ⟨cfg, target, epoch⟩
  have mine : open_ dep.progId c q k = (chkAt c k).epochScore.toNat := ite_eq_left ⟨chk, matched, unclaimed⟩
  have one : ([k] : List Pubkey).Nodup := by simp
  have within := (inv.pool _ pool).scores _ one
  have left := (inv.pool _ pool).left _ one
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, mine] at within left
  change (poolAt c q).totalMinted.toNat +
      (chkAt c k).epochScore.toNat * (poolAt c q).epochMintCap.toNat / (poolAt c q).totalScore.toNat ≤
      (poolAt c q).epochMintCap.toNat ∧ (0 < (chkAt c k).epochScore.toNat → 0 < (poolAt c q).totalScore.toNat ∧
      0 < (poolAt c q).epochMintCap.toNat ∧
      (poolAt c q).epochMintCap.toNat ≤ (configAt c (poolAt c q).cfg).terminalEpochMint.toNat)
  have paid := ((epochInv_of_reached dep c reached).pool q pool).paid
  refine ⟨?_, fun score => ?_⟩
  · by_cases score : 0 < (chkAt c k).epochScore.toNat
    · have total : 0 < (poolAt c q).totalScore.toNat := Nat.lt_of_lt_of_le score within
      refine Nat.le_of_mul_le_mul_right ?_ total
      have share := Nat.div_mul_le_self ((chkAt c k).epochScore.toNat * (poolAt c q).epochMintCap.toNat)
        (poolAt c q).totalScore.toNat
      rw [Nat.add_mul, Nat.mul_comm (poolAt c q).epochMintCap.toNat]
      omega
    · have zero : (chkAt c k).epochScore.toNat = 0 := by omega
      rw [zero, Nat.zero_mul, Nat.zero_div, Nat.add_zero]
      exact paid
  have total : 0 < (poolAt c q).totalScore.toNat := Nat.lt_of_lt_of_le score within
  have positive : 0 < (poolAt c q).epochMintCap.toNat := by
    obtain ⟨other, is, found, cap⟩ := inv.backed _ chk (by omega)
    have same : other = q := by
      refine onePool_of_reached dep c reached other _ is pool ?_ ?_
      · rw [← found.2.1, ← matched.2.1]
      · rw [← found.2.2, ← matched.2.2]
    exact same ▸ cap
  refine ⟨total, positive, ?_⟩
  have within' := (epochInv_of_reached dep c reached).within (poolAt c q).cfg (poolAt c q).epoch [q] (by simp)
    (fun x member => by
      rw [List.mem_singleton] at member
      subst member
      exact ⟨pool, rfl, rfl⟩)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at within'
  exact Nat.le_trans within' (Nat.min_le_left _ _)

theorem unclaimedScoresFit : UnclaimedScoresFit := by
  intro dep c q chks reached poolRecord nodup p listed scores
  have pool : IsPool dep.progId c q := poolRecord.2
  have open_of : chks.map (open_ dep.progId c q) = chks.map fun k => (checkpointAt c k).epochScore.toNat :=
    List.map_congr_left fun k member => by
      obtain ⟨record, cfg, target, epoch, unclaimed⟩ := listed k member
      exact ite_eq_left ⟨record.2, ⟨cfg, target, epoch⟩, unclaimed⟩
  have inv := (short_of_reached dep c reached).pool q pool
  have within := inv.scores chks nodup
  have left := inv.left chks nodup
  rw [open_of] at within left
  exact ⟨within, Nat.add_comm (p.totalMinted.toNat * p.totalScore.toNat) _ ▸ left⟩

theorem poolNotEarly : PoolNotEarly := by
  intro dep c q reached poolRecord
  have pool : IsPool dep.progId c q := poolRecord.2
  have fine := (epochInv_of_reached dep c reached).pool q pool
  exact ⟨fine.born, fine.past,
    ((short_of_reached dep c reached).pool q pool).early⟩

#print axioms poolWithinCap
#print axioms claimNeverShort
#print axioms unclaimedScoresFit
#print axioms poolNotEarly

end Percolator.Incentives
