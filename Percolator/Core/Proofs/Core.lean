import Percolator.Core.Audit.Core
/-!
# Percolator.Core.Proofs.Core

Kernel-pure proofs of all 4 Core C0 promises and 4 concrete non-vacuity witnesses
(`audit_complete : Percolator.Core.Audit.AllPromises`).
-/
namespace Percolator.Core.Proofs

open Percolator.AuditSvm
open Percolator.Core.Impl
open Percolator.Core.Audit

/-! ### 1. ByteArray Lemmas -/

private theorem bt_set (d : ByteArray) (i j : Nat) (v : UInt8) :
    bt (d.set! i v) j = if i = j ∧ i < d.size then v.toNat else bt d j := by
  unfold bt
  show ((d.data.setIfInBounds i v).getD j 0).toNat = _
  have hs : d.size = d.data.size := rfl
  rw [hs, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, Array.getD_eq_getD_getElem?]
  by_cases h : i = j
  · subst h
    by_cases h2 : i < d.data.size
    · have h3 : i < d.size := h2
      simp [h3]
    · have h3 : ¬ i < d.size := h2
      simp [h3]
  · simp [h]

private theorem size_wr : ∀ (w : Nat) (d : ByteArray) (o v : Nat), (wr d o w v).size = d.size
  | 0, _, _, _ => rfl
  | w + 1, d, o, v => by
    simp only [wr]
    rw [size_wr w]
    exact ByteArray.size_set! _ _ _

private theorem rd_lt : ∀ (w : Nat) (d : ByteArray) (o : Nat), rd d o w < 256 ^ w
  | 0, _, _ => by simp [rd]
  | w + 1, d, o => by
    have h1 : bt d o < 256 := (d.data.getD o 0).toNat_lt
    have h2 := rd_lt w d (o + 1)
    simp only [rd, Nat.pow_succ]
    omega

private theorem bt_wr_out : ∀ (w : Nat) (d : ByteArray) (o v j : Nat),
    (j < o ∨ o + w ≤ j) → bt (wr d o w v) j = bt d j
  | 0, _, _, _, _, _ => rfl
  | w + 1, d, o, v, j, h => by
    simp only [wr]
    rw [bt_wr_out w _ (o + 1) _ j (by omega), bt_set]
    have hne : ¬ (o = j ∧ o < d.size) := fun ⟨e, _⟩ => by omega
    simp [hne]

private theorem rd_congr : ∀ (w : Nat) (d d' : ByteArray) (o : Nat),
    (∀ j, o ≤ j → j < o + w → bt d j = bt d' j) → rd d o w = rd d' o w
  | 0, _, _, _, _ => rfl
  | w + 1, d, d', o, h => by
    simp only [rd]
    rw [h o (by omega) (by omega), rd_congr w d d' (o + 1) fun j a b => h j (by omega) (by omega)]

private theorem rd_wr_disj (d : ByteArray) (o w v o' w' : Nat) (h : o + w ≤ o' ∨ o' + w' ≤ o) :
    rd (wr d o w v) o' w' = rd d o' w' :=
  rd_congr w' _ _ o' fun j a b => bt_wr_out w d o v j (by omega)

private theorem rd_wr_same : ∀ (w : Nat) (d : ByteArray) (o v : Nat),
    o + w ≤ d.size → rd (wr d o w v) o w = v % 256 ^ w
  | 0, _, _, v, _ => by simp [rd, Nat.mod_one]
  | w + 1, d, o, v, h => by
    simp only [wr, rd]
    have hsz : o + 1 + w ≤ (d.set! o (.ofNat v)).size := by
      rw [ByteArray.size_set!]
      omega
    rw [bt_wr_out w _ (o + 1) _ o (by omega), bt_set, rd_wr_same w _ (o + 1) _ hsz]
    simp only [show o < d.size by omega, and_self, ite_true, UInt8.toNat_ofNat', Nat.reducePow]
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ w) 256, Nat.mod_mul]

private theorem rd_zero {d : ByteArray} (h : ∀ j, bt d j = 0) : ∀ w o, rd d o w = 0
  | 0, _ => rfl
  | w + 1, o => by simp only [rd, h, rd_zero h w]

/-! ### 2. Generic Handler, Effect & Arithmetic Lemmas -/

private def Ok (ix : Ix) (db : Db) (cs : List (C × Nat)) : Prop :=
  ∀ c ∈ cs, evalC ix db c.1 = true

private theorem firstFail_none {ix db} : ∀ {cs}, firstFail ix db cs = none → Ok ix db cs
  | [], _ => by simp [Ok]
  | (_, _) :: _, h => by
    unfold firstFail at h
    split at h
    · intro x hx
      cases hx with
      | head => assumption
      | tail _ hx => exact firstFail_none h x hx
    · cases h

private theorem own_keep {q db post} (h : OwnRule q db post) {p : Key} (hq : q ≠ p)
    {k : Key} (hk : (db k).owner = p) : (post k).owner = p ∧ (post k).data = (db k).data := by
  have h1 := (h k).1 (hk ▸ Ne.symm hq)
  exact ⟨h1.1.trans hk, h1.2⟩

private theorem own_newly {q db post} (h : OwnRule q db post) {p : Key} {k : Key}
    (hk : (post k).owner = p) (hn : (db k).owner ≠ p) : ∀ j, bt (post k).data j = 0 :=
  (h k).2 (hk ▸ Ne.symm hn)

private structure Post (p : Key) (d1 post : Db) : Prop where
  keep : ∀ k, (d1 k).owner = p → (post k).owner = p ∧ (post k).data = (d1 k).data
  newly : ∀ k, (post k).owner = p → (d1 k).owner ≠ p → ∀ j, bt (post k).data j = 0

private theorem post_of_run {Wd : World} {h : H} {ix : Ix} {db post : Db} (r : run Wd h ix db = .ok post) :
    Ok ix db h.checks ∧ Post ix.prog (applyE ix db h.effs db) post ∧
      (h.cpi = none → post = applyE ix db h.effs db) := by
  unfold run at r
  split at r
  · cases r
  · next hf =>
    refine ⟨firstFail_none hf, ?_, fun hn => ?_⟩
    · split at r
      · injection r with hEq
        subst hEq
        exact ⟨fun _ hk => ⟨hk, rfl⟩, fun _ a b => absurd a b⟩
      · split at r
        · split at r
          · cases r
          · next hne =>
            have hr := (Wd _).2 _ _ _ r
            exact ⟨fun _ hk => own_keep hr hne hk, fun _ a b => own_newly hr a b⟩
        · injection r with hEq
          subst hEq
          exact ⟨fun _ hk => ⟨hk, rfl⟩, fun _ a b => absurd a b⟩
    · rw [hn] at r
      injection r with hEq
      exact hEq.symm

private def eIdx : E → Nat | .put i _ _ _ => i

private theorem ap1_same (ix : Ix) (db0 : Db) (i o w : Nat) (v : V) (db : Db) :
    ap1 ix db0 (.put i o w v) db (ix.key i) =
      { db (ix.key i) with data := wr (db (ix.key i)).data o w (eval ix db0 v) } := by
  simp only [ap1, upd, ite_true]

private theorem ap1_other (ix : Ix) (db0 : Db) (i o w : Nat) (v : V) (db : Db) (k : Key) (h : ix.key i ≠ k) :
    ap1 ix db0 (.put i o w v) db k = db k := by
  simp only [ap1, upd, Ne.symm h, ite_false]

private theorem ap1_owner (ix : Ix) (db0 : Db) (e : E) (db : Db) (k : Key) :
    (ap1 ix db0 e db k).owner = (db k).owner := by
  cases e with
  | put i o w v =>
    simp only [ap1, upd]
    split
    · next h =>
      subst h
      rfl
    · rfl

private theorem applyE_owner (ix : Ix) (db0 : Db) : ∀ es db k, (applyE ix db0 es db k).owner = (db k).owner
  | [], _, _ => rfl
  | e :: es, db, k => (applyE_owner ix db0 es _ k).trans (ap1_owner ix db0 e db k)

private theorem applyE_frame (ix : Ix) (db0 : Db) : ∀ es db k,
    (∀ e ∈ es, ix.key (eIdx e) ≠ k) → applyE ix db0 es db k = db k
  | [], _, _, _ => rfl
  | .put i o w v :: es, db, k, h =>
    (applyE_frame ix db0 es _ k fun e' he => h e' (List.mem_cons_of_mem _ he)).trans
      (ap1_other ix db0 i o w v db k (h _ List.mem_cons_self))

private theorem untouched {p : Key} {ix : Ix} {db d1 post : Db} {es : List E} {S : List Nat}
    (hd : d1 = applyE ix db es db) (P : Post p d1 post) (hS : ∀ e ∈ es, eIdx e ∈ S)
    {k : Key} (ho : (db k).owner = p) (hk : ∀ i ∈ S, ix.key i ≠ k) :
    (post k).owner = p ∧ (post k).data = (db k).data := by
  have e : d1 k = db k := hd ▸ applyE_frame ix db es db k fun e' he => hk _ (hS e' he)
  have hp := P.keep k (e ▸ ho)
  rw [e] at hp
  exact hp

private theorem books_of {p : Key} {ix : Ix} {db d1 post : Db} {es : List E} {S : List Nat}
    (hd : d1 = applyE ix db es db) (P : Post p d1 post) (hS : ∀ e ∈ es, eIdx e ∈ S) (B : Books p db)
    (h0 : isDexA p (post (ix.key 0)) →
      u64At (post (ix.key 0)) 96 + u64At (post (ix.key 0)) 104 ≤ u64At (post (ix.key 0)) 88)
    (hmag : ∀ i ∈ S, ix.key i ≠ ix.key 0 → rd (post (ix.key i)).data 0 4 ≠ DEX_MAGIC) : Books p post := by
  intro d hD
  by_cases e : d = ix.key 0
  · subst e
    exact h0 hD
  · by_cases o : (db d).owner = p
    · by_cases h : ∃ i ∈ S, ix.key i = d
      · obtain ⟨i, hi, rfl⟩ := h
        exact absurd hD.2.2 (hmag i hi e)
      · obtain ⟨-, hdat⟩ := untouched hd P hS o fun i hi eq => h ⟨i, hi, eq⟩
        have hb := B d ⟨o, hdat ▸ hD.2.1, hdat ▸ hD.2.2⟩
        simpa only [u64At, hdat] using hb
    · have hm := hD.2.2
      have hne : (d1 d).owner ≠ p := by
        rw [hd, applyE_owner]
        exact o
      rw [rd_zero (P.newly d hD.1 hne)] at hm
      simp [DEX_MAGIC] at hm

private theorem nodup_ne {ix : Ix} {db : Db} {n : Nat} (h : evalC ix db (.nodup n) = true)
    {i j : Nat} (hi : i < n) (hj : j < n) (hij : i ≠ j) : ix.key i ≠ ix.key j := by
  simp only [evalC, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  exact (h i hi j hj).resolve_left hij

private theorem keyAt_eq {a : Acct} {o : Nat} {k : Key} (h : rd a.data o 32 = k.toNat) : keyAt a o = k := by
  simp only [keyAt, keyOf, h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem signs_of {ix : Ix} {i : Nat} (hs : ix.signer.getD i false = true) (hi : i < ix.keys.size) :
    ix.signs (ix.key i) := by
  refine ⟨i, by simp [Ix.key, Array.getD, hi], ?_⟩
  simp only [Array.getD] at hs
  split at hs
  · next h =>
    simp only [Array.getElem?_eq_getElem h, Option.some.injEq]
    exact hs
  · cases hs

private theorem mod_small {a : Nat} (h : a < W64) : a % W64 = a := Nat.mod_eq_of_lt h
private theorem rd8 (d : ByteArray) (o : Nat) : rd d o 8 < W64 := rd_lt 8 d o

private theorem ev_add {ix : Ix} {db : Db} {a b : V} (h : eval ix db a + eval ix db b < W64) :
    eval ix db (.add a b) = eval ix db a + eval ix db b := by
  simp only [eval]
  exact mod_small h

private theorem ev_sub {ix : Ix} {db : Db} {a b : V}
    (hb : eval ix db b ≤ eval ix db a) (ha : eval ix db a < W64) :
    eval ix db (.sub a b) = eval ix db a - eval ix db b := by
  simp only [eval]
  rw [show eval ix db a + (W64 - eval ix db b) = (eval ix db a - eval ix db b) + W64 by omega,
    Nat.add_mod_right, mod_small (by omega)]

private theorem ev_md {ix : Ix} {db : Db} {a b c : V}
    (h : mulDiv (eval ix db a) (eval ix db b) (eval ix db c) < W64) :
    eval ix db (.mulDiv a b c) = eval ix db a * eval ix db b / eval ix db c := by
  simp only [eval]
  exact mod_small h

private theorem ev_mdc {ix : Ix} {db : Db} {a b c : V} (h : evalC ix db (.mdcFits a b c) = true) :
    eval ix db (.mulDivC a b c) = mulDivC (eval ix db a) (eval ix db b) (eval ix db c) := by
  simp only [evalC, decide_eq_true_eq] at h
  simp only [eval]
  exact mod_small h

private theorem core_run {W : World} {ix : Ix} {db post : Db} (r : coreModel W ix db = .ok post) :
    (opOf ix = 1 ∧ run W depositOp ix db = .ok post) ∨
    (opOf ix = 4 ∧ run W oracleOp ix db = .ok post) ∨
    (opOf ix = 7 ∧ run W withdrawOp ix db = .ok post) := by
  unfold coreModel at r
  split at r
  · cases r
  · simp only [opOf]
    split at r
    · exact .inl ⟨by assumption, r⟩
    · exact .inr (.inl ⟨by assumption, r⟩)
    · exact .inr (.inr ⟨by assumption, r⟩)
    · cases r

/-! ### 3. Op 1 (`DepositCollateral`) & Op 4 (`UpdateOracle`) -/

private theorem deposit_prom {W : World} {ix : Ix} {db post : Db} (r : run W depositOp ix db = .ok post) :
    (Books ix.prog db → Books ix.prog post) ∧
    (u64At (post (ix.key 0)) 88 + u64At (db (ix.key 0)) 96 + u64At (db (ix.key 0)) 104 =
      u64At (db (ix.key 0)) 88 + u64At (post (ix.key 0)) 96 + u64At (post (ix.key 0)) 104) := by
  obtain ⟨ok, P, -⟩ := post_of_run r
  have g := fun {c : C} {e : Nat} (m : (c, e) ∈ depositOp.checks) => ok (c, e) m
  have k01 := nodup_ne (g (c := .nodup 7) (e := E_ALIAS) (by simp [depositOp]))
    (i := 0) (j := 1) (by decide) (by decide) (by decide)
  have ho0 := g (c := owned 0) (e := E_OWNER) (by simp [depositOp, checkDexAcc])
  have hl0 := g (c := .eq (V.dlen 0) (V.lit DEX_SIZE)) (e := E_ACCDATA) (by simp [depositOp, checkDexAcc])
  have hm0 := g (c := magic 0 DEX_MAGIC) (e := E_MAGIC) (by simp [depositOp, checkDexAcc])
  have ho1 := g (c := owned 1) (e := E_OWNER) (by simp [depositOp, checkPflAcc])
  have hm1 := g (c := magic 1 PORTFOLIO_MAGIC) (e := E_MAGIC) (by simp [depositOp, checkPflAcc])
  have h88 : eval ix db (u64 0 88) + eval ix db Dep.amt < W64 :=
    of_decide_eq_true (g (c := .noCarry (u64 0 88) Dep.amt) (e := E_OVERFLOW) (by simp [depositOp]))
  have h96 : eval ix db (u64 0 96) + eval ix db Dep.amt < W64 :=
    of_decide_eq_true (g (c := .noCarry (u64 0 96) Dep.amt) (e := E_OVERFLOW) (by simp [depositOp]))
  simp only [owned, magic, evalC, eval, beq_iff_eq, BitVec.toNat_inj] at ho0 hl0 hm0 ho1 hm1
  have hS : ∀ e ∈ depositOp.effs, eIdx e ∈ [0, 1] := by simp [depositOp, eIdx]
  have A0 := P.keep (ix.key 0) ((applyE_owner ix db depositOp.effs db (ix.key 0)).trans ho0)
  have A1 := P.keep (ix.key 1) ((applyE_owner ix db depositOp.effs db (ix.key 1)).trans ho1)
  have e0 : (post (ix.key 0)).data = wr (wr (db (ix.key 0)).data 88 8 (eval ix db (.add (u64 0 88) Dep.amt)))
      96 8 (eval ix db (.add (u64 0 96) Dep.amt)) := by
    rw [A0.2]
    simp only [depositOp, applyE, ap1_other _ _ _ _ _ _ _ _ k01.symm, ap1_same]
  have e1 : (post (ix.key 1)).data = wr (db (ix.key 1)).data 88 8 (eval ix db (.add (u64 1 88) Dep.amt)) := by
    rw [A1.2]
    simp only [depositOp, applyE, ap1_other _ _ _ _ _ _ _ _ k01, ap1_same]
  have hs0 : (db (ix.key 0)).data.size = 136 := hl0
  have d88 : u64At (post (ix.key 0)) 88 = u64At (db (ix.key 0)) 88 + rd ix.data 1 8 := by
    rw [u64At, e0, rd_wr_disj _ _ _ _ _ _ (.inr (by omega)), rd_wr_same _ _ _ _ (by omega), ev_add h88]
    exact mod_small h88
  have d96 : u64At (post (ix.key 0)) 96 = u64At (db (ix.key 0)) 96 + rd ix.data 1 8 := by
    have hsz : 96 + 8 ≤ (wr (db (ix.key 0)).data 88 8 (eval ix db (.add (u64 0 88) Dep.amt))).size := by
      rw [size_wr]
      omega
    rw [u64At, e0, rd_wr_same _ _ _ _ hsz, ev_add h96]
    exact mod_small h96
  have d104 : u64At (post (ix.key 0)) 104 = u64At (db (ix.key 0)) 104 := by
    rw [u64At, e0, rd_wr_disj _ _ _ _ _ _ (.inl (by omega)), rd_wr_disj _ _ _ _ _ _ (.inl (by omega))]
    rfl
  refine ⟨fun B => ?_, ?_⟩
  · refine books_of rfl P hS B (fun _ => ?_) fun i hi hne => ?_
    · have hb := B _ ⟨ho0, hl0, hm0⟩
      rw [d88, d96, d104]
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact absurd rfl hne
      · rw [e1, rd_wr_disj _ _ _ _ _ _ (.inr (by omega)), hm1]
        decide
  · rw [d88, d96, d104]
    omega

private theorem oracle_prom {W : World} {ix : Ix} {db post : Db} (r : run W oracleOp ix db = .ok post) :
    (Books ix.prog db → Books ix.prog post) ∧
    (let m := db (ix.key 0)
     let m' := post (ix.key 0)
     ix.signs (keyAt m 48) ∧ u64At m 88 < u64At m' 88 ∧
     (markOf m ≠ 0 →
       markOf m' * BPS_DEN ≤ markOf m * (BPS_DEN + u64At m 160) ∧
       markOf m * (BPS_DEN - u64At m 160) ≤ markOf m' * BPS_DEN)) := by
  obtain ⟨ok, P, hcpi⟩ := post_of_run r
  have hp : post = applyE ix db oracleOp.effs db := hcpi rfl
  have g := fun {c : C} {e : Nat} (m : (c, e) ∈ oracleOp.checks) => ok (c, e) m
  have hsz : 2 ≤ ix.keys.size := of_decide_eq_true (g (c := .nAccsGe 2) (e := E_KEYS) (by simp [oracleOp]))
  have hs : ix.signer.getD 1 false = true := g (c := .signer 1) (e := E_SIG) (by simp [oracleOp])
  have hl0 := g (c := .eq (V.dlen 0) (V.lit MARKET_SIZE)) (e := E_ACCDATA) (by simp [oracleOp, checkMktAcc])
  have hm0 := g (c := magic 0 MARKET_MAGIC) (e := E_MAGIC) (by simp [oracleOp, checkMktAcc])
  have hau := g (c := hasKey 0 48 1) (e := E_AUTH) (by simp [oracleOp])
  have hslB : ix.slot ≤ W64 - 1 :=
    of_decide_eq_true (g (c := .le .slot (.lit (W64 - 1))) (e := E_PARAMS) (by simp [oracleOp]))
  have hsl : u64At (db (ix.key 0)) 88 < ix.slot :=
    Nat.lt_of_not_le (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _)
      (g (c := lt Orc.lastSlot .slot) (e := E_SAMESLOT) (by simp [oracleOp]))))
  have hpxB : eval ix db Orc.px ≤ MAX_PRICE :=
    of_decide_eq_true (g (c := .le Orc.px (.lit MAX_PRICE)) (e := E_PARAMS) (by simp [oracleOp]))
  have hmmB : u64At (db (ix.key 0)) 160 ≤ BPS_DEN :=
    of_decide_eq_true (g (c := .le Orc.maxMove (.lit BPS_DEN)) (e := E_PARAMS) (by simp [oracleOp]))
  have hmf1 : mulDiv (eval ix db Orc.px) (eval ix db (.lit BPS_DEN)) (eval ix db (.lit 1)) < W64 :=
    of_decide_eq_true (g (c := mulFits Orc.px (.lit BPS_DEN)) (e := E_OVERFLOW) (by simp [oracleOp]))
  have hmf2 : mulDiv (eval ix db Orc.mark) (eval ix db (.add (.lit BPS_DEN) Orc.maxMove))
      (eval ix db (.lit 1)) < W64 :=
    of_decide_eq_true
      (g (c := mulFits Orc.mark (.add (.lit BPS_DEN) Orc.maxMove)) (e := E_OVERFLOW) (by simp [oracleOp]))
  have hclU := g (c := wh (ne Orc.mark (.lit 0)) (.le (mul Orc.px (.lit BPS_DEN))
    (mul Orc.mark (.add (.lit BPS_DEN) Orc.maxMove)))) (e := E_CLAMP) (by simp [oracleOp])
  have hclL := g (c := wh (ne Orc.mark (.lit 0)) (.le (mul Orc.mark (.sub (.lit BPS_DEN) Orc.maxMove))
    (mul Orc.px (.lit BPS_DEN)))) (e := E_CLAMP) (by simp [oracleOp])
  simp only [magic, hasKey, evalC, eval, beq_iff_eq] at hl0 hm0 hau
  have hS : ∀ e ∈ oracleOp.effs, eIdx e ∈ [0] := by simp [oracleOp, eIdx]
  have e0 : (post (ix.key 0)).data = wr (wr (db (ix.key 0)).data 80 8 (eval ix db Orc.px)) 88 8 ix.slot := by
    rw [hp]
    simp only [oracleOp, applyE, ap1_same, eval]
  have hs0 : (db (ix.key 0)).data.size = 464 := hl0
  have r80 : markOf (post (ix.key 0)) = eval ix db Orc.px := by
    rw [markOf, u64At, e0, rd_wr_disj _ _ _ _ _ _ (.inr (by omega)), rd_wr_same _ _ _ _ (by omega)]
    exact mod_small (Nat.lt_of_le_of_lt hpxB (by decide))
  have r88 : u64At (post (ix.key 0)) 88 = ix.slot := by
    have hsz : 88 + 8 ≤ (wr (db (ix.key 0)).data 80 8 (eval ix db Orc.px)).size := by
      rw [size_wr]
      omega
    rw [u64At, e0, rd_wr_same _ _ _ _ hsz]
    have hlt : ix.slot < W64 := by
      dsimp only [W64] at hslB ⊢
      omega
    exact mod_small hlt
  have r0 : rd (post (ix.key 0)).data 0 4 = MARKET_MAGIC := by
    rw [e0, rd_wr_disj _ _ _ _ _ _ (.inr (by omega)), rd_wr_disj _ _ _ _ _ _ (.inr (by omega)), hm0]
  refine ⟨fun B => ?_, ?_, ?_, fun hnz => ?_⟩
  · refine books_of rfl P hS B (fun hD => ?_) fun i hi hne => ?_
    · have hm := hD.2.2
      rw [r0] at hm
      simp [MARKET_MAGIC, DEX_MAGIC] at hm
    · simp only [List.mem_singleton] at hi
      subst hi
      exact absurd rfl hne
  · rw [keyAt_eq hau]
    exact signs_of hs (by omega)
  · rw [r88]
    exact hsl
  · have hneT : evalC ix db (ne Orc.mark (.lit 0)) = true := by
      simp only [ne, evalC, eval, Orc.mark, u64, Bool.not_eq_true', beq_eq_false_iff_ne]
      exact hnz
    have hU : eval ix db (mul Orc.px (.lit BPS_DEN)) ≤
        eval ix db (mul Orc.mark (.add (.lit BPS_DEN) Orc.maxMove)) := by
      simp only [wh, evalC, hneT, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hclU
      exact hclU
    have hL : eval ix db (mul Orc.mark (.sub (.lit BPS_DEN) Orc.maxMove)) ≤
        eval ix db (mul Orc.px (.lit BPS_DEN)) := by
      simp only [wh, evalC, hneT, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hclL
      exact hclL
    have hadd : eval ix db (.add (.lit BPS_DEN) Orc.maxMove) = BPS_DEN + u64At (db (ix.key 0)) 160 :=
      ev_add (Nat.lt_of_le_of_lt (Nat.add_le_add_left hmmB BPS_DEN) (by decide))
    have hsub : eval ix db (.sub (.lit BPS_DEN) Orc.maxMove) = BPS_DEN - u64At (db (ix.key 0)) 160 := by
      have hbd : BPS_DEN < W64 := by decide
      exact ev_sub hmmB hbd
    have hm1 : eval ix db (mul Orc.px (.lit BPS_DEN)) = eval ix db Orc.px * BPS_DEN := by
      unfold mul
      rw [ev_md hmf1]
      exact Nat.div_one _
    have hm2 : eval ix db (mul Orc.mark (.add (.lit BPS_DEN) Orc.maxMove)) =
        markOf (db (ix.key 0)) * (BPS_DEN + u64At (db (ix.key 0)) 160) := by
      unfold mul
      rw [ev_md hmf2, hadd]
      exact Nat.div_one _
    have hmf3 : mulDiv (eval ix db Orc.mark) (eval ix db (.sub (.lit BPS_DEN) Orc.maxMove))
        (eval ix db (.lit 1)) < W64 := by
      rw [hadd] at hmf2
      rw [hsub]
      simp only [mulDiv, eval, Nat.div_one] at hmf2 ⊢
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hmf2
    have hm3 : eval ix db (mul Orc.mark (.sub (.lit BPS_DEN) Orc.maxMove)) =
        markOf (db (ix.key 0)) * (BPS_DEN - u64At (db (ix.key 0)) 160) := by
      unfold mul
      rw [ev_md hmf3, hsub]
      exact Nat.div_one _
    rw [r80]
    rw [hm1, hm2] at hU
    rw [hm1, hm3] at hL
    exact ⟨hU, hL⟩

/-! ### 4. Op 7 (`WithdrawCollateral` — Faithful 8-Leg Margin & Books) -/

private theorem eff_dec {ix : Ix} {db : Db} {j : Nat} (h : evalC ix db (Wd.effOk j) = true) :
    eval ix db (Wd.eff j) = effN (eval ix db (Wd.rawB j)) (eval ix db (Wd.oi j)) (eval ix db (Wd.raw j)) := by
  simp only [Wd.effOk, evalC, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  unfold Wd.eff effN
  conv =>
    lhs
    unfold eval
  simp only [evalC, beq_iff_eq]
  by_cases r0 : eval ix db (Wd.raw j) = eval ix db (V.lit 0)
  · simp only [r0, ite_true]
    rfl
  · have r0' : ¬ eval ix db (Wd.raw j) = 0 := r0
    simp only [r0, r0', ite_false]
    conv =>
      lhs
      unfold eval
    simp only [evalC, decide_eq_true_eq]
    split
    · rfl
    · next hl => exact ev_mdc (by simpa [evalC, hl, r0] using h)

private theorem mreq_dec {ix : Ix} {db : Db} {j : Nat} {bps : V}
    (h : evalC ix db (Wd.mreqOk j bps) = true) :
    eval ix db (Wd.mreq j bps) = mreqN (eval ix db (Wd.eff j)) (eval ix db (Wd.mf j 80)) (eval ix db bps) := by
  unfold Wd.mreq mreqN
  conv =>
    lhs
    unfold eval
  simp only [evalC, beq_iff_eq]
  by_cases e0 : eval ix db (Wd.eff j) = eval ix db (V.lit 0)
  · simp only [e0, ite_true]
    rfl
  · have e0' : ¬ eval ix db (Wd.eff j) = 0 := e0
    simp only [e0, e0', ite_false]
    simp only [Wd.mreqOk, evalC, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    have h' := h.resolve_left e0
    rw [ev_mdc h'.2, ev_mdc h'.1]
    rfl

private theorem dust_dec {ix : Ix} {db : Db} {j : Nat} :
    eval ix db (Wd.dust j) = dustN (eval ix db (Wd.eff j)) (eval ix db (Wd.oi j)) (eval ix db (Wd.raw j)) := by
  unfold Wd.dust dustN
  conv =>
    lhs
    unfold eval
  simp only [evalC, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  have e1 : eval ix db (Wd.eff j) < W64 := by
    unfold Wd.eff
    simp only [eval]
    split
    · decide
    · split
      · exact rd8 _ _
      · exact Nat.mod_lt _ (by decide)
  split
  · next hc =>
    have hc' : eval ix db (Wd.raw j) = 0 ∨ eval ix db (Wd.raw j) ≤ eval ix db (Wd.oi j) ∨
        eval ix db (Wd.eff j) = 0 := by simpa [eval] using hc
    simp only [hc', ite_true]
    rfl
  · next hc =>
    have hc' : ¬ (eval ix db (Wd.raw j) = 0 ∨ eval ix db (Wd.raw j) ≤ eval ix db (Wd.oi j) ∨
        eval ix db (Wd.eff j) = 0) := by simpa [eval] using hc
    simp only [hc', ite_false]
    have h1le : eval ix db (V.lit 1) ≤ eval ix db (Wd.eff j) := by
      change 1 ≤ _
      omega
    have hs : eval ix db (.sub (Wd.eff j) (V.lit 1)) = eval ix db (Wd.eff j) - 1 := ev_sub h1le e1
    have hmd : mulDiv (eval ix db (.sub (Wd.eff j) (V.lit 1))) (eval ix db (V.lit 1))
        (eval ix db (V.lit 2000000)) < W64 := by
      rw [hs]
      simp only [mulDiv, eval, Nat.mul_one]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) e1)
    have hm : eval ix db (.mulDiv (.sub (Wd.eff j) (V.lit 1)) (V.lit 1) (V.lit 2000000)) =
        (eval ix db (Wd.eff j) - 1) / 2000000 := by
      rw [ev_md hmd, hs]
      simp only [eval, Nat.mul_one]
    have hadd : eval ix db (.mulDiv (.sub (Wd.eff j) (V.lit 1)) (V.lit 1) (V.lit 2000000)) +
        eval ix db (V.lit 1) < W64 := by
      rw [hm]
      change (eval ix db (Wd.eff j) - 1) / 2000000 + 1 < W64
      have hdiv : (eval ix db (Wd.eff j) - 1) / 2000000 ≤ eval ix db (Wd.eff j) - 1 := Nat.div_le_self _ _
      omega
    rw [ev_add hadd, hm]
    rfl

private theorem marg_dec {ix : Ix} {db : Db} {j : Nat} {bps : V}
    (h : evalC ix db (Wd.margOk j bps) = true) :
    eval ix db (Wd.marg j bps) =
      margN (eval ix db (Wd.eff j)) (eval ix db (Wd.oi j)) (eval ix db (Wd.raw j))
        (eval ix db (Wd.mf j 80)) (eval ix db bps) (eval ix db (Wd.mf j 296)) := by
  unfold Wd.marg margN
  conv =>
    lhs
    unfold eval
  simp only [evalC, beq_iff_eq]
  by_cases e0 : eval ix db (Wd.eff j) = eval ix db (V.lit 0)
  · simp only [e0, ite_true]
    rfl
  · have e0' : ¬ eval ix db (Wd.eff j) = 0 := e0
    simp only [e0, e0', ite_false]
    simp only [Wd.margOk, evalC, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    have h' := h.resolve_left e0
    have nc : eval ix db (Wd.mreq j bps) + eval ix db (Wd.dust j) < W64 := by simpa [evalC] using h'.2
    have hq := mreq_dec (j := j) (bps := bps) (by simpa [evalC] using h'.1)
    conv =>
      lhs
      unfold eval
    simp only [lt, evalC, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le]
    rw [ev_add nc, hq, dust_dec]

private theorem expM_dec {ix : Ix} {db : Db} {j : Nat} {bps : V}
    (h : evalC ix db (Wd.expMOk j bps) = true) :
    eval ix db (Wd.expM j bps) =
      expMN (eval ix db (Wd.rawB j)) (eval ix db (Wd.oi j)) (eval ix db (Wd.raw j))
        (eval ix db (Wd.mf j 80)) (eval ix db bps) (eval ix db (Wd.mf j 296)) := by
  simp only [Wd.expMOk, evalC, Bool.and_eq_true] at h
  unfold Wd.expM expMN
  conv =>
    lhs
    unfold eval
  simp only [lt, evalC, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le]
  rw [marg_dec h.2, eff_dec h.1]
  simp only [show eval ix db (V.lit 0) = 0 from rfl]

private theorem leg_im {ix : Ix} {db : Db} {j : Nat} (hl : legLive (db (ix.key 1)) j)
    (hok : evalC ix db (wh (Wd.live j) (Wd.expMOk j (Wd.mf j 128))) = true)
    (heq : evalC ix db (wh (Wd.live j) (.eq (Wd.lf j 80 8) (Wd.expM j (Wd.mf j 128)))) = true) :
    u64At (db (ix.key 1)) (Audit.legB j + 80) = legReq db (db (ix.key 1)) j 128 := by
  have lv : evalC ix db (Wd.live j) = true := by
    simp only [Wd.live, ne, Wd.lf, evalC, eval, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
    exact hl
  have wh_of : ∀ {c : C}, evalC ix db (wh (Wd.live j) c) = true → evalC ix db c = true := fun {c} h => by
    rw [show evalC ix db (wh (Wd.live j) c) = (!evalC ix db (Wd.live j) || evalC ix db c) from rfl,
      lv, Bool.not_true, Bool.false_or] at h
    exact h
  have heq' : eval ix db (Wd.lf j 80 8) = eval ix db (Wd.expM j (Wd.mf j 128)) := by
    have h1 := wh_of heq
    simp only [evalC, beq_iff_eq] at h1
    exact h1
  rw [expM_dec (wh_of hok)] at heq'
  have side : ∀ a b : Nat, eval ix db (.ite (Wd.isL j) (Wd.mf j a) (Wd.mf j b)) =
      rd (legMkt db (db (ix.key 1)) j).data
        (if rd (db (ix.key 1)).data (Audit.legB j + 1) 1 = 1 then a else b) 8 := by
    intro a b
    show (if evalC ix db (Wd.isL j) = true then eval ix db (Wd.mf j a) else eval ix db (Wd.mf j b)) = _
    have ev : evalC ix db (Wd.isL j) = (rd (db (ix.key 1)).data (Audit.legB j + 1) 1 == 1) := rfl
    by_cases h : rd (db (ix.key 1)).data (Audit.legB j + 1) 1 = 1
    · simp only [ev, h, beq_self_eq_true, ite_true]
      rfl
    · simp only [ev, h, beq_iff_eq, ite_false]
      rfl
  have e1 : eval ix db (Wd.lf j 80 8) = u64At (db (ix.key 1)) (Audit.legB j + 80) := rfl
  have e2 : eval ix db (Wd.rawB j) = u64At (db (ix.key 1)) (Audit.legB j + 48) := rfl
  have e3 : ∀ o, eval ix db (Wd.mf j o) = u64At (legMkt db (db (ix.key 1)) j) o := fun _ => rfl
  rw [Wd.oi, Wd.raw, side, side, e1, e2, e3, e3, e3] at heq'
  rw [heq']
  rfl

private theorem legC_mem {j : Nat} (hj : j < 8) {ce : C × Nat} (h : ce ∈ Wd.legC j) :
    ce ∈ withdrawOp.checks := by
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold withdrawOp
    simp only [List.mem_append, h, true_or, or_true]

private theorem withdraw_prom {W : World} {ix : Ix} {db post : Db} (r : run W withdrawOp ix db = .ok post) :
    (Books ix.prog db → Books ix.prog post) ∧
    (u64At (post (ix.key 0)) 88 + u64At (db (ix.key 0)) 96 + u64At (db (ix.key 0)) 104 =
      u64At (db (ix.key 0)) 88 + u64At (post (ix.key 0)) 96 + u64At (post (ix.key 0)) 104) ∧
    (HeaderLedger (db (ix.key 1)) →
      imReq post (post (ix.key 1)) ≤ capOf (post (ix.key 1)) + u64At (post (ix.key 1)) 16) := by
  obtain ⟨ok, P, -⟩ := post_of_run r
  have g := fun {c : C} {e : Nat} (m : (c, e) ∈ withdrawOp.checks) => ok (c, e) m
  have k01 := nodup_ne (g (c := .nodup 7) (e := E_ALIAS) (by simp [withdrawOp]))
    (i := 0) (j := 1) (by decide) (by decide) (by decide)
  have ho0 := g (c := owned 0) (e := E_OWNER) (by simp [withdrawOp, checkDexAcc])
  have hl0 := g (c := .eq (V.dlen 0) (V.lit DEX_SIZE)) (e := E_ACCDATA) (by simp [withdrawOp, checkDexAcc])
  have hm0 := g (c := magic 0 DEX_MAGIC) (e := E_MAGIC) (by simp [withdrawOp, checkDexAcc])
  have ho1 := g (c := owned 1) (e := E_OWNER) (by simp [withdrawOp, checkPflAcc])
  have hl1 := g (c := .eq (V.dlen 1) (V.lit PORTFOLIO_SIZE)) (e := E_ACCDATA) (by simp [withdrawOp, checkPflAcc])
  have hm1 := g (c := magic 1 PORTFOLIO_MAGIC) (e := E_MAGIC) (by simp [withdrawOp, checkPflAcc])
  have ha1 : eval ix db Wd.amt ≤ eval ix db Wd.cap :=
    of_decide_eq_true (g (c := .le Wd.amt Wd.cap) (e := E_FUNDS) (by simp [withdrawOp]))
  have hnc : eval ix db (.sub Wd.cap Wd.amt) + eval ix db Wd.locked < W64 :=
    of_decide_eq_true (g (c := .noCarry (.sub Wd.cap Wd.amt) Wd.locked) (e := E_OVERFLOW) (by simp [withdrawOp]))
  have him : eval ix db (u64 1 104) ≤ eval ix db (.add (.sub Wd.cap Wd.amt) Wd.locked) :=
    of_decide_eq_true (g (c := .le (u64 1 104) (.add (.sub Wd.cap Wd.amt) Wd.locked))
      (e := E_MARGIN) (by simp [withdrawOp]))
  have ha2 : eval ix db Wd.amt ≤ eval ix db (u64 0 96) :=
    of_decide_eq_true (g (c := .le Wd.amt (u64 0 96)) (e := E_OVERFLOW) (by simp [withdrawOp]))
  have ha3 : eval ix db Wd.amt ≤ eval ix db (u64 0 88) :=
    of_decide_eq_true (g (c := .le Wd.amt (u64 0 88)) (e := E_OVERFLOW) (by simp [withdrawOp]))
  simp only [owned, magic, evalC, eval, beq_iff_eq, BitVec.toNat_inj] at ho0 hl0 hm0 ho1 hl1 hm1
  rw [ev_add hnc, ev_sub ha1 (rd8 _ _)] at him
  have hS : ∀ e ∈ withdrawOp.effs, eIdx e ∈ [0, 1] := by simp [withdrawOp, eIdx]
  have A0 := P.keep (ix.key 0) ((applyE_owner ix db withdrawOp.effs db (ix.key 0)).trans ho0)
  have A1 := P.keep (ix.key 1) ((applyE_owner ix db withdrawOp.effs db (ix.key 1)).trans ho1)
  have e0 : (post (ix.key 0)).data = wr (wr (db (ix.key 0)).data 96 8 (eval ix db (.sub (u64 0 96) Wd.amt)))
      88 8 (eval ix db (.sub (u64 0 88) Wd.amt)) := by
    rw [A0.2]
    simp only [withdrawOp, applyE, ap1_other _ _ _ _ _ _ _ _ k01.symm, ap1_same]
  have e1 : (post (ix.key 1)).data = wr (db (ix.key 1)).data 88 8 (eval ix db (.sub Wd.cap Wd.amt)) := by
    rw [A1.2]
    simp only [withdrawOp, applyE, ap1_other _ _ _ _ _ _ _ _ k01, ap1_same]
  have hs0 : (db (ix.key 0)).data.size = 136 := hl0
  have hs1 : (db (ix.key 1)).data.size = 976 := hl1
  have d96 : u64At (post (ix.key 0)) 96 = u64At (db (ix.key 0)) 96 - rd ix.data 1 8 := by
    rw [u64At, e0, rd_wr_disj _ _ _ _ _ _ (.inl (by omega)), rd_wr_same _ _ _ _ (by omega), ev_sub ha2 (rd8 _ _)]
    exact mod_small (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (rd8 _ _))
  have d88 : u64At (post (ix.key 0)) 88 = u64At (db (ix.key 0)) 88 - rd ix.data 1 8 := by
    have hsz : 88 + 8 ≤ (wr (db (ix.key 0)).data 96 8 (eval ix db (.sub (u64 0 96) Wd.amt))).size := by
      rw [size_wr]
      omega
    rw [u64At, e0, rd_wr_same _ _ _ _ hsz, ev_sub ha3 (rd8 _ _)]
    exact mod_small (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (rd8 _ _))
  have d104 : u64At (post (ix.key 0)) 104 = u64At (db (ix.key 0)) 104 := by
    rw [u64At, e0, rd_wr_disj _ _ _ _ _ _ (.inl (by omega)), rd_wr_disj _ _ _ _ _ _ (.inl (by omega))]
    rfl
  have hb2 : rd ix.data 1 8 ≤ u64At (db (ix.key 0)) 96 := ha2
  have hb3 : rd ix.data 1 8 ≤ u64At (db (ix.key 0)) 88 := ha3
  refine ⟨fun B => ?_, ?_, fun HL => ?_⟩
  · refine books_of rfl P hS B (fun _ => ?_) fun i hi hne => ?_
    · have hb := B _ ⟨ho0, hl0, hm0⟩
      rw [d96, d88, d104]
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact absurd rfl hne
      · rw [e1, rd_wr_disj _ _ _ _ _ _ (.inr (by omega)), hm1]
        decide
  · rw [d96, d88, d104]
    omega
  · have r88 : capOf (post (ix.key 1)) = u64At (db (ix.key 1)) 88 - rd ix.data 1 8 := by
      rw [capOf, u64At, e1, rd_wr_same _ _ _ _ (by omega), ev_sub ha1 (rd8 _ _)]
      exact mod_small (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (rd8 _ _))
    have rl : ∀ o w, 96 ≤ o → rd (post (ix.key 1)).data o w = rd (db (ix.key 1)).data o w := fun o w ho => by
      rw [e1, rd_wr_disj _ _ _ _ _ _ (.inl (by omega))]
    have r16 : u64At (post (ix.key 1)) 16 = u64At (db (ix.key 1)) 16 := by
      rw [u64At, e1, rd_wr_disj _ _ _ _ _ _ (.inr (by omega))]
      rfl
    have per : ∀ j < 8,
        (if legLive (post (ix.key 1)) j then legReq post (post (ix.key 1)) j 128 else 0) =
        (if legLive (db (ix.key 1)) j then u64At (db (ix.key 1)) (Audit.legB j + 80) else 0) := by
      intro j hj
      have lb : ∀ o w, rd (post (ix.key 1)).data (Audit.legB j + o) w =
          rd (db (ix.key 1)).data (Audit.legB j + o) w := fun o w => by
        have h96 : 96 ≤ Audit.legB j + o := by
          unfold Audit.legB
          omega
        exact rl _ _ h96
      have lv : legLive (post (ix.key 1)) j ↔ legLive (db (ix.key 1)) j := by
        have l0 := lb 0 1
        simp only [Nat.add_zero] at l0
        simp only [legLive, l0, lb 1 1]
      by_cases hlv : legLive (db (ix.key 1)) j
      · have hlv' : legLive (post (ix.key 1)) j := lv.2 hlv
        simp only [eq_true hlv', eq_true hlv, ite_true]
        have gm := fun {c : C} {e : Nat} (m : (c, e) ∈ Wd.legC j) => g (legC_mem hj m)
        have hok := gm (c := wh (Wd.live j) (Wd.expMOk j (Wd.mf j 128))) (e := E_OVERFLOW) (by simp [Wd.legC])
        have heq := gm (c := wh (Wd.live j) (.eq (Wd.lf j 80 8) (Wd.expM j (Wd.mf j 128))))
          (e := E_STALELEG) (by simp [Wd.legC])
        have hko := gm (c := wh (Wd.live j) (.eq (.kowner (Wd.mk j)) V.prog)) (e := E_OWNER) (by simp [Wd.legC])
        have hkl := gm (c := wh (Wd.live j) (.eq (.klen (Wd.mk j)) (V.lit MARKET_SIZE)))
          (e := E_ACCDATA) (by simp [Wd.legC])
        have lvb : evalC ix db (Wd.live j) = true := by
          simp only [Wd.live, ne, Wd.lf, evalC, eval, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
          exact hlv
        have whb : ∀ {c : C}, evalC ix db (wh (Wd.live j) c) = true → evalC ix db c = true := fun {c} h => by
          rw [show evalC ix db (wh (Wd.live j) c) = (!evalC ix db (Wd.live j) || evalC ix db c) from rfl,
            lvb, Bool.not_true, Bool.false_or] at h
          exact h
        have hko' : (db (keyOf (rd (db (ix.key 1)).data (Audit.legB j + 16) 32))).owner = ix.prog := by
          have h1 := whb hko
          simp only [evalC, eval, beq_iff_eq, BitVec.toNat_inj] at h1
          exact h1
        have hkl' : (db (keyOf (rd (db (ix.key 1)).data (Audit.legB j + 16) 32))).data.size = MARKET_SIZE := by
          have h1 := whb hkl
          simp only [evalC, eval, beq_iff_eq] at h1
          exact h1
        have mk01 : ∀ i ∈ [0, 1], ix.key i ≠ keyOf (rd (db (ix.key 1)).data (Audit.legB j + 16) 32) := by
          intro i hi e
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · rw [← e] at hkl'
            simp [MARKET_SIZE] at hkl'
            omega
          · rw [← e] at hkl'
            simp [MARKET_SIZE] at hkl'
            omega
        have um := untouched rfl P hS hko' mk01
        rw [leg_im hlv hok heq]
        simp only [legReq, legMkt, lb 16 32, lb 48 8, lb 1 1, u64At, markOf, um.2]
      · have hnlv' : ¬ legLive (post (ix.key 1)) j := fun h => hlv (lv.1 h)
        simp only [eq_false hnlv', eq_false hlv, ite_false]
    have hmap : ((List.range 8).map fun j =>
          if legLive (post (ix.key 1)) j then legReq post (post (ix.key 1)) j 128 else 0) =
        ((List.range 8).map fun j =>
          if legLive (db (ix.key 1)) j then u64At (db (ix.key 1)) (Audit.legB j + 80) else 0) :=
      List.map_congr_left fun j hj => per j (List.mem_range.1 hj)
    have hsum : imReq post (post (ix.key 1)) =
        sum8 fun j => if legLive (db (ix.key 1)) j then u64At (db (ix.key 1)) (Audit.legB j + 80) else 0 :=
      congrArg List.sum hmap
    rw [hsum, r88, r16]
    simp only [u64At, eval, Wd.cap, Wd.locked, u64, Wd.amt] at HL him ⊢
    unfold HeaderLedger at HL
    simp only [u64At] at HL
    omega

/-! ### 5. Master Universal Promises -/

theorem books_trace (W : World) (p : Key) : BooksTrace W p := by
  intro db post hB hR
  induction hR with
  | refl => exact hB
  | own ix _ hp hrun ih =>
    subst hp
    rcases core_run hrun with ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩
    · exact (deposit_prom hr).1 ih
    · exact (oracle_prom hr).1 ih
    · exact (withdraw_prom hr).1 ih
  | @other mid _ q ix _ hne hrun ih =>
    intro d hD
    have hr := (W q).2 _ _ _ hrun
    by_cases ho : (mid d).owner = p
    · obtain ⟨-, hdat⟩ := own_keep hr hne ho
      have hb := ih d ⟨ho, hdat ▸ hD.2.1, hdat ▸ hD.2.2⟩
      simpa only [u64At, hdat] using hb
    · have hm := hD.2.2
      rw [rd_zero (own_newly hr hD.1 ho)] at hm
      simp [DEX_MAGIC] at hm

theorem books_exact (W : World) (p : Key) : BooksExact W p := by
  intro ix db post ⟨hp, hrun⟩ hne4
  subst hp
  rcases core_run hrun with ⟨-, hr⟩ | ⟨h4, _⟩ | ⟨-, hr⟩
  · exact (deposit_prom hr).2
  · exact absurd h4 hne4
  · exact (withdraw_prom hr).2.1

theorem withdraw_safe7 (W : World) (p : Key) : WithdrawSafe7 W p := by
  intro ix db post ⟨hp, hrun⟩ h7 hHL
  subst hp
  rcases core_run hrun with ⟨h1, _⟩ | ⟨h4, _⟩ | ⟨-, hr⟩
  · omega
  · omega
  · exact (withdraw_prom hr).2.2 hHL

theorem oracle_ok (W : World) (p : Key) : OracleOk W p := by
  intro ix db post ⟨hp, hrun⟩ h4
  subst hp
  rcases core_run hrun with ⟨h1, _⟩ | ⟨-, hr⟩ | ⟨h7, _⟩
  · omega
  · exact (oracle_prom hr).2
  · omega

/-! ### 6. Concrete Non-Vacuity Witnesses (Pure Kernel Reduction) -/

private def noopW : World :=
  fun _ => ⟨fun _ db => .ok db, by
    intro _ db post h
    injection h with hEq
    subst hEq
    intro k
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun hne => False.elim (hne rfl)⟩⟩

private theorem run_noopW {h : H} {ix : Ix} {db : Db} (hf : firstFail ix db h.checks = none)
    (ht : ∀ g t accs n ds, h.cpi = some (g, t, accs, n, ds) → ix.key t ≠ ix.prog) :
    run noopW h ix db = .ok (applyE ix db h.effs db) := by
  unfold run
  rw [hf]
  simp only
  split
  · rfl
  · next g t accs n ds hc =>
    split
    · simp only [ht g t accs n ds hc, ite_false]
      rfl
    · rfl

private def wProg : Key := keyOf 10
private def wDexK : Key := keyOf 11
private def wPflK : Key := keyOf 12
private def wOwnK : Key := keyOf 13
private def wUTokK : Key := keyOf 14
private def wMintK : Key := keyOf 15
private def wVaultK : Key := keyOf 16
private def wTokK : Key := keyOf TOKEN_PROG
private def wMktK : Key := keyOf 17
private def wOrcK : Key := keyOf 18

private def wDexA : Acct :=
  { owner := wProg, lamports := 0
    data := bytesOf DEX_SIZE
      [ (0, 4, DEX_MAGIC), (6, 1, 6), (8, 32, wMintK.toNat), (40, 32, wVaultK.toNat)
      , (88, 8, 1000000), (96, 8, 800000), (104, 8, 200000) ] }

private def wMktA : Acct :=
  { owner := wProg, lamports := 0
    data := bytesOf MARKET_SIZE
      [ (0, 4, MARKET_MAGIC), (4, 1, 0), (16, 32, wDexK.toNat), (48, 32, wOrcK.toNat)
      , (80, 8, 1000000), (88, 8, 90), (128, 8, 1000), (136, 8, 500)
      , (160, 8, 500), (208, 8, 1000000), (224, 8, 1000000), (256, 8, 5000), (296, 8, 1) ] }

private def wPflA : Acct :=
  { owner := wProg, lamports := 0
    data := bytesOf PORTFOLIO_SIZE
      [ (0, 4, PORTFOLIO_MAGIC), (16, 8, 50000), (24, 32, wDexK.toNat)
      , (56, 32, wOwnK.toNat), (88, 8, 200000), (104, 8, 100000)
      , (144, 1, 1), (145, 1, 1), (146, 1, 0), (147, 1, 0)
      , (160, 32, wMktK.toNat), (192, 8, 1000000), (200, 8, 5000)
      , (216, 8, 50000), (224, 8, 100000), (232, 8, 100), (240, 8, 50000) ] }

private def wTokA : Acct := { owner := wTokK, lamports := 0, data := ByteArray.empty }
private def wEmpA : Acct := { owner := 0, lamports := 0, data := ByteArray.empty }

private def wDb : Db := fun k =>
  if k = wDexK then wDexA else if k = wMktK then wMktA else if k = wPflK then wPflA
  else if k = wMintK then wTokA else if k = wVaultK then wTokA else wEmpA

private def wDepIx : Ix :=
  { prog := wProg, keys := #[wDexK, wPflK, wOwnK, wUTokK, wMintK, wVaultK, wTokK]
    signer := #[false, false, true, false, false, false, false]
    writable := #[true, true, false, true, false, true, false]
    data := bytesOf 9 [(0, 1, 1), (1, 8, 50000)], slot := 100 }

private def wOrcIx : Ix :=
  { prog := wProg, keys := #[wMktK, wOrcK], signer := #[false, true], writable := #[true, false]
    data := bytesOf 18 [(0, 1, 4), (1, 8, 1020000)], slot := 100 }

private def wWdIx : Ix :=
  { prog := wProg, keys := #[wDexK, wPflK, wOwnK, wUTokK, wMintK, wVaultK, wTokK, wMktK]
    signer := #[false, false, true, false, false, false, false, false]
    writable := #[true, true, false, true, false, true, false, false]
    data := bytesOf 9 [(0, 1, 7), (1, 8, 10000)], slot := 100 }

private theorem c_dep : coreModel noopW wDepIx wDb = .ok (applyE wDepIx wDb depositOp.effs wDb) := by
  unfold coreModel
  have hsz : ¬ wDepIx.data.size < 1 := by decide +kernel
  simp only [eq_false hsz, ite_false]
  rw [show rd wDepIx.data 0 1 = 1 by decide +kernel]
  exact run_noopW (by decide +kernel) fun _ _ _ _ _ hc => by
    simp only [depositOp, Option.some.injEq, Prod.mk.injEq] at hc
    rw [← hc.2.1]
    decide +kernel

private theorem c_orc : coreModel noopW wOrcIx wDb = .ok (applyE wOrcIx wDb oracleOp.effs wDb) := by
  unfold coreModel
  have hsz : ¬ wOrcIx.data.size < 1 := by decide +kernel
  simp only [eq_false hsz, ite_false]
  rw [show rd wOrcIx.data 0 1 = 4 by decide +kernel]
  exact run_noopW (by decide +kernel) fun _ _ _ _ _ hc => by simp [oracleOp] at hc

private theorem c_wd : coreModel noopW wWdIx wDb = .ok (applyE wWdIx wDb withdrawOp.effs wDb) := by
  unfold coreModel
  have hsz : ¬ wWdIx.data.size < 1 := by decide +kernel
  simp only [eq_false hsz, ite_false]
  rw [show rd wWdIx.data 0 1 = 7 by decide +kernel]
  exact run_noopW (by decide +kernel) fun _ _ _ _ _ hc => by
    simp only [withdrawOp, Option.some.injEq, Prod.mk.injEq] at hc
    rw [← hc.2.1]
    decide +kernel

theorem nv_books_trace : BooksTraceNV := by
  refine ⟨noopW, wProg, wDb, applyE wDepIx wDb depositOp.effs wDb, ?_,
    .own wDepIx (.refl _) rfl c_dep, wDexK, ?_, by decide +kernel⟩
  · intro d hD
    by_cases h1 : d = wDexK
    · subst h1
      decide +kernel
    · exfalso
      unfold isDexA wDb at hD
      simp only [h1, ite_false] at hD
      by_cases h2 : d = wMktK
      · simp only [h2, ite_true] at hD
        exact absurd hD.2.2 (by decide +kernel)
      · simp only [h2, ite_false] at hD
        by_cases h3 : d = wPflK
        · simp only [h3, ite_true] at hD
          exact absurd hD.2.2 (by decide +kernel)
        · simp only [h3, ite_false] at hD
          by_cases h4 : d = wMintK
          · simp only [h4, ite_true] at hD
            exact absurd hD.1 (by decide +kernel)
          · simp only [h4, ite_false] at hD
            by_cases h5 : d = wVaultK
            · simp only [h5, ite_true] at hD
              exact absurd hD.1 (by decide +kernel)
            · simp only [h5, ite_false] at hD
              exact absurd hD.1 (by decide +kernel)
  · unfold isDexA
    decide +kernel

theorem nv_books_exact : BooksExactNV := by
  refine ⟨noopW, wProg, wDepIx, wDb, applyE wDepIx wDb depositOp.effs wDb, ⟨rfl, c_dep⟩, ?_, by decide +kernel⟩
  unfold opOf
  decide +kernel

theorem nv_withdraw7 : WithdrawSafe7NV := by
  refine ⟨noopW, wProg, wWdIx, wDb, applyE wWdIx wDb withdrawOp.effs wDb, ⟨rfl, c_wd⟩, ?_, ?_, ?_, ?_⟩
  · unfold opOf
    decide +kernel
  · unfold HeaderLedger
    decide +kernel
  · unfold legLive
    decide +kernel
  · unfold capOf
    decide +kernel

theorem nv_oracle : OracleOkNV := by
  refine ⟨noopW, wProg, wOrcIx, wDb, applyE wOrcIx wDb oracleOp.effs wDb, ⟨rfl, c_orc⟩, ?_, ?_⟩
  · unfold opOf
    decide +kernel
  · unfold markOf
    decide +kernel

/-! ### 7. Master Audit Bundle -/

theorem audit_complete : Percolator.Core.Audit.AllPromises :=
  ⟨books_trace, books_exact, withdraw_safe7, oracle_ok,
   nv_books_trace, nv_books_exact, nv_withdraw7, nv_oracle⟩

end Percolator.Core.Proofs
