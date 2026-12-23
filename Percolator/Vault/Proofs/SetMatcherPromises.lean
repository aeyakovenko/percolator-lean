import Percolator.Vault.Audit.SetVaultMatcher
import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.QueryUpdate
import LeanSVM.Verify.DslAuto

/-!
# Proofs of `Percolator.Vault.Audit.SetVaultMatcher`
-/
set_option autoImplicit false

namespace Percolator.Vault.Proofs.SetMatcher

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslLoop

open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBoundCpiExt
open Percolator Percolator.PercolatorVault Percolator.PercolatorVault.Queue Percolator.OracleAmmMatcher
open Percolator.Vault.Audit.SetVaultMatcher Percolator.Vault.Audit.Requests
open Percolator.PercolatorVault.V3 (entry rows)

private theorem slot_iff (v : VaultMarkets) (count : UInt64) (j : Fin 8) (x : Query.Inputs (Fin 5)) :
    (ctxMarketOk (l := 1) v count j).eval x = .ok () ↔ (UInt64.ofNat j.val < count →
      v.has (byteArrayReadU64 (x.acct 4).data (176 + 8 * j.val)) = true ∧
      byteArrayRead (x.acct 4).data (384 + 184 * j.val) ≠ 0 ∧
      byteArrayReadU64 (x.acct 4).data (384 + 184 * j.val + 32) ≤ 500 ∧
      1 ≤ byteArrayReadU64 (x.acct 4).data (384 + 184 * j.val + 24) ∧
      byteArrayReadU64 (x.acct 4).data (384 + 184 * j.val + 24) ≤ 300) := by
  have market : (ctxMarkets.fieldOff j.val 0).toNat = 176 + 8 * j.val := by
    revert j
    decide
  have type : (ctxFeeds.fieldOff j.val AmmSlotOff.feedType.toNat).toNat = 384 + 184 * j.val := by
    revert j
    decide
  have age : (ctxFeeds.fieldOff j.val AmmSlotOff.maxFeedAge.toNat).toNat = 384 + 184 * j.val + 24 := by
    revert j
    decide
  have conf : (ctxFeeds.fieldOff j.val AmmSlotOff.maxConfBps.toNat).toNat = 384 + 184 * j.val + 32 := by
    revert j
    decide
  have m : (ctxMarkets.word (l := 1) j 0).eval x = .ok (byteArrayReadU64 (x.acct 4).data (176 + 8 * j.val)) := by
    rw [← market]
    rfl
  have f : (ctxFeeds.byte (l := 1) j AmmSlotOff.feedType.toNat).eval x =
      .ok (byteArrayRead (x.acct 4).data (384 + 184 * j.val)) := by
    rw [← type]
    rfl
  have g : (ctxFeeds.word (l := 1) j AmmSlotOff.maxFeedAge.toNat).eval x =
      .ok (byteArrayReadU64 (x.acct 4).data (384 + 184 * j.val + 24)) := by
    rw [← age]
    rfl
  have c : (ctxFeeds.word (l := 1) j AmmSlotOff.maxConfBps.toNat).eval x =
      .ok (byteArrayReadU64 (x.acct 4).data (384 + 184 * j.val + 32)) := by
    rw [← conf]
    rfl
  unfold ctxMarketOk
  simp only [Query.query_bind, m, f, g, c, Except.ok.injEq, exists_eq_left']
  by_cases listed : UInt64.ofNat j.val < count
  · simp only [ite_true, Query.query_bind, Query.check_ok, exists_const, listed, true_implies,
      OracleAdapter.FEED_CUSTOM, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, and_assoc]
  · simp only [listed, ite_false, false_implies, iff_true]
    rfl

/-- The markets of the vault, as the handler reads them. -/
private def marketsOf (a : ByteArray) : VaultMarkets :=
  { count := (byteArrayRead a PvOff.allowedCount.toNat).toUInt64, m0 := byteArrayReadU64 a 200,
    m1 := byteArrayReadU64 a 208, m2 := byteArrayReadU64 a 216, m3 := byteArrayReadU64 a 224,
    m4 := byteArrayReadU64 a 232, m5 := byteArrayReadU64 a 240, m6 := byteArrayReadU64 a 248,
    m7 := byteArrayReadU64 a 256 }

/-- What the handler's reads ask, on the accounts' data. -/
private structure Read (x : Query.Inputs (Fin 5)) : Prop where
  vaultSize : UInt64.ofNat (x.acct 0).data.size = PvOff.size
  core : x.key 3 = byteArrayReadPubkey (x.acct 0).data 8
  portfolio : x.key 1 = byteArrayReadPubkey (x.acct 0).data 72
  portfolioSize : UInt64.ofNat (x.acct 1).data.size = PflOff.size
  unbound : byteArrayReadU64 (x.acct 1).data 112 = 0 ∧ byteArrayReadU64 (x.acct 1).data 120 = 0 ∧
    byteArrayReadU64 (x.acct 1).data 128 = 0 ∧ byteArrayReadU64 (x.acct 1).data 136 = 0
  owner : (x.acct 4).owner = byteArrayReadPubkey (x.acct 0).data 168
  size : UInt64.ofNat (x.acct 4).data.size = AmmOff.size
  magic : byteArrayReadU32 (x.acct 4).data 0 = MAGIC_MRET
  program : byteArrayReadPubkey (x.acct 4).data 272 = byteArrayReadPubkey (x.acct 0).data 8
  dex : byteArrayReadPubkey (x.acct 4).data 112 = byteArrayReadPubkey (x.acct 0).data 40
  portfolioOf : byteArrayReadPubkey (x.acct 4).data 80 = byteArrayReadPubkey (x.acct 0).data 72
  lamports : (x.acct 4).lamports ≠ 0
  counts : 1 ≤ (byteArrayRead (x.acct 4).data 169).toUInt64 ∧ (byteArrayRead (x.acct 4).data 169).toUInt64 ≤ 8 ∧
    1 ≤ (marketsOf (x.acct 0).data).count ∧ (marketsOf (x.acct 0).data).count ≤ 8
  markets : ∀ j : Fin 8, UInt64.ofNat j.val < (byteArrayRead (x.acct 4).data 169).toUInt64 →
    (marketsOf (x.acct 0).data).has (byteArrayReadU64 (x.acct 4).data (176 + 8 * j.val)) = true ∧
    byteArrayRead (x.acct 4).data (384 + 184 * j.val) ≠ 0 ∧
    byteArrayReadU64 (x.acct 4).data (384 + 184 * j.val + 32) ≤ 500 ∧
    1 ≤ byteArrayReadU64 (x.acct 4).data (384 + 184 * j.val + 24) ∧
    byteArrayReadU64 (x.acct 4).data (384 + 184 * j.val + 24) ≤ 300
  bounds : 1 ≤ byteArrayReadU64 (x.acct 4).data 144 ∧ 10000 ≤ byteArrayReadU64 (x.acct 4).data 248 ∧
    1 ≤ byteArrayReadU64 (x.acct 4).data 256 ∧ byteArrayReadU64 (x.acct 4).data 256 ≤ 20000
  cooldown : byteArrayReadU64 (x.acct 4).data 304 = 0

private theorem size_eval (x : Query.Inputs (Fin 5)) (i : Fin 5) :
    (size (l := 1) i).eval x = .ok (UInt64.ofNat (x.acct i).data.size) := rfl

private theorem slots_iff (v : VaultMarkets) (count : UInt64) (x : Query.Inputs (Fin 5)) :
    (ctxMarkets.allSlots (ctxMarketOk (l := 1) v count)).eval x = .ok () ↔ ∀ j : Fin 8, UInt64.ofNat j.val < count →
      v.has (byteArrayReadU64 (x.acct 4).data (176 + 8 * j.val)) = true ∧
      byteArrayRead (x.acct 4).data (384 + 184 * j.val) ≠ 0 ∧
      byteArrayReadU64 (x.acct 4).data (384 + 184 * j.val + 32) ≤ 500 ∧
      1 ≤ byteArrayReadU64 (x.acct 4).data (384 + 184 * j.val + 24) ∧
      byteArrayReadU64 (x.acct 4).data (384 + 184 * j.val + 24) ≤ 300 :=
  (SlotTable.allSlots_eval_ok_iff ctxMarkets _ x).trans (forall_congr' fun j => slot_iff v count j x)

attribute [local irreducible] DslLoop.SlotTable.allSlots in
private theorem read_iff (x : Query.Inputs (Fin 5)) : setMatcherRead.eval x = .ok () ↔ Read x := by
  have unit (q : Query (Fin 5) 1 Unit) (rest : Prop) :
      (∃ a, q.eval x = .ok a ∧ rest) ↔ q.eval x = .ok () ∧ rest :=
    ⟨fun ⟨_, both⟩ => both, fun both => ⟨(), both⟩⟩
  query_ok [setMatcherRead, boundContext, vaultMarkets, exactSize, requireLamports, size_eval]
  rw [unit]
  constructor
  · intro ⟨vaultSize, core, portfolio, portfolioSize, ⟨⟨⟨w0, w1⟩, w2⟩, w3⟩, owner, size, magic, program, dex,
      portfolioOf, lamports, ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, markets, ⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, cooldown⟩
    exact ⟨vaultSize, core, portfolio, portfolioSize, ⟨w0, w1, w2, w3⟩, owner, size, magic, program, dex,
      portfolioOf, lamports, ⟨c0, c1, c2, c3⟩, (slots_iff _ _ x).mp markets, ⟨b0, b1, b2, b3⟩, cooldown⟩
  · intro ⟨vaultSize, core, portfolio, portfolioSize, ⟨w0, w1, w2, w3⟩, owner, size, magic, program, dex,
      portfolioOf, lamports, ⟨c0, c1, c2, c3⟩, markets, ⟨b0, b1, b2, b3⟩, cooldown⟩
    exact ⟨vaultSize, core, portfolio, portfolioSize, ⟨⟨⟨w0, w1⟩, w2⟩, w3⟩, owner, size, magic, program, dex,
      portfolioOf, lamports, ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, (slots_iff _ _ x).mpr markets, ⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, cooldown⟩

/-! ## The program -/

private theorem setMatcherEntry_eq : setMatcherEntry = fun input =>
    Handler.signedEntry (vaultAuthority.storedBump (holder := 0) (off := 4)) setMatcher bindCall
      (dupErr := PErr.aliasedAccounts) (input := input) :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

private theorem routed : Attempt.Routes entry 1 (CheckedDispatch.exactly 5
    (Handler.signedEntry (vaultAuthority.storedBump (holder := 0) (off := 4)) setMatcher bindCall
      (dupErr := PErr.aliasedAccounts)) Err.invalidArgument) := by
  have row : (1, CheckedDispatch.exactly 5 setMatcherEntry Err.invalidArgument) ∈ rows := List.Mem.head _
  rw [setMatcherEntry_eq] at row
  exact Attempt.Routes.of_rows (rows := rows) (bad := Err.invalidInstructionData) rfl row (by decide)

private theorem safe (now : UInt64) : (setMatcher now).toUpdateN.Safe := by
  have none_ (i : Fin 0) : False := i.elim0
  refine (setMatcher now).safe (tSpecs := fun i => (none_ i).elim) (fun i => (none_ i).elim)
    (fun i => (none_ i).elim) (fun i => (none_ i).elim) (fun i => (none_ i).elim) (fun _ _ _ _ _ _ _ _ _ i => ?_)
  exact (none_ i).elim

private theorem slot_bounded (v : VaultMarkets) (count : UInt64) (j : Fin 8) (x : Query.Inputs (Fin 5))
    (long : UInt64.ofNat (x.acct 4).data.size = AmmOff.size) : (ctxMarketOk (l := 1) v count j).bounded x := by
  have inside : ∀ k : Fin 8, (ctxMarkets.fieldOff k.val 0).toNat + 8 ≤ AmmOff.size.toNat ∧
      (ctxFeeds.fieldOff k.val AmmSlotOff.feedType.toNat).toNat + 1 ≤ AmmOff.size.toNat ∧
      (ctxFeeds.fieldOff k.val AmmSlotOff.maxFeedAge.toNat).toNat + 8 ≤ AmmOff.size.toNat ∧
      (ctxFeeds.fieldOff k.val AmmSlotOff.maxConfBps.toNat).toNat + 8 ≤ AmmOff.size.toNat := by decide
  have fits (off width : Nat) (within : off + width ≤ AmmOff.size.toNat) :
      off + width ≤ (UInt64.ofNat (x.acct 4).data.size).toNat := by
    rw [long]
    exact within
  have market : Query.Fits x 4 (ctxMarkets.fieldOff j.val 0) 8 := fits _ _ (inside j).1
  have type : Query.Fits x 4 (ctxFeeds.fieldOff j.val AmmSlotOff.feedType.toNat) 1 := fits _ _ (inside j).2.1
  have age : Query.Fits x 4 (ctxFeeds.fieldOff j.val AmmSlotOff.maxFeedAge.toNat) 8 := fits _ _ (inside j).2.2.1
  have conf : Query.Fits x 4 (ctxFeeds.fieldOff j.val AmmSlotOff.maxConfBps.toNat) 8 := fits _ _ (inside j).2.2.2
  refine ⟨market, fun _ _ => ⟨type, fun _ _ => ⟨age, fun _ _ => ⟨conf, fun _ _ => ?_⟩⟩⟩⟩
  split
  · exact ⟨trivial, fun _ _ => trivial⟩
  · trivial

attribute [local irreducible] DslLoop.SlotTable.allSlots in
private theorem bounded (now : UInt64) : (setMatcher now).toUpdateN.Bounded := by
  refine (setMatcher now).bounded (by dsl_each decide) (fun x long sat _ => ?_)
  svm_query_bounds [setMatcher, setMatcherRead, boundContext, vaultMarkets, Queue.exactSize]
  exact ctxMarkets.allSlots_bounded _ x (fun j => slot_bounded _ _ j x (by assumption))

private theorem sized : Handler.WellSized bindCall := by
  refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_, fun _ h => by cases h⟩
  all_goals
    simp only [bindCall, BoundCpiSpecExt.unsigned, PdaSpecN.optReserve]
    decide

/-! ## The promises -/

private theorem has_iff (a : ByteArray) (m : UInt64) (few : (byteArrayRead a 5).toNat ≤ 8) :
    (marketsOf a).has m = true ↔ ∃ i < (byteArrayRead a 5).toNat, m = byteArrayReadU64 a (200 + 8 * i) := by
  have below (k : UInt64) : k < (marketsOf a).count ↔ k.toNat < (byteArrayRead a 5).toNat := by
    rw [UInt64.lt_iff_toNat_lt]
    change k.toNat < (byteArrayRead a PvOff.allowedCount.toNat).toUInt64.toNat ↔ _
    rw [UInt8.toNat_toUInt64]
    exact Iff.rfl
  simp only [VaultMarkets.has, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, below,
    UInt64.reduceToNat]
  constructor
  · intro found
    rcases found with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact ⟨0, h.1, h.2⟩
    · exact ⟨1, h.1, h.2⟩
    · exact ⟨2, h.1, h.2⟩
    · exact ⟨3, h.1, h.2⟩
    · exact ⟨4, h.1, h.2⟩
    · exact ⟨5, h.1, h.2⟩
    · exact ⟨6, h.1, h.2⟩
    · exact ⟨7, h.1, h.2⟩
  · intro ⟨i, inside, same⟩
    have : i < 8 := Nat.lt_of_lt_of_le inside few
    match i, this with
    | 0, _ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨inside, same⟩))))))
    | 1, _ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨inside, same⟩))))))
    | 2, _ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨inside, same⟩)))))
    | 3, _ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨inside, same⟩))))
    | 4, _ => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨inside, same⟩)))
    | 5, _ => exact Or.inl (Or.inl (Or.inr ⟨inside, same⟩))
    | 6, _ => exact Or.inl (Or.inr ⟨inside, same⟩)
    | 7, _ => exact Or.inr ⟨inside, same⟩

private theorem small (d : SetMatcher) (i : Fin 5) : (d.c.acctOrEmpty (d.key i)).data.size < 2 ^ 64 := by
  have := d.fits.2.1 (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)) (List.getElem_mem _)
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this

private theorem sized_iff (d : SetMatcher) (i : Fin 5) (n : UInt64) :
    UInt64.ofNat (d.inputs.acct i).data.size = n ↔ (d.c.acctOrEmpty (d.key i)).data.size = n.toNat := by
  change UInt64.ofNat (d.c.acctOrEmpty (d.key i)).data.size = n ↔ _
  constructor
  · intro e
    rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (small d i)]
  · intro e
    rw [e, UInt64.ofNat_toNat]

private theorem seeds_eq (x : Query.Inputs (Fin 5)) :
    vaultAuthority.flatBytes x = [0x70, 0x76, 0x6c, 0x74] ++ pubkeyToBytes (x.key 0) := by
  change u32ToLeBytes TAG_PV_AUTH ++ pubkeyToBytes (x.key 0) ++ [] ++ [] = _
  rw [List.append_nil, List.append_nil, show u32ToLeBytes TAG_PV_AUTH = [0x70, 0x76, 0x6c, 0x74] by decide]

theorem onlyIf : Percolator.Vault.Audit.SetVaultMatcher.SetMatcher.OnlyIf := by
  intro d ok
  have met := d.met_signed_routed setMatcher (call := bindCall) routed (safe _) (bounded _) sized ok
    (apart := fun i => i.elim0)
  obtain ⟨⟨count, -, sat, v, new, read, -⟩, pda, -⟩ := met
  have r := (read_iff d.inputs).mp read
  have vault := sat _ (List.Mem.head _)
  have pfl := sat _ (List.Mem.tail _ (List.Mem.head _))
  have address := (vaultAuthority.storedBump_says 0 4 pda).2
  rw [seeds_eq] at address
  have nat {a b : UInt64} (le : a ≤ b) : a.toNat ≤ b.toNat := UInt64.le_iff_toNat_le.mp le
  have few : (byteArrayRead d.vault.old.data 5).toNat ≤ 8 := by
    have h : (byteArrayRead d.vault.old.data 5).toUInt64.toNat ≤ 8 := nat r.counts.2.2.2
    rwa [UInt8.toNat_toUInt64] at h
  have count1 : 1 ≤ (byteArrayRead d.vault.old.data 5).toNat := by
    have h : 1 ≤ (byteArrayRead d.vault.old.data 5).toUInt64.toNat := nat r.counts.2.2.1
    rwa [UInt8.toNat_toUInt64] at h
  have quoted1 : 1 ≤ (byteArrayRead d.context.old.data 169).toNat := by
    have h : 1 ≤ (byteArrayRead d.context.old.data 169).toUInt64.toNat := nat r.counts.1
    rwa [UInt8.toNat_toUInt64] at h
  have quoted8 : (byteArrayRead d.context.old.data 169).toNat ≤ 8 := by
    have h : (byteArrayRead d.context.old.data 169).toUInt64.toNat ≤ 8 := nat r.counts.2.1
    rwa [UInt8.toNat_toUInt64] at h
  have slot (j : Nat) (below : j < (byteArrayRead d.context.old.data 169).toNat) :
      (marketsOf d.vault.old.data).has (byteArrayReadU64 d.context.old.data (176 + 8 * j)) = true ∧
      byteArrayRead d.context.old.data (384 + 184 * j) ≠ 0 ∧
      byteArrayReadU64 d.context.old.data (384 + 184 * j + 32) ≤ 500 ∧
      1 ≤ byteArrayReadU64 d.context.old.data (384 + 184 * j + 24) ∧
      byteArrayReadU64 d.context.old.data (384 + 184 * j + 24) ≤ 300 := by
    have inside : j < 8 := Nat.lt_of_lt_of_le below quoted8
    refine r.markets ⟨j, inside⟩ (UInt64.lt_iff_toNat_lt.mpr ?_)
    change (UInt64.ofNat j).toNat < (byteArrayRead d.context.old.data 169).toUInt64.toNat
    rw [UInt8.toNat_toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans inside (by decide))]
    exact below
  have signed : d.key 0 ∈ d.sg := of_decide_eq_true (vault.signer rfl)
  refine ⟨count, d.opcode.1, signed, vault.writable rfl, pfl.writable rfl, ?_, r.core.symm, r.portfolio.symm, ?_, ?_,
    ?_, r.program, r.dex, r.portfolioOf, quoted1, quoted8, count1, few, ?_, ?_, ?_, ?_, ?_, ?_, r.cooldown, address⟩
  · exact ⟨vault.lamports rfl, vault.owner, (sized_iff d 0 _).mp r.vaultSize, vault.tag 0 _ rfl⟩
  · exact ⟨pfl.lamports rfl, pfl.owner.trans rfl, (sized_iff d 1 _).mp r.portfolioSize, pfl.tag 0 _ rfl⟩
  · change byteArrayReadPubkey (d.inputs.acct 1).data 112 = default
    have w := r.unbound
    change (⟨byteArrayReadU64 (d.inputs.acct 1).data 112, byteArrayReadU64 (d.inputs.acct 1).data 120,
      byteArrayReadU64 (d.inputs.acct 1).data 128, byteArrayReadU64 (d.inputs.acct 1).data 136⟩ : Pubkey) = _
    rw [w.1, w.2.1, w.2.2.1, w.2.2.2]
    rfl
  · exact ⟨r.lamports, r.owner, (sized_iff d 4 _).mp r.size, r.magic⟩
  · intro j below
    obtain ⟨i, inside, same⟩ := (has_iff _ _ few).mp (slot j below).1
    exact ⟨i, inside, same⟩
  · intro j below
    obtain ⟨-, feed, conf, young, old⟩ := slot j below
    exact ⟨feed, nat conf, nat young, nat old⟩
  · exact nat r.bounds.1
  · exact nat r.bounds.2.1
  · exact nat r.bounds.2.2.1
  · exact nat r.bounds.2.2.2

theorem effect : Percolator.Vault.Audit.SetVaultMatcher.SetMatcher.Effect := by
  intro d ok
  have met := d.met_signed_routed setMatcher (call := bindCall) routed (safe _) (bounded _) sized ok
    (apart := fun i => i.elim0)
  obtain ⟨⟨-, -, -, v, new, read, computed⟩, -, rest⟩ := met
  obtain ⟨⟨called, wrote, -⟩, -⟩ := rest v new read computed
  refine ⟨called, fun k out => ?_⟩
  refine wrote.others k List.not_mem_nil fun passed => ?_
  change k ∈ [d.portfolio.key] at passed
  exact out passed

theorem works : Percolator.Vault.Audit.SetVaultMatcher.SetMatcher.Works := by
  intro d distinct allowed data accepts
  obtain ⟨count, long, signed, writableVault, writablePortfolio, vault, core, portfolio, pfl, unbound, context,
    program, dex, portfolioOf, quoted1, quoted8, count1, few, listed, feeds, spread, conf, util1, util, cooldown,
    address⟩ := allowed
  have le {a b : UInt64} (h : a.toNat ≤ b.toNat) : a ≤ b := UInt64.le_iff_toNat_le.mpr h
  have vaultSize : UInt64.ofNat (d.inputs.acct 0).data.size = PvOff.size := (sized_iff d 0 _).mpr vault.2.2.1
  have r : Read d.inputs := by
    refine
      { vaultSize := vaultSize, core := core.symm, portfolio := portfolio.symm,
        portfolioSize := (sized_iff d 1 _).mpr pfl.2.2.1, unbound := ?_, owner := context.2.1,
        size := (sized_iff d 4 _).mpr context.2.2.1, magic := context.2.2.2, program := program, dex := dex,
        portfolioOf := portfolioOf, lamports := context.1, counts := ?_, markets := fun j below => ?_,
        bounds := ⟨le spread, le conf, le util1, le util⟩, cooldown := cooldown }
    · have zero : byteArrayReadPubkey (d.inputs.acct 1).data 112 = (default : Pubkey) := unbound
      exact ⟨congrArg Pubkey.w0 zero, congrArg Pubkey.w1 zero, congrArg Pubkey.w2 zero, congrArg Pubkey.w3 zero⟩
    · have u (b : UInt8) : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
      refine ⟨le ?_, le ?_, le ?_, le ?_⟩
      · rw [u]
        exact quoted1
      · rw [u]
        exact quoted8
      · change 1 ≤ (byteArrayRead d.vault.old.data 5).toUInt64.toNat
        rw [u]
        exact count1
      · change (byteArrayRead d.vault.old.data 5).toUInt64.toNat ≤ 8
        rw [u]
        exact few
    · have inside : j.val < (byteArrayRead d.context.old.data 169).toNat := by
        have h := UInt64.lt_iff_toNat_lt.mp below
        rw [UInt8.toNat_toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans j.isLt (by decide))] at h
        exact h
      have feed := feeds j.val inside
      exact ⟨(has_iff d.vault.old.data _ few).mpr (listed j.val inside), feed.1, le feed.2.1, le feed.2.2.1,
        le feed.2.2.2⟩
  have met : d.Meets { setMatcher d.c.slot with } := by
    refine ⟨count, distinct, fun p member => ?_, (), (), (read_iff _).mpr r, rfl⟩
    simp only [setMatcher, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain rfl | rfl := member
    · refine AccountSpec.Sat.mk (fun _ => writableVault) (fun _ => decide_eq_true signed) vault.2.1 (fun _ => ?_)
        (fun _ _ h => nomatch h) (fun off expected h => ?_) (fun _ => vault.1) (fun _ h => nomatch h)
      · change PvOff.size ≤ UInt64.ofNat (d.inputs.acct 0).data.size
        rw [vaultSize]
        exact UInt64.le_refl _
      · cases h
        exact vault.2.2.2
    · refine AccountSpec.Sat.mk (fun _ => writablePortfolio) (fun h => nomatch h) pfl.2.1 (fun _ => ?_)
        (fun _ _ h => nomatch h) (fun off expected h => ?_) (fun _ => pfl.1) (fun _ h => nomatch h)
      · change PflOff.size ≤ UInt64.ofNat (d.inputs.acct 1).data.size
        rw [(sized_iff d 1 PflOff.size).mpr pfl.2.2.1]
        exact UInt64.le_refl _
      · cases h
        exact pfl.2.2.2
  have pda : (vaultAuthority.storedBump (holder := 0) (off := 4)).matchesPda d.inputs = true := by
    refine (vaultAuthority.storedBump_matches_iff_valid 0 4 d.inputs).mpr ⟨vault.2.1, ?_⟩
    refine (vaultAuthority.validFor_iff _ d.inputs).mpr ?_
    rw [seeds_eq]
    exact address
  have bounded_ : (vaultAuthority.storedBump (holder := 0) (off := 4)).bounded d.inputs := by
    have byte : Query.Fits d.inputs 0 4 1 := by
      change 4 + 1 ≤ (UInt64.ofNat (d.inputs.acct 0).data.size).toNat
      rw [vaultSize]
      decide
    refine ⟨?_, ?_⟩
    · exact ⟨trivial, trivial, trivial, trivial, byte⟩
    · exact trivial
  refine d.meets_signed_routed setMatcher routed (safe _) (bounded _) sized (fun _ h => nomatch h) ?_ met bounded_
    pda (fun v new _ _ _ => ?_) (apart := fun i => i.elim0) (kept := fun i => i.elim0) (inside := ?_)
  · exact long
  · refine ⟨⟨core.symm, ?_, fun e listed writes => ?_, fun e listed signs => ?_⟩, fun c₁ wrote => ?_⟩
    · change [d.key 1, d.key 2, d.key 4].Nodup
      have different (i j : Fin 5) (other : i ≠ j) : d.key i ≠ d.key j :=
        d.apart_of_distinct count distinct other
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
        List.nodup_nil, and_true]
      exact ⟨⟨different 1 2 (by decide), different 1 4 (by decide)⟩, different 2 4 (by decide)⟩
    · change e ∈ [((1 : Fin 5), true, false), (2, false, true), (4, false, false)] at listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      obtain rfl | rfl | rfl := listed
      · exact ⟨writablePortfolio, data⟩
      · cases writes
      · cases writes
    · change e ∈ [((1 : Fin 5), true, false), (2, false, true), (4, false, false)] at listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      obtain rfl | rfl | rfl := listed
      · cases signs
      · exact List.Mem.head _
      · cases signs
    · have same : TargetKey.eval d.inputs bindCall.target = d.core.key := core
      rw [same]
      exact accepts c₁ wrote
  · change 8 + 32 ≤ (UInt64.ofNat (d.inputs.acct 0).data.size).toNat
    rw [vaultSize]
    decide

end Percolator.Vault.Proofs.SetMatcher
