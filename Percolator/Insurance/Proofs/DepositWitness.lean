import Percolator.Insurance.Abi.InsuranceCpi
import Percolator.Insurance.Proofs.DepositPromises
import Percolator.Insurance.Proofs.DepositWorks

/-!
# Percolator.Insurance.Proofs.DepositWitness

Op 1 `Deposit`: deposits of 5,000 units that work, and two that are refused (`Works`, `Refused`). With them every
promise of `Audit/InsuranceDeposit.lean` is proved.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.DepositWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Svm.WitnessKit
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CallAccepted
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Deposit
open DepositRun DepositStages DepositPayment DepositWorks
open Percolator.Insurance.Audit Percolator.Insurance.Abi
open Percolator.Insurance.Audit.Deposit (acceptsAll Works Refused Promises)

/-- Accepting every call and moving nothing is within the rules of the runtime. -/
theorem acceptsAll_policy (pid : Pubkey) : CpiPolicyNested pid acceptsAll := by
  refine ⟨fun mem inv known => ite_eq_left (known.elim (fun k => Or.inr k.1) fun k => Or.inl k.1), ?_⟩
  intro mem mem' inv other _ run
  unfold acceptsAll at run
  split at run
  · next builtin =>
    have fails := defaultCpiHandler_unmodelled_fails builtin other
    rw [run] at fails
    cases fails
  · cases run
    exact ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ => Nat.le_refl _, fun _ _ _ _ => rfl⟩

theorem acceptsAll_core {mem : UInt64 → UInt8} {inv : CpiInvocation} {core : Pubkey} (spl : core ≠ splTokenProgId)
    (sys : core ≠ systemProgId) (h : memReadPubkey mem inv.progKeyPtr = core) : acceptsAll mem inv = (0, mem) := by
  let s : SvmState := { serializeTx cpiDepositZeroChain [] [] ByteArray.empty core with mem := mem }
  refine ite_eq_right fun builtin => builtin.elim (fun k => spl ?_) fun k => sys ?_
  · exact h.symm.trans ((isSplTokenV1Inv_iff_readPubkey s inv).mp k)
  · exact h.symm.trans ((isSystemProgInv_iff_readPubkey s inv).mp k)

abbrev otherReceiptKey : Pubkey := ⟨37, 38, 39, 40⟩

/-- Somebody else's receipt in the same pool. -/
def otherReceipt (pool : Pubkey) (shares : UInt64) : ChainAcct :=
  { mkCpiReceiptAcct pool insOtherKey shares 10 0 0 0 0 with key := otherReceiptKey }

/-- An insurance pool with 2,000 shares and 10,000 units, half of them the depositor's. -/
def normal : Chain :=
  mkInsChain 80 (cpiLiquidityAccts 10_000 0 20_000 10_000 ++ [otherReceipt insInstantPoolKey 1_000])

/-- The address for `insPoolSeedBytes 1 insMktKey 0 0 255`: no bump is higher, and it is on no curve point. -/
abbrev bufferPoolKey : Pubkey :=
  ⟨12889287776705509128, 5145434957456923821, 4717007741141380856, 17508403953828795510⟩

/-- A buffer pool without shares, whose market already holds 500 units, and a receipt that was never used. -/
def first : Chain := mkInsChain 80
  [ ⟨bufferPoolKey, insPid, insPoolRent, patchFieldList InsPoolOff.size.toNat
      [ (InsPoolOff.magic.toNat, u32ToLeBytes MAGIC_INS_POOL)
      , (InsPoolOff.bump.toNat, [255])
      , (InsPoolOff.poolKind.toNat, [1])
      , (InsPoolOff.percolatorProg.toNat, pubkeyToBytes insCoreProgKey)
      , (InsPoolOff.dex.toNat, pubkeyToBytes insDexKey)
      , (InsPoolOff.market.toNat, pubkeyToBytes insMktKey)
      , (InsPoolOff.quoteMint.toNat, pubkeyToBytes insMintKey)
      , (InsPoolOff.marketId.toNat, u64ToLeBytes insMktId) ], false⟩
  , ⟨insReceiptKey, insPid, 1_500_000, patchFieldList InsRecOff.size.toNat [], false⟩
  , mkSysAcct insOwnerKey 500_000
  , ⟨insDexKey, insCoreProgKey, 2_000_000, patchFieldList DexOff.size.toNat
      [ (DexOff.magic.toNat, u32ToLeBytes MAGIC_DEX)
      , (DexOff.quoteMint.toNat, pubkeyToBytes insMintKey)
      , (DexOff.vaultPda.toNat, pubkeyToBytes insVaultKey)
      , (DexOff.vaultBump.toNat, [insVaultBump])
      , (DexOff.decimals.toNat, [6])
      , (DexOff.totalBuffer.toNat, u64ToLeBytes 500)
      , (DexOff.vaultBalance.toNat, u64ToLeBytes 500) ], false⟩
  , ⟨insMktKey, insCoreProgKey, 2_000_000, patchFieldList MktOff.size.toNat
      [ (MktOff.magic.toNat, u32ToLeBytes MAGIC_MARKET)
      , (MktOff.dex.toNat, pubkeyToBytes insDexKey)
      , (MktOff.marketId.toNat, u64ToLeBytes insMktId)
      , (MktOff.buffer.toNat, u64ToLeBytes 500)
      , (MktOff.bufferAuth.toNat, pubkeyToBytes bufferPoolKey) ], false⟩
  , mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000
  , mkSplMintAcct insMintKey 6
  , mkSplTokAcct insVaultKey insMintKey insVaultKey 500
  , mkSplProgAcct
  , mkCoreProgAcct
  , otherReceipt bufferPoolKey 0 ]

abbrev ix : ByteArray := depositIxMin 5000 1

abbrev paid (pool payer : Pubkey) : List TxAccMeta :=
  depositMetas pool insReceiptKey insOwnerKey insDexKey insMktKey payer insMintKey insVaultKey splTokenProgId
    insCoreProgKey

theorem bounds_of {c : Chain} {pool payer : Pubkey} {sg : List Pubkey}
    (h : ∀ m ∈ paid pool payer, (c.acctOrEmpty m.key).data.size ≤ 10_000) : AgaveTxBounds c (paid pool payer) sg ix :=
  TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 10 ≤ _ by decide) (by decide) fun m hm =>
    Nat.le_trans (h m hm) (by decide)

deriving instance DecidableEq for InsPoolView
deriving instance DecidableEq for DepositRead
deriving instance DecidableEq for DepositPlan
deriving instance DecidableEq for Except

/-- The checks see the ten accounts of `paid`. -/
abbrev Seen {c : Chain} {pool : Pubkey} {sg : List Pubkey} (hB : AgaveTxBounds c (paid pool insUserTokKey) sg ix)
    (hKeys : ((paid pool insUserTokKey).map TxAccMeta.key).Nodup) : Query.Inputs (Fin 10) :=
  named (pid := insPid) (named_of_distinct (hB := hB) (Nat.le_refl 10) hKeys)

/-- The deposit works if the checks pass, it has a price and the accounts carry the rights that Core is given. -/
theorem works_if {c : Chain} {pool : Pubkey} {sg : List Pubkey} (hB : AgaveTxBounds c (paid pool insUserTokKey) sg ix)
    (hKeys : ((paid pool insUserTokKey).map TxAccMeta.key).Nodup) (seen : DepositRead) (plan : DepositPlan)
    (hChecks : (LeanSVM.Verify.VerifiedHandler.checkSpecs (l := 17) deposit.specs).eval (Seen hB hKeys) = .ok ())
    (hRead : depositRead.eval (Seen hB hKeys) = .ok seen) (hPrice : (depositPrice seen c.slot).eval = .ok plan)
    (hCore : insCoreProgKey = (DepositMeaning.poolOf (Seen hB hKeys)).core)
    (hRights : ∀ e ∈ [(dex, true, false), (mkt, true, false), (owner, false, true), (src, true, false),
      (mint, false, false), (vault, true, false), (token, false, false)],
      ((Seen hB hKeys).acct e.1).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat ∧
        (e.2.1 = true → (Seen hB hKeys).writable e.1 = true ∧ ((Seen hB hKeys).acct e.1).executable = false) ∧
        (e.2.2 = true → (Seen hB hKeys).key e.1 ∈ sg)) :
    insCpiOk c insPid (paid pool insUserTokKey) sg ix acceptsAll = true := by
  have N : Named hB insPid := named_of_distinct (Nat.le_refl 10) hKeys
  obtain ⟨post, hOk⟩ := deposit_works (cpi := acceptsAll) rfl (by decide) (by decide +kernel) N (by decide)
    ((checkSpecs_eval_ok_iff (l := 17) deposit.specs _).mp hChecks) hRead hPrice hCore
    (fun _ _ h => acceptsAll_core (core := insCoreProgKey) (by decide) (by decide) h) fun e he => by
      obtain ⟨size, write, sign⟩ := hRights e he
      exact ⟨N.full _, size, write, sign⟩
  exact congrArg HandlerContract.Contract.succeeded hOk

def attempt (c : Chain) (poolKey payer : Pubkey) (sg : List Pubkey)
    (bounds : AgaveTxBounds c (paid poolKey payer) sg ix) :
    Percolator.Insurance.Audit.Deposit where
  c := c
  pid := insPid
  sg := sg
  ix := ix
  cpi := acceptsAll
  linked := []
  pool := ⟨poolKey, true⟩
  receipt := ⟨insReceiptKey, true⟩
  owner := ⟨insOwnerKey, false⟩
  dex := ⟨insDexKey, true⟩
  mkt := ⟨insMktKey, true⟩
  src := ⟨payer, true⟩
  mint := ⟨insMintKey, false⟩
  vault := ⟨insVaultKey, true⟩
  token := ⟨splTokenProgId, false⟩
  core := ⟨insCoreProgKey, false⟩
  bounds := bounds
  rules := ⟨acceptsAll_policy insPid, unlinked_nil⟩
  isDeposit := by decide +kernel

theorem ok_of {c : Chain} {pool payer : Pubkey} {sg : List Pubkey} {hB : AgaveTxBounds c (paid pool payer) sg ix}
    (h : insCpiOk c insPid (paid pool payer) sg ix acceptsAll = true) : (attempt c pool payer sg hB).ok := h

theorem present {c : Chain} {k : Pubkey} (h : (c.accts k).isSome = true) : c.accts k = some (c.acctOrEmpty k) := by
  unfold Chain.acctOrEmpty
  cases hk : c.accts k with
  | none =>
    rw [hk] at h
    cases h
  | some a => rfl

theorem normal_bounds {payer : Pubkey} (h : (normal.acctOrEmpty payer).data.size ≤ 10_000) (sg : List Pubkey) :
    AgaveTxBounds normal (paid insInstantPoolKey payer) sg ix := by
  refine bounds_of fun m hm => ?_
  simp only [paid, depositMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inr.inr.inr.inr.inl => exact h
  all_goals decide +kernel

theorem small_source : (normal.acctOrEmpty insUserTokKey).data.size ≤ 10_000 := by decide +kernel

def ordinary : Percolator.Insurance.Audit.Deposit :=
  attempt normal insInstantPoolKey insUserTokKey [insOwnerKey] (normal_bounds small_source _)

theorem ordinary_ok : ordinary.ok :=
  ok_of <| works_if (normal_bounds small_source _) (by decide)
    { amount := 5000, minShares := 1, nav := 10_000, total := 2_000, shares := 1_000, oldMin := 1_000
      op := poolDepositOp 0, poolKey := insInstantPoolKey, ownerKey := insOwnerKey }
    { minted := 1_000, newTotal := 3_000, newShares := 2_000 } (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ordinary_is : ordinary.Ordinary := by
  refine ⟨⟨ordinary_ok, rfl, rfl, by decide +kernel, otherReceiptKey, _, insOtherKey, by decide, by decide,
    present (by decide +kernel), by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩
  change ¬ (InsReceiptView.readBytes (normal.acctOrEmpty insReceiptKey).data).magic = 0
  decide +kernel

theorem first_bounds (sg : List Pubkey) : AgaveTxBounds first (paid bufferPoolKey insUserTokKey) sg ix :=
  bounds_of (by decide +kernel)

def opening : Percolator.Insurance.Audit.Deposit :=
  attempt first bufferPoolKey insUserTokKey [insOwnerKey, insReceiptKey] (first_bounds _)

theorem opening_ok : opening.ok :=
  ok_of <| works_if (first_bounds _) (by decide)
    { amount := 5000, minShares := 1, nav := 500, total := 0, shares := 0, oldMin := 0
      op := poolDepositOp 1, poolKey := bufferPoolKey, ownerKey := insOwnerKey }
    { minted := 4_000, newTotal := 5_500, newShares := 4_000 } (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem works : Works := by
  refine ⟨⟨ordinary, ordinary_is⟩, opening, ⟨opening_ok, rfl, rfl, by decide +kernel, otherReceiptKey, _, insOtherKey,
    by decide, by decide, present (by decide +kernel), by decide +kernel, by decide +kernel⟩, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  change (InsReceiptView.readBytes (first.acctOrEmpty insReceiptKey).data).magic = 0
  decide +kernel

/-- The market of `normal`, with 2,000 units of its insurance lent out. -/
def lentMarket : ChainAcct :=
  { normal.acctOrEmpty insMktKey with
    data := HandlerContract.patch (normal.acctOrEmpty insMktKey).data Market.insFrontedOff.toNat (u64ToLeBytes 2_000) }

def lent : Chain := { normal with
  accts := fun k => if k = insMktKey then some lentMarket else normal.accts k
  keysConsistent := by
    intro k a h
    split at h
    · next hk =>
      cases h
      exact hk ▸ (by decide +kernel)
    · exact normal.keysConsistent k a h }

theorem refused : Refused := by
  refine ⟨ordinary, ordinary_is, ⟨lent, 2_000, bounds_of (by decide +kernel), by decide, rfl, rfl, fun h => ?_⟩,
    normal_bounds (by decide +kernel) _, fun h => ?_⟩
  · exact absurd ((DepositPromises.rightMarket _ h).2.2.2.1 (by decide +kernel)) (by decide +kernel)
  · exact (DepositPromises.asksCoreForPayment _ h).1 rfl

open DepositPromises in
theorem promises : Promises :=
  ⟨nothingLeftOut, fairPrice, onlyRoundingIsLost, receiptIsTheOwners, rightMarket, asksCoreForPayment,
    waitingTimeRestarts, accountsStay, nothingElseChanges, works, refused⟩

end Percolator.Insurance.Proofs.DepositWitness
